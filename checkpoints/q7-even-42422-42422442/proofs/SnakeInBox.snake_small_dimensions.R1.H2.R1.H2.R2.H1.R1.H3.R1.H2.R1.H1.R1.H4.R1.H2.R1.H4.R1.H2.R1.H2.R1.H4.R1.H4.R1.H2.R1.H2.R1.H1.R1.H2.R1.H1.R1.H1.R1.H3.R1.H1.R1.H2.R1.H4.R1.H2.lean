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
private def s39939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 6789149499130388987926) (lf 57349)) (node (lf 57727112241161) (lf 1080949679992406044) (lf 9076861052532334362712) (lf 57727112241161)) (node (lf 44535388921925) (lf 8855401031261475225664) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1071975468972752984) (lf 1941613) (lf 1941613))) (node (node (lf 9731907717) (lf 89620801191966) (lf 9076545771971115532324) (lf 9731907717)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406036) (lf 972862740790706184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 7969732104954111623176) (lf 7986913395) (lf 7986913395))) (node (node (lf 3557007381) (lf 963869287243235380) (lf 8781541983078813581350) (lf 3557007381)) (node (lf 4362543159) (lf 1008905279020367912) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 747682760361295894) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 6789077437138304417806) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269899) (lf 954849992085504030) (lf 1153055657374416952) (lf 1269899)) (node (lf 864796144030826654) (lf 123156845821996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1990851) (lf 1130512370469748792) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 6125057704176870785044) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335435) (lf 3506557) (lf 7305793441184017317910) (lf 1335435)) (node (lf 15772000427) (lf 8264952078723155656732) (lf 1153055660998295662) (lf 15772000427)) (node (lf 61028331806795) (lf 131955086458956) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091597) (lf 1130534364192292972) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10537279621) (lf 1080971123556745246) (lf 8781532974780047196196) (lf 10537279621)) (node (lf 101716973740197) (lf 8855256897381701435422) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 738675560569667598) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 1153012773199069192) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 12885450816) (lf 8781695105466144456742) (lf 1237015)) (node (lf 516147) (lf 1008918473160097832) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 1107967979960582166) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 9002749776382260445198) (lf 3195139) (lf 3195139))) (node (node (lf 6509813789) (lf 1135001673762045996) (lf 9003083072441500418116) (lf 6509813789)) (node (lf 1614019) (lf 11677581358) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 107762542051396) (lf 16443580645) (lf 16443580645)) (node (lf 3293511) (lf 7969822183543728963604) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1220741) (lf 116557896908867) (lf 1098960780235767830) (lf 1220741)) (node (lf 1433647) (lf 963856087936253980) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756686) (lf 123159530176596) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110620845065368920025317422) (lf 140754334679156) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 116561319460904) (lf 1107975676206120996) (lf 1171471)) (node (lf 9002839869819446395028) (lf 10603839518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1071941932995690510) (lf 6510288983) (lf 6510288983)) (node (lf 135805928128694) (lf 1153029265873731592) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 963870386419851410) (lf 138551552344142) (lf 7969885253729721565240) (lf 963870386419851410)) (node (lf 2056363) (lf 1080987063388209192) (lf 2056363) (lf 2056363)) (node (lf 123160269340830) (lf 1062939682415673380) (lf 123160269340830) (lf 123160269340830)) (node (lf 3293455) (lf 7969885230639977381902) (lf 3293455) (lf 3293455))) (node (node (lf 88255274378863047984037892) (lf 112159850348620) (lf 9003074066341757288518) (lf 88255274378863047984037892)) (node (lf 56630687948871) (lf 9298077846437966217268) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927719) (lf 140750642962500) (lf 7449927719) (lf 7449927719)) (node (lf 3539285) (lf 1107966880113098772) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4765048839) (lf 864780749122306076) (lf 9076861016248450646038) (lf 4765048839)) (node (lf 1071961176664227982) (lf 774706000279437342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1130481580922486792) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211049) (lf 1153002877594271752) (lf 7584211049) (lf 7584211049))) (node (node (lf 711647915559436422) (lf 954857689941966892) (lf 9076897052742051069988) (lf 711647915559436422)) (node (lf 101717107859607) (lf 918828887084204072) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608356753915930) (lf 1130512368053829652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693418338057388088) (lf 9076770936559321677832) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 729109) (lf 1135039058432458864) (lf 8781623057767711047736) (lf 729109)) (node (lf 16980123837) (lf 7822284272944942678060) (lf 16980123837) (lf 16980123837)) (node (lf 827427) (lf 972868789379727398) (lf 827427) (lf 827427)) (node (lf 3326245) (lf 1153049057485979662) (lf 3326245) (lf 3326245))) (node (node (lf 127005875364007) (lf 7084261378811794538524) (lf 140753058463824) (lf 127005875364007)) (node (lf 14564237449) (lf 963870381587415094) (lf 14564237449) (lf 14564237449)) (node (lf 7584161833) (lf 118755510911056) (lf 7584161833) (lf 7584161833)) (node (lf 3490145) (lf 1153052356423565332) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 90119) (lf 3408249) (lf 8781397859094644441110) (lf 90119)) (node (lf 31338833158153) (lf 7527046286976412385308) (lf 9003074085033454960744) (lf 31338833158153)) (node (lf 12249052440094493458500) (lf 9298239982621621616704) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129722466349) (lf 140751985139800) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171595) (lf 864780749256523806) (lf 828752496758816804) (lf 1171595)) (node (lf 12282388627) (lf 7084333437505344225310) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1062934733338279944) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 9002749773083725561864) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 12080930868) (lf 1044926379995037734) (lf 99516339626131)) (node (lf 3825639465) (lf 918834384642424872) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 1130512368188047382) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 8781325797102559870990) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 990895282651873428) (lf 94567664025640) (lf 9076689904751377694788) (lf 990895282651873428)) (node (lf 141300197728441) (lf 819750794927980590) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 1044936279022436408) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7969732111551181389844) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 116561319460899) (lf 1153029266813255702) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 100066027552796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556239) (lf 14227767374) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 1108015261108060268) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758603409) (lf 10603749406) (lf 891802891542118436) (lf 13758603409)) (node (lf 134702322573461) (lf 7896071241543333707806) (lf 134702322573461) (lf 134702322573461)) (node (lf 122609976533143) (lf 1130504671069667342) (lf 122609976533143) (lf 122609976533143)) (node (lf 1135041812513980596) (lf 7969822176946659196936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5838921751) (lf 954875284275494988) (lf 9076861025044543668262) (lf 5838921751)) (node (lf 1548467) (lf 117653516173352) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 1130494776941264932) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 747675608838094862) (lf 3482023) (lf 3482023))) (node (node (lf 532509) (lf 11678122030) (lf 1071965570347958342) (lf 532509)) (node (lf 1613893) (lf 8855401021365870575662) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 972885279906660420) (lf 15906676933) (lf 15906676933)) (node (lf 3490125) (lf 9076626827968315326484) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 1335440) (lf 8707836062781040951318) (lf 13221666949)) (node (lf 61026049777679) (lf 8265096193911231774748) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 132507192058031) (lf 9076437670186895654920) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961593097067773902854) (lf 131952334995496) (lf 8781623046772594769956) (lf 9961593097067773902854)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 1107970730014720014) (lf 6510288981) (lf 6510288981)) (node (lf 7986913385) (lf 9076689871766028861448) (lf 7986913385) (lf 7986913385))) (node (node (lf 188437) (lf 1135023665269669972) (lf 9002902921859335503928) (lf 188437)) (node (lf 4362575917) (lf 16107044904) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 1098968479434702884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 972855590743834638) (lf 3408153) (lf 3408153))) (node (node (lf 810742502000967812) (lf 131951059927118) (lf 1153055658313941062) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 116560312827956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 1130522267014070342) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 9002983966861419020308) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 107212853329948) (lf 1153052356557783062) (lf 13355786375)) (node (lf 4362461225) (lf 86866653413406) (lf 4362461225) (lf 4362461225)) (node (lf 102762974708232082422267924) (lf 738675560167014408) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584194641) (lf 7305586267904576503816) (lf 7584194641) (lf 7584194641))) (node (node (lf 783713206178758790) (lf 1135001675037114412) (lf 828753596270444582) (lf 783713206178758790)) (node (lf 135801968418967) (lf 11543085096) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 1130522263658627092) (lf 2056413) (lf 2056413)) (node (lf 1007731) (lf 1153049057083326472) (lf 1007731) (lf 1007731))) (node (node (lf 466953) (lf 16913031292) (lf 8707908139066776682552) (lf 466953)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1062940781927301158) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 9003083042754686468110) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 8264852999531353325596) (lf 140753326932048) (lf 1035923583015338118)) (node (lf 118760544960648) (lf 123157516910646) (lf 118760544960648) (lf 118760544960648)) (node (lf 131957033582820) (lf 129752774836304) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195235) (lf 6125057705276382412822) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 7305739397988488773654) (lf 1204357)) (node (lf 7046897705) (lf 9297933718055750565916) (lf 9076870068527682142312) (lf 7046897705)) (node (lf 13758980293) (lf 13690847308) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873101) (lf 1071984265065775208) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624270987) (lf 86866653634590) (lf 8781478931584518651940) (lf 13624270987)) (node (lf 1482805) (lf 810734799580200990) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1098963530357309448) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566579) (lf 7305658325498614562824) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670533) (lf 13087719478) (lf 1107976775717748774) (lf 117108525670533)) (node (lf 466985) (lf 918839882200645672) (lf 466985) (lf 466985)) (node (lf 8389369933) (lf 1044920335768289302) (lf 8389369933) (lf 8389369933)) (node (lf 141304224555201) (lf 6789140487533087719438) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 105014031999119) (lf 117657408553000) (lf 1098986069003206724) (lf 105014031999119)) (node (lf 140750441922748) (lf 8265006131814288850990) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1071957876786708536) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 1153011674492731412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 107212988088350) (lf 8707754997987748134934) (lf 4630585349)) (node (lf 11611234469) (lf 7896071240443822080028) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929465358) (lf 1080987063388209230) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 1099009161364930670) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13758734469) (lf 95668450738216) (lf 9002902910864219226148) (lf 13758734469)) (node (lf 101716973625493) (lf 8855355976573503766558) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571222) (lf 1130512367651176462) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 9002839845076273135624) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532435) (lf 1135019269370642508) (lf 1153055656166457382) (lf 118208171532435)) (node (lf 1564851) (lf 963886874261880872) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 1130512369127571492) (lf 6510338127) (lf 6510338127)) (node (lf 3211529) (lf 7305739393590442262542) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 864791193677463606) (lf 8560262136579375169606) (lf 303139)) (node (lf 14295867589) (lf 123156980039726) (lf 14295867589) (lf 14295867589)) (node (lf 15369543845) (lf 1062957274601717828) (lf 15369543845) (lf 15369543845)) (node (lf 3539279) (lf 891794095449096212) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543577607) (lf 89620666974236) (lf 1153040261929697302) (lf 1543577607)) (node (lf 105015105872015) (lf 8855401011470265925660) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309182611) (lf 131956428636256) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268718) (lf 6789068426640514777096) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87420906365067) (lf 1335336) (lf 8707908128071660404772) (lf 87420906365067)) (node (lf 93696104703966975552176150) (lf 117658348077086) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384981) (lf 738675560972320788) (lf 14564384981) (lf 14564384981)) (node (lf 7986815033) (lf 1062924286098538504) (lf 7986815033) (lf 7986815033))) (node (node (lf 188425) (lf 1008923975214694486) (lf 1044936275599687736) (lf 188425)) (node (lf 4094074909) (lf 7527082324569524437036) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 140754334023716) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522845) (lf 8560262105793049591822) (lf 3522845) (lf 3522845))) (node (node (lf 8412526040113556504708) (lf 14362476630) (lf 1071975465952673872) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 123157382692916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1130533262130511942) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 9003056024455457079316) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208417415) (lf 1008913529384468508) (lf 7231871364596804927524) (lf 11208417415)) (node (lf 7583670313) (lf 1134993975837786142) (lf 7583670313) (lf 7583670313)) (node (lf 119311307530389) (lf 828747552714588168) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363561) (lf 8781325793804024987656) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 8781478932684030279718) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 954858784151683112) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056415) (lf 1130533258775068692) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1153051256106614792) (lf 2056427) (lf 2056427))) (node (node (lf 10330573028832359645192) (lf 954848892573876252) (lf 1153049060304551992) (lf 10330573028832359645192)) (node (lf 4228309023) (lf 1080958476085739564) (lf 4228309023) (lf 4228309023)) (node (lf 1876131) (lf 1098969578946330662) (lf 1876131) (lf 1876131)) (node (lf 3244337) (lf 7305586274501646270484) (lf 3244337) (lf 3244337))) (node (node (lf 31338833174565) (lf 774704900767809564) (lf 140753863868496) (lf 31338833174565)) (node (lf 127557845942408) (lf 1080969471202017344) (lf 127557845942408) (lf 127557845942408)) (node (lf 7315742763) (lf 138005084799056) (lf 7315742763) (lf 7315742763)) (node (lf 3228009) (lf 738672807629848598) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 8707691947592964833302) (lf 1204359)) (node (lf 3154485291) (lf 95667980976156) (lf 9003083094431732973676) (lf 3154485291)) (node (lf 15906480325) (lf 117661435084876) (lf 15906480325) (lf 15906480325)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13758505099) (lf 963877533244899358) (lf 7305793448880598712356) (lf 13758505099)) (node (lf 93089501971846011145191444) (lf 9297969747952281223198) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441748119) (lf 140747891343368) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 8707610875103090622472) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087519248530) (lf 954870336271843392) (lf 9002983976757023670310) (lf 954862087519248530)) (node (lf 12416630964) (lf 1135012667535654952) (lf 12416630964) (lf 12416630964)) (node (lf 15101305037) (lf 1071941933532561430) (lf 15101305037) (lf 15101305037)) (node (lf 141304157438144) (lf 7969732108252646506510) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 999903581552459918) (lf 783720902826508332) (lf 8781695121958818873412) (lf 999903581552459918)) (node (lf 565315) (lf 954858784151945262) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 140749837656120) (lf 7852564549) (lf 7852564549)) (node (lf 3162439) (lf 7969741118750436147220) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122437) (lf 105564056191040) (lf 972859988790345750) (lf 1122437)) (node (lf 130304812884133) (lf 7822338307344378200092) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 16912449614) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 140753461534830) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828891648376964) (lf 112161125400616) (lf 1044925280483409956) (lf 918828891648376964)) (node (lf 134702322458773) (lf 963857187447881758) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1044920335231418382) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 882780299124572168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 117653516173379) (lf 8560172056890246201400) (lf 118209782210711)) (node (lf 1466539) (lf 14227767336) (lf 1466539) (lf 1466539)) (node (lf 6375989279) (lf 137999715794980) (lf 6375989279) (lf 6375989279)) (node (lf 3391755) (lf 8781478919489890746382) (lf 3391755) (lf 3391755))) (node (node (lf 1400995) (lf 954868683783176256) (lf 8707908146763358076998) (lf 1400995)) (node (lf 14295801989) (lf 7822284277342989189172) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 1098986071620747332) (lf 7986815079) (lf 7986815079)) (node (lf 3342673) (lf 1044916484390387732) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617368583) (lf 878297595318222876) (lf 9076843001849941131286) (lf 2617368583)) (node (lf 855780147877691534) (lf 123155772080156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 10402881616) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 8707529810309797806088) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938927759) (lf 810742501865848876) (lf 1153049058962374692) (lf 96217938927759)) (node (lf 135802102669491) (lf 131951999451166) (lf 135802102669491) (lf 135802102669491)) (node (lf 761939) (lf 1130504671472320532) (lf 761939) (lf 761939)) (node (lf 7852466233) (lf 140746615816200) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972877321) (lf 1135030262339436640) (lf 1107986671322398776) (lf 5972877321)) (node (lf 8389107741) (lf 9297969755648862617644) (lf 8389107741) (lf 8389107741)) (node (lf 140752589652184) (lf 891803996086911014) (lf 140752589652184) (lf 140752589652184)) (node (lf 3473695) (lf 9076770939857856561166) (lf 3473695) (lf 3473695))) (node (node (lf 88859811084653856798556166) (lf 16912613500) (lf 1062977062656868432) (lf 88859811084653856798556166)) (node (lf 15638143175) (lf 7896071254737473241142) (lf 15638143175) (lf 15638143175)) (node (lf 16577781927) (lf 1130538759688732742) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 9076861015148939018260) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 1135014318951071772) (lf 8560036937906308562980) (lf 1122313)) (node (lf 1369155862459154472) (lf 7084324430306089467934) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 134704738771093) (lf 891797947497889800) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753663541484) (lf 6125057697579801018376) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 1135014320159031342) (lf 882796791798988838) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 11677319208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 1130537656821645332) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 9002677718788222386190) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 221195) (lf 774706006990356510) (lf 9003083065844430651448) (lf 221195)) (node (lf 12953575583) (lf 8855401020266358947884) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 140754334040102) (lf 1892515) (lf 1892515)) (node (lf 3522869) (lf 8781325800401094754324) (lf 3522869) (lf 3522869))) (node (node (lf 2751782921) (lf 864776894657396764) (lf 9003056061838852423768) (lf 2751782921)) (node (lf 13758980235) (lf 8855392024062220468288) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1044953871208480856) (lf 16040943819) (lf 16040943819)) (node (lf 3244397) (lf 8781388851895389683734) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 7305658333195195957270) (lf 90117)) (node (lf 3825541157) (lf 1134992876326158364) (lf 9076870059731589120088) (lf 3825541157)) (node (lf 59928551710789) (lf 117660629778496) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478797) (lf 1130534362850115672) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79174032212100) (lf 107212987236382) (lf 1153012775078117412) (lf 79174032212100)) (node (lf 12282405043) (lf 8855211861385427648542) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 1130522262853320712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 8560027915313891016712) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 1008905283517022260) (lf 9076689888258703278118) (lf 5704491029)) (node (lf 3825655849) (lf 1135006070465789992) (lf 3825655849) (lf 3825655849)) (node (lf 6510321749) (lf 1130494776001740822) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 7305586271203111387150) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1286173) (lf 1008893187614048286) (lf 1153056756886061112) (lf 1286173)) (node (lf 1581121) (lf 131952938975276) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 138001057972280) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 6789140490831622602772) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3539325) (lf 882787995705966614) (lf 1597579)) (node (lf 11745452171) (lf 9297969746852769595420) (lf 1153056760509939822) (lf 11745452171)) (node (lf 61028331806791) (lf 138552156323916) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091565) (lf 1099008061853302892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11611021445) (lf 1134996726899245086) (lf 9002893903664964468772) (lf 11611021445)) (node (lf 101716973740181) (lf 100066161770526) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415255) (lf 1130493675953225742) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 7231952413996934955016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691241495) (lf 13087801408) (lf 9003056034351061729318) (lf 3691241495)) (node (lf 417835) (lf 1080976068271767592) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 1130538756467507222) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9076536752677232869390) (lf 3219847) (lf 3219847))) (node (node (lf 532511) (lf 11543904300) (lf 972886377069412422) (lf 532511)) (node (lf 1630403) (lf 8855392014166615818286) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 138001863278660) (lf 15638241477) (lf 15638241477)) (node (lf 3342663) (lf 8560117993903508357140) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1351813) (lf 131952335257712) (lf 1107967979624726550) (lf 1351813)) (node (lf 3154436111) (lf 1080949679992717340) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756684) (lf 9298239993616737894484) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 13503521126143666798638) (lf 140754334695542) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 43433863536651) (lf 117658683621416) (lf 140748494864420) (lf 43433863536651)) (node (lf 9002857884217955877012) (lf 7896161313535881281566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 1130534357884059662) (lf 6510288983) (lf 6510288983)) (node (lf 1112522164304265398) (lf 891787498379329544) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 639043) (lf 8560181064089500958776) (lf 963870385950048390)) (node (lf 2056347) (lf 1135030259721961512) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130533259848810532) (lf 1843297) (lf 1843297)) (node (lf 3326223) (lf 8560181040999756775438) (lf 3326223) (lf 3326223))) (node (node (lf 88255274414891845003001860) (lf 1080976070419546188) (lf 9076861042636729712710) (lf 88255274414891845003001860)) (node (lf 12027736550504854511682) (lf 112162266251316) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986798663) (lf 140754334285892) (lf 7986798663) (lf 7986798663)) (node (lf 3359063) (lf 140747421122580) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 864776894858919964) (lf 1153051257046138902) (lf 9597689991)) (node (lf 3154485289) (lf 783713199668396062) (lf 3154485289) (lf 3154485289)) (node (lf 102762974726248130400632900) (lf 698139315229851656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211025) (lf 6051207670890045292552) (lf 7584211025) (lf 7584211025))) (node (node (lf 783705509597364358) (lf 963864889196724268) (lf 1153055656032239652) (lf 783705509597364358)) (node (lf 135802102669479) (lf 1008900880973791272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827037) (lf 85222083919892) (lf 1827037) (lf 1827037)) (node (lf 1693417238545760312) (lf 1153040260990173192) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 3825377289) (lf 16107044931) (lf 9002983986652628320312) (lf 3825377289)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 876647) (lf 1130522264866586662) (lf 876647) (lf 876647)) (node (lf 3162407) (lf 9003074035555431710734) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427527) (lf 7526983236581629083676) (lf 1071986461069115472) (lf 127005338427527)) (node (lf 15637979273) (lf 12214452278) (lf 15637979273) (lf 15637979273)) (node (lf 13282160193960349040680) (lf 138003205521488) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3514795) (lf 9076897043945958047764) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 9076545764274534137878) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 7895981168451274506268) (lf 9076861061328427384936) (lf 57728185999397)) (node (lf 12249124504285802504266) (lf 131954281152576) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 68726792233005) (lf 140754334449752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1400971) (lf 878307491057238046) (lf 7969822192339821985828) (lf 1400971)) (node (lf 16308953267) (lf 783713201815928862) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 1130533257969762312) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 9076536749378697986056) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 13087703092) (lf 1062940778772955174) (lf 117108525670547)) (node (lf 466997) (lf 963870381587218472) (lf 466997) (lf 466997)) (node (lf 6241820749) (lf 85222218137622) (lf 6241820749) (lf 6241820749)) (node (lf 9335178535360133824700) (lf 9076473702282449567758) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1302559) (lf 95667175669800) (lf 1153030369411907652) (lf 1302559)) (node (lf 106115624304824) (lf 100067235512366) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315726437) (lf 1130531062167699512) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 89620667826204) (lf 891795194960723990) (lf 1089541)) (node (lf 1417261) (lf 7527136358968959959068) (lf 1417261) (lf 1417261)) (node (lf 61029271330887) (lf 1008923970718318670) (lf 61029271330887) (lf 61029271330887)) (node (lf 130307497500845) (lf 1108015258960576620) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13758734481) (lf 13087522846) (lf 7969885242734605287460) (lf 13758734481)) (node (lf 103916265447589) (lf 8855301933377975222302) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 882790748645785614) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513849524) (lf 8560117987306438590472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832447049751) (lf 1008918479804039244) (lf 9003083055948826001446) (lf 47832447049751)) (node (lf 1548459) (lf 123151745400872) (lf 1548459) (lf 1548459)) (node (lf 9298167940976408625308) (lf 828752501791981604) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3514795) (lf 7969741115451901263886) (lf 3514795) (lf 3514795))) (node (node (lf 794653) (lf 954862086713409588) (lf 1098987168514834502) (lf 794653)) (node (lf 11953940565911115702338) (lf 9298122879135705120814) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676901) (lf 1130522266879852612) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 1153022669609173012) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221798021) (lf 1179715) (lf 8781623039076013375510) (lf 13221798021)) (node (lf 96218744414351) (lf 8855392004271011168284) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 131957436268774) (lf 5534689829625983565832) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9961593105863866925062) (lf 131954482479144) (lf 9002983975657512042532) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 116558836432926) (lf 65424767508519) (lf 65424767508519)) (node (lf 729173) (lf 1130538755930636302) (lf 729173) (lf 729173)) (node (lf 7986913369) (lf 1153030365385375752) (lf 7986913369) (lf 7986913369))) (node (node (lf 1543675913) (lf 1135023667417153620) (lf 9076689898154307928120) (lf 1543675913)) (node (lf 4362575901) (lf 16912449576) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490649) (lf 1130537657895387172) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424537) (lf 1071934784022380558) (lf 3424537) (lf 3424537))) (node (node (lf 1026919682631049378) (lf 1179726) (lf 1153056757825585222) (lf 1026919682631049378)) (node (lf 15503909063) (lf 117659824472116) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 1153040261795479572) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134610055) (lf 954852741669879836) (lf 9076897045045469675542) (lf 10134610055)) (node (lf 7583686697) (lf 963857187447570462) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726246480931749908) (lf 1130493675550572552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161873) (lf 675614716265152520) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731956873) (lf 11544059948) (lf 7969822193439333613606) (lf 9731956873)) (node (lf 105015642742935) (lf 819750793317302312) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810587) (lf 1044920335634071572) (lf 1810587) (lf 1810587)) (node (lf 1007723) (lf 8781713103371979554824) (lf 1007723) (lf 1007723))) (node (node (lf 729097) (lf 711654512695427100) (lf 8781695115361749106744) (lf 729097)) (node (lf 16980091053) (lf 8265060173910305767468) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 1130533259983028262) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 1153052356020912142) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981061849222) (lf 8855148809891132719132) (lf 1099009158747635792) (lf 1035927981061849222)) (node (lf 127556637982856) (lf 131953610063926) (lf 127556637982856) (lf 127556637982856)) (node (lf 1925227) (lf 138004547862608) (lf 1925227) (lf 1925227)) (node (lf 3309923) (lf 6789140491931134230550) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 828744800177422358) (lf 1335429)) (node (lf 7046766601) (lf 94568469331996) (lf 1153052362060709992) (lf 7046766601)) (node (lf 15906480331) (lf 8265096220299510841420) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873069) (lf 1130534363923857512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 107212987547678) (lf 9002839860469435924516) (lf 13624500363)) (node (lf 31339638464533) (lf 7822230222052832739358) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 1130537656016338952) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566549) (lf 747672310303211528) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136348821) (lf 918839882200670272) (lf 140748629082150) (lf 117110136348821)) (node (lf 106115288719541) (lf 954868679756480552) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241755165) (lf 1130531059885998102) (lf 6241755165) (lf 6241755165)) (node (lf 141303419248833) (lf 7231862345302922264590) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 855771350710796430) (lf 131951059927080) (lf 1107993268392165444) (lf 855771350710796430)) (node (lf 140750441922744) (lf 105564793733166) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852630117) (lf 1130534360702631992) (lf 7852630117) (lf 7852630117)) (node (lf 3227973) (lf 6789149498030877360148) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 13087408168) (lf 8781541974282720559126) (lf 2483200005)) (node (lf 130303739125925) (lf 8855301932278463594524) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 15033172046) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1130537662861443182) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758734493) (lf 107214061027368) (lf 9076689887159191650340) (lf 13758734493)) (node (lf 134702591025317) (lf 9298077834343338311710) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076770979996205891734) (lf 85221681266702) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 9076626821371245559816) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 13690830915) (lf 1153056755678101542) (lf 118209782145171)) (node (lf 1564843) (lf 1008922871206674472) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 90165322481691) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 828740402130911246) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 100065222443062) (lf 8707836089169320017990) (lf 319523)) (node (lf 15369609413) (lf 131953073193006) (lf 15369609413) (lf 15369609413)) (node (lf 9003074085041038983332) (lf 1130533261996294212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178833) (lf 9002902902068126203924) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2617319431) (lf 107212853018652) (lf 8707908120375079010326) (lf 2617319431)) (node (lf 131404458746023) (lf 9298122869240100470812) (lf 131404458746023) (lf 131404458746023)) (node (lf 8929188018558074372242) (lf 138553498501216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436235950) (lf 666607517010395144) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 96216999387275) (lf 1597480) (lf 8781695104366632828964) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 8855446048566051340318) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 747682760227078164) (lf 15101272279) (lf 15101272279)) (node (lf 7986683961) (lf 1071931485487497224) (lf 7986683961) (lf 7986683961))) (node (node (lf 466967) (lf 1008923977362178134) (lf 1062950674377605176) (lf 466967)) (node (lf 8389107765) (lf 7822230229749414133804) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 1130504672680280102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359007) (lf 8707836058382994440206) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 15033565280) (lf 1098997064119550032) (lf 1368103)) (node (lf 14564253893) (lf 9298239976024551850036) (lf 14564253893) (lf 14564253893)) (node (lf 16040911047) (lf 1071965573368102982) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 1153049057888632852) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13355901063) (lf 1080953531236483100) (lf 7305658340891777351716) (lf 13355901063)) (node (lf 7583834157) (lf 10603528222) (lf 7583834157) (lf 7583834157)) (node (lf 121510599237781) (lf 1130504670667014152) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419347177) (lf 9002686722688942260232) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013707411) (lf 918841538044854318) (lf 9002839861568947552294) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1008901980485435432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1071941933398343700) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 9076870015751124008968) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1008892088102420508) (lf 8781713129760258621496) (lf 1269787)) (node (lf 4228243487) (lf 11543363628) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351)) (node (lf 3309873) (lf 675621313334919188) (lf 3309873) (lf 3309873))) (node (node (lf 22542605918217) (lf 783712100156768284) (lf 140753998102608) (lf 22542605918217)) (node (lf 5302231115) (lf 12885540928) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 135250333057104) (lf 16040960235) (lf 16040960235)) (node (lf 3309929) (lf 7969732112650693017622) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 8781478923887937257494) (lf 1335431)) (node (lf 3154468875) (lf 7084360458003596869660) (lf 9076870070726705397868) (lf 3154468875)) (node (lf 15906611405) (lf 8855446073854818779212) (lf 15906611405) (lf 15906611405)) (node (lf 139104396091621) (lf 1130538761970434152) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11611119755) (lf 1008895937332641822) (lf 882795692287361060) (lf 11611119755)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653084887) (lf 140754333794312) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576213) (lf 8781397851398063046664) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 1008913531800387648) (lf 9076770953051996094502) (lf 954862087049461892)) (node (lf 12886417590) (lf 12885426216) (lf 12886417590) (lf 12886417590)) (node (lf 16980386013) (lf 1130534358420930582) (lf 16980386013) (lf 16980386013)) (node (lf 141303352131776) (lf 8560027918612425900046) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8191210140077751713934) (lf 864785696119324716) (lf 1153049061109858372) (lf 8191210140077751713934)) (node (lf 581699) (lf 963865983540903982) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 140754334187576) (lf 7852564517) (lf 7852564517)) (node (lf 3211591) (lf 9002758786880050085908) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 105562780491840) (lf 1044917583902015510) (lf 10000343173)) (node (lf 15906218149) (lf 8855355975473992138780) (lf 15906218149) (lf 15906218149)) (node (lf 1513262256791076940) (lf 8855401042256591503444) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1957999) (lf 140754334629998) (lf 1957999) (lf 1957999))) (node (node (lf 918828892453732490) (lf 112163272884264) (lf 1062939679261327396) (lf 918828892453732490)) (node (lf 6936804533563976614036) (lf 1008893184392675358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348821) (lf 1130531059349127182) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805189939383) (lf 8707745983091911983112) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118209782145159) (lf 123156241842254) (lf 9002893914660080746552) (lf 118209782145159)) (node (lf 1466523) (lf 1008923970718318632) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 972867689868099620) (lf 15101321431) (lf 15101321431)) (node (lf 3522827) (lf 9002839848374808018958) (lf 3522827) (lf 3522827))) (node (node (lf 1466531) (lf 1008911879311720512) (lf 8781695123058330501190) (lf 1466531)) (node (lf 15369543813) (lf 9298023803242437673012) (lf 15369543813) (lf 15369543813)) (node (lf 7047274567) (lf 1130537660042870852) (lf 7047274567) (lf 7047274567)) (node (lf 3375445) (lf 1062930883168305172) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764852231) (lf 810737553593761820) (lf 1153049058022850582) (lf 4764852231)) (node (lf 1071961176664260774) (lf 9298239962830412316700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 130852286586990) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 8781316786604770230280) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911371) (lf 864785690951942188) (lf 9076861023945032040484) (lf 96217938911371)) (node (lf 105015777091751) (lf 138549069316126) (lf 105015777091751) (lf 105015777091751)) (node (lf 761883) (lf 882790749048438804) (lf 761883) (lf 761883)) (node (lf 7047159865) (lf 8560262102494514708488) (lf 7047159865) (lf 7047159865))) (node (node (lf 5973155863) (lf 1135030264486920288) (lf 140749837041720) (lf 5973155863)) (node (lf 12953559221) (lf 98967589650476) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 1130512369261789222) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 8707908115977032499214) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 711654505716105244) (lf 1071984262045827152) (lf 88859811120682653817520134)) (node (lf 14564253833) (lf 8265006136212335362102) (lf 14564253833) (lf 14564253833)) (node (lf 15503777959) (lf 140750777180230) (lf 15503777959) (lf 15503777959)) (node (lf 3408225) (lf 1153051256911921172) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2751537159) (lf 10940022812) (lf 8707610890496253411364) (lf 2751537159)) (node (lf 1369155863667130408) (lf 7527046288075924013086) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 134704470204565) (lf 1130512367248523272) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541480) (lf 6789140484234552836104) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161436819) (lf 11678277678) (lf 8560172046994641551398) (lf 14161436819)) (node (lf 1515577) (lf 819754091852234792) (lf 1515577) (lf 1515577)) (node (lf 2056395) (lf 1130538756333289492) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 1153002877996924942) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1286299) (lf 819742003264143390) (lf 9076870042139403075640) (lf 1286299)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 882806692436803640) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 9002686729286012026900) (lf 3359031) (lf 3359031))) (node (node (lf 7046766631) (lf 954848888546983964) (lf 9076843038133824847960) (lf 7046766631)) (node (lf 15772246155) (lf 9298113881832055013440) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 1130531064315183192) (lf 16040943787) (lf 16040943787)) (node (lf 3162479) (lf 9002749780780306956310) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 747680006884605974) (lf 286725)) (node (lf 2751766537) (lf 10469310492) (lf 9076897081329353392216) (lf 2751766537)) (node (lf 51132727140421) (lf 8855446067257749012544) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930637) (lf 1130537661385048152) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 774708756708950046) (lf 7231952429390097743908) (lf 1138699)) (node (lf 12148170899) (lf 9297933719155262193694) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1044920334828765192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 8707601867903835865096) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 1080962877555081268) (lf 1153030367398641702) (lf 5704687637)) (node (lf 466999) (lf 12080021544) (lf 466999) (lf 466999)) (node (lf 6510321741) (lf 882790749182656534) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 7969669057857863204878) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10478164998020038606868) (lf 1080950781652107294) (lf 891820483728162884) (lf 10478164998020038606868)) (node (lf 532537) (lf 138550008840236) (lf 532537) (lf 532537)) (node (lf 1597603) (lf 972878684984377400) (lf 1597603) (lf 1597603)) (node (lf 3391803) (lf 7305649324896429572116) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3383707) (lf 7969876227838769135638) (lf 1335443)) (node (lf 15772016811) (lf 98966515908636) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 963886874261880910) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057627309) (lf 1130537662727225452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758505093) (lf 1134993975838007326) (lf 9076680879959936892964) (lf 13758505093)) (node (lf 134702591025331) (lf 7527136360068471586846) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 747682759824424974) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664330421) (lf 7305739390291907379208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838725143) (lf 112163272900684) (lf 9076843010646034153510) (lf 5838725143)) (node (lf 94905178124558540946620442) (lf 1135019264605519912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 140754333909014) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 1153011674090078222) (lf 3350935) (lf 3350935))) (node (node (lf 794655) (lf 864786795630952494) (lf 1044943972181082182) (lf 794655)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 972885277557686299) (lf 15638241445) (lf 15638241445)) (node (lf 3391821) (lf 8707691946493453205524) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1613957) (lf 131954482741360) (lf 140747555340310) (lf 1613957)) (node (lf 7449468967) (lf 10469621788) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 131955623329876) (lf 5839167571) (lf 5839167571)) (node (lf 13503521126143398363182) (lf 6789041405042750504968) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 43433863667727) (lf 123156241842216) (lf 8560262117887677497380) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 8265096195010743402526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 729175) (lf 1098963530759962638) (lf 729175) (lf 729175)) (node (lf 135805122822326) (lf 7969885227341442498568) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 963870386419851398) (lf 1597518) (lf 8707755016679445807160) (lf 963870386419851398)) (node (lf 9224227824150015983770) (lf 15033172008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321753) (lf 1071946881670430756) (lf 6510321753) (lf 6510321753)) (node (lf 3162391) (lf 9076689875064563744782) (lf 3162391) (lf 3162391))) (node (node (lf 88255274414894044026257412) (lf 1135019265948090444) (lf 9003083073541012045894) (lf 88255274414894044026257412)) (node (lf 12027664488512300269574) (lf 12080234548) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986798631) (lf 108862053679174) (lf 7986798631) (lf 7986798631)) (node (lf 3408215) (lf 8560262109091584475156) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134560903) (lf 878307490923020316) (lf 9003083047152732979222) (lf 10134560903)) (node (lf 4362461229) (lf 864777994169024542) (lf 4362461229) (lf 4362461229)) (node (lf 102762089264516544363790356) (lf 698140414741495816) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695761) (lf 6124994647185017716744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 783713206245908618) (lf 1008900885470511148) (lf 1153056755543883812) (lf 783713206245908618)) (node (lf 135802102669463) (lf 1080958476085461032) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810643) (lf 137998642053140) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 8707908112678497615880) (lf 2056315) (lf 2056315))) (node (node (lf 5972860937) (lf 16912769148) (lf 9076770962947600744504) (lf 5972860937)) (node (lf 12685058205) (lf 8855301941074556616748) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 1044926383417786406) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 9076861011850404134926) (lf 3211559) (lf 3211559))) (node (node (lf 819750800901554310) (lf 711654508266242076) (lf 1099008059235991632) (lf 819750800901554310)) (node (lf 15638143113) (lf 116560447045686) (lf 15638143113) (lf 15638143113)) (node (lf 16175145191) (lf 127553751547984) (lf 16175145191) (lf 16175145191)) (node (lf 3539297) (lf 1153055654958497812) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1153012774138593302) (lf 1106053)) (node (lf 57727112224777) (lf 8264916049926136627228) (lf 1153051262549065832) (lf 57727112224777)) (node (lf 12249124504285601153092) (lf 138551351017536) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 1062977065811017832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1663115) (lf 918821190502998046) (lf 8560118002699601379364) (lf 1663115)) (node (lf 16308920467) (lf 8855220868584682405918) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 1071941932593037320) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 954863182198366262) (lf 1071947978161913894) (lf 117110136283283)) (node (lf 4362543145) (lf 1008906378532012072) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 137998776270870) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686305) (lf 1153003977508569102) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 2080563215) (lf 105562780467240) (lf 972885277557784644) (lf 2080563215)) (node (lf 1153027620231151800) (lf 864786791201767470) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 1062950677531951160) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 8707601874500905631764) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 107212853870620) (lf 7969885235038023893014) (lf 1409359877)) (node (lf 7315234853) (lf 864776895597117468) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 1080981565829988430) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127393965) (lf 1130538762238869612) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11611119749) (lf 94568939094056) (lf 8560181053094384680996) (lf 11611119749)) (node (lf 103916265447573) (lf 105563719991326) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571270) (lf 1130511268139532302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1103514964915290292) (lf 8707691939896383438856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 84023517546408279781031942) (lf 1080976073842098252) (lf 9076870032243798425638) (lf 84023517546408279781031942)) (node (lf 1548443) (lf 131948912164904) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8781397854696597929998) (lf 3547567) (lf 3547567))) (node (node (lf 6510092317) (lf 1135006071808557108) (lf 1107994367903793222) (lf 6510092317)) (node (lf 11953940561512599404548) (lf 117659421818926) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 1044942876092203076) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 9002893894868871446548) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 1597584) (lf 9002983967960930648086) (lf 1105927)) (node (lf 131403384971431) (lf 9298113862040845713436) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 6051198663690790535176) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105864873598986) (lf 138549404860456) (lf 9076770951952484466724) (lf 9961593105864873598986)) (node (lf 65424633159703) (lf 8855401012569777553438) (lf 65424633159703) (lf 65424633159703)) (node (lf 794713) (lf 140754333843470) (lf 794713) (lf 794713)) (node (lf 7986913337) (lf 972852292208951304) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825393685) (lf 14227767363) (lf 1153030368606601272) (lf 3825393685)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 141302345474265) (lf 1107975678689460260) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522841) (lf 1107963581578215438) (lf 3522841) (lf 3522841))) (node (node (lf 1026915284114751620) (lf 1135023663994601556) (lf 1044953867785797712) (lf 1026915284114751620)) (node (lf 14430036103) (lf 8855446060660679245876) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1130531063107223622) (lf 15638257863) (lf 15638257863)) (node (lf 3359067) (lf 8707908119275567382548) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208351879) (lf 954870333855924252) (lf 1153056754604359702) (lf 11208351879)) (node (lf 7583834159) (lf 1008893184392364062) (lf 7583834159) (lf 7583834159)) (node (lf 102762974726248130400518164) (lf 747682759421771784) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 7969669054559328321544) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731948680) (lf 11543273516) (lf 8560118003799113007142) (lf 9731948680)) (node (lf 135801968320663) (lf 864786790262095912) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827027) (lf 1130531059751780372) (lf 1827027) (lf 1827027)) (node (lf 2072827) (lf 9003074032256896827400) (lf 2072827) (lf 2072827))) (node (node (lf 729145) (lf 810733704497758236) (lf 9003056044246666379320) (lf 729145)) (node (lf 16980091037) (lf 112161729380396) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 1071947981182058534) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 1153056754067488782) (lf 3457325) (lf 3457325))) (node (node (lf 8486322024707295297670) (lf 9297870667660967264284) (lf 1108016358136594512) (lf 8486322024707295297670)) (node (lf 1044953874094915720) (lf 138550679928886) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 7449976939) (lf 130852286480464) (lf 7449976939) (lf 7449976939)) (node (lf 3178857) (lf 7231862349700968775702) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 7969822184643240591382) (lf 1597573)) (node (lf 57728185999369) (lf 7084333436405832597532) (lf 9076897090125446414440) (lf 57728185999369)) (node (lf 130306960629957) (lf 8855392030659290234956) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 1099005862830047336) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10537279627) (lf 954849988058832926) (lf 9076626836764408348708) (lf 10537279627)) (node (lf 64325255864357) (lf 8264952079822667284510) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 1107970729612066824) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566517) (lf 7969741112153366380552) (lf 8389566517) (lf 8389566517))) (node (node (lf 810733704834072708) (lf 105564055650368) (lf 8560262118987189125158) (lf 810733704834072708)) (node (lf 105565532897460) (lf 1008911876090232872) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885)) (node (lf 141304157569248) (lf 7305649321597894688782) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 999886538786652302) (lf 138548129792040) (lf 140750642348100) (lf 999886538786652302)) (node (lf 140750441906360) (lf 8855355985369596788782) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693637) (lf 1130537659237564472) (lf 7315693637) (lf 7315693637)) (node (lf 3293509) (lf 7231871355800711905300) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 95668451541038) (lf 9076689879462610255894) (lf 4630683653)) (node (lf 15906218155) (lf 9298023790048298139676) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434573) (lf 1135039055815114830) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 1108016360619688046) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 774704907479498884) (lf 98966985670696) (lf 1153030367264423972) (lf 774704907479498884)) (node (lf 134702591025301) (lf 112160789856286) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061472918) (lf 137998239399950) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 1153022668803866632) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 13691805772) (lf 7305793459875714990136) (lf 100615985488007)) (node (lf 1564827) (lf 1080980466318344232) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 90170356006948) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 7969822180245194080270) (lf 3293449) (lf 3293449))) (node (node (lf 1351843) (lf 12214992950) (lf 8781623065464292442182) (lf 1351843)) (node (lf 13758931077) (lf 138550143057966) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 1071964473856475204) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 1153030366190682132) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4764803079) (lf 774708756574732316) (lf 8781695096670051434518) (lf 4764803079)) (node (lf 131403384938639) (lf 117658213859356) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 138554572243056) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 7969660047360073564168) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 87420906365063) (lf 783720904101576748) (lf 9003056033251550101540) (lf 87420906365063)) (node (lf 101717107957927) (lf 123155906297886) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272277) (lf 1130494775867523092) (lf 15101272277) (lf 15101272277)) (node (lf 7852597337) (lf 1098953083654373384) (lf 7852597337) (lf 7852597337))) (node (node (lf 729111) (lf 14362001475) (lf 1071957873766563896) (lf 729111)) (node (lf 4094009373) (lf 8264952087519248678956) (lf 4094009373) (lf 4094009373)) (node (lf 140752589668572) (lf 882796796832153638) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408159) (lf 8781623034677966864398) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 1135039057157390448) (lf 1108004263508508752) (lf 30239724216359)) (node (lf 15637995717) (lf 131953475846196) (lf 15637995717) (lf 15637995717)) (node (lf 16040911015) (lf 1130534361642156102) (lf 16040911015) (lf 16040911015)) (node (lf 3490139) (lf 8781713109969049321492) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13356032135) (lf 1080971123422527516) (lf 747687703466000420) (lf 13356032135)) (node (lf 7583834153) (lf 6420241643651337650206) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771141) (lf 882790748243132424) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837160) (lf 9076473698983914684424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 107214061289518) (lf 9076626837863919976486) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1080959575597105192) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 1130534358286712852) (lf 1728715) (lf 1728715)) (node (lf 14020088513050675347548) (lf 1153052355618258952) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 237595) (lf 10470162460) (lf 9003074058645175894072) (lf 237595)) (node (lf 12953575607) (lf 8265096202707324796972) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1107976778201088038) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 7969669061156398088212) (lf 3391797) (lf 3391797))) (node (node (lf 57727112241189) (lf 810733698323644444) (lf 8707908156658962727000) (lf 57727112241189)) (node (lf 5302214667) (lf 7896161332227578953792) (lf 5302214667) (lf 5302214667)) (node (lf 15906726091) (lf 138005219033168) (lf 15906726091) (lf 15906726091)) (node (lf 3342697) (lf 8560027923010472411158) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 9076626829067826954262) (lf 1597575)) (node (lf 11745468587) (lf 7527082315773431414812) (lf 9076897092324469669996) (lf 11745468587)) (node (lf 1062970472097464516) (lf 9298167931624653324364) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057823949) (lf 140754334580840) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758603403) (lf 1008893184392585246) (lf 7969876235535350530084) (lf 13758603403)) (node (lf 93091568025198314593337364) (lf 7084369466302363254814) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122610110881943) (lf 698139315632504846) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664576181) (lf 9002758780282980319240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822230220957683957892) (lf 1135012667535679552) (lf 1153040263003439142) (lf 7822230220957683957892)) (node (lf 12886417588) (lf 954875276826345512) (lf 12886417588) (lf 12886417588)) (node (lf 15101304989) (lf 1098963531296833558) (lf 15101304989) (lf 15101304989)) (node (lf 1157563658807279808) (lf 8707601871202370748430) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 253981) (lf 918828891647868972) (lf 9076861041537218084932) (lf 253981)) (node (lf 614467) (lf 1008901980485697582) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 891820488761327684) (lf 6778560549) (lf 6778560549)) (node (lf 3227975) (lf 7231952420594004721684) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 10939924558) (lf 1062931982679932950) (lf 11074084997)) (node (lf 15906349229) (lf 9298077833243826683932) (lf 15906349229) (lf 15906349229)) (node (lf 1513271052884099148) (lf 117661971955796) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129856700463) (lf 1130538762775740532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918828892453683332) (lf 10939383848) (lf 1071946878650286116) (lf 918828892453683332)) (node (lf 9002857885867424759972) (lf 1080950779504345118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973401685) (lf 1062934733740933134) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259798) (lf 9002893888271801679880) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 819742003734659206) (lf 131948912164899) (lf 1153029269094957112) (lf 819742003734659206)) (node (lf 2056371) (lf 1080981565829988392) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 1044925283906158628) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 1153022669206519822) (lf 3162383) (lf 3162383))) (node (node (lf 29140078370853) (lf 1080969473349779520) (lf 9076843028238220197958) (lf 29140078370853)) (node (lf 8412670172895966150788) (lf 7822338320538517733428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1107993270875504708) (lf 7047274535) (lf 7047274535)) (node (lf 3391829) (lf 1071938082557263892) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617434119) (lf 878300893853155356) (lf 8781713111068560949270) (lf 2617434119)) (node (lf 1071952929991475342) (lf 131951865233436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 138005084799003) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211053) (lf 9002677715489687502856) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 9003083054849314373668) (lf 96217938911367)) (node (lf 105015777091735) (lf 783720896249823272) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 1130511268542185492) (lf 680011) (lf 680011)) (node (lf 1693418338862825528) (lf 8707836055084459556872) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 172041) (lf 15033172035) (lf 8560262128882793775160) (lf 172041)) (node (lf 12953559213) (lf 100067101294636) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 91269867634726) (lf 876645) (lf 876645)) (node (lf 3195173) (lf 8781695092272004923406) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 6346391615862070296604) (lf 1099005860212703312) (lf 88859811120685952352403462)) (node (lf 15637995657) (lf 105565330604086) (lf 15637995657) (lf 15637995657)) (node (lf 9076870068535266164902) (lf 140754334302278) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440993) (lf 9003083046053221351444) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188972292462395396) (lf 10469531676) (lf 8781397866791225835556) (lf 1188972292462395396)) (node (lf 1369155863667114024) (lf 774706002561171486) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 9003002018649834406084) (lf 85221278613512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663525096) (lf 7305649318299359805448) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7748434236364146507923) (lf 11677491246) (lf 1153029267886997542) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 864790088797028392) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 140747891441684) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 6051207674188580175886) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302683) (lf 864777999537930270) (lf 1153052358839484472) (lf 1302683)) (node (lf 12819292319) (lf 8855446056262632734764) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1130511270958104632) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 9076473705580984451092) (lf 3408183) (lf 3408183))) (node (node (lf 31338833174537) (lf 963856087935942684) (lf 8781713147352444665944) (lf 31338833174537)) (node (lf 1053954476615417994) (lf 116561118134336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15772246187) (lf 1062968269717995608) (lf 15772246187) (lf 15772246187)) (node (lf 3244399) (lf 9076536757075279380502) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 7969741119849947774998) (lf 548869)) (node (lf 7046766629) (lf 6420241642551826022428) (lf 8781713156148537688168) (lf 7046766629)) (node (lf 59928820162629) (lf 123158187999296) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 1130538760896692312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9814001136677396004875) (lf 774706001822973982) (lf 7305739405685070168100) (lf 9814001136677396004875)) (node (lf 16308936883) (lf 94568603549726) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 1130531058946473992) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662515) (lf 8781388844198808289288) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 972868784883367974) (lf 46732801187861)) (node (lf 3825639465) (lf 864791188308672552) (lf 3825639465) (lf 3825639465)) (node (lf 8389402717) (lf 891797948437413910) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 8707538820807587446798) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684861589) (lf 10604380190) (lf 7969885260326791331908) (lf 12684861589)) (node (lf 141300197744825) (lf 98967723868206) (lf 141300197744825) (lf 141300197744825)) (node (lf 8929278100447367282850) (lf 1130522266074546232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440955) (lf 738671708118220820) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 13086556195) (lf 9076680872263355498518) (lf 1597587)) (node (lf 15771984011) (lf 7084369465202851627036) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 1080980466318344270) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 1108015258624950299) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11611119761) (lf 10940039198) (lf 1153029267752779812) (lf 11611119761)) (node (lf 134702322573477) (lf 864777995108745246) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164759) (lf 1130494775464869902) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980628) (lf 828737103596027912) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5838659591) (lf 954875276826345539) (lf 1153049059096592422) (lf 5838659591)) (node (lf 1564861) (lf 13690830888) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 747687708499165220) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 7305658328797149446158) (lf 3449251) (lf 3449251))) (node (node (lf 6510092319) (lf 95667175931950) (lf 1062958370958999622) (lf 6510092319)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 972885282054144068) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 9002839851673342902292) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 138548129792067) (lf 8560262110191096102934) (lf 11074183301)) (node (lf 7449468943) (lf 7896161312436369653788) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 138552693194836) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 639585919246123016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9961448981879698046982) (lf 123158389325864) (lf 8707836070477622345764) (lf 9961448981879698046982)) (node (lf 1499191) (lf 8855392005370522796062) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 1130537656418992142) (lf 6510288981) (lf 6510288981)) (node (lf 1112522164304265398) (lf 8707754990291166740488) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551422750854) (lf 1008922877850550356) (lf 8781541992974418231352) (lf 7896026205551422750854)) (node (lf 1548349) (lf 1135039055815114792) (lf 1548349) (lf 1548349)) (node (lf 6510288977) (lf 1130534359360454692) (lf 6510288977) (lf 6510288977)) (node (lf 3277079) (lf 1153030365788028942) (lf 3277079) (lf 3277079))) (node (node (lf 125906229502117) (lf 13691387980) (lf 1153052359779008582) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 8265096207105371308084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6912794663) (lf 138001997496390) (lf 6912794663) (lf 6912794663)) (node (lf 3424599) (lf 8707836061681529323540) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 918841536836894748) (lf 9076870023447705403414) (lf 11208302727)) (node (lf 7583686701) (lf 918821190502776862) (lf 7583686701) (lf 7583686701)) (node (lf 102762974726248130400632852) (lf 1130485978969063432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 6789077433839769534472) (lf 7584194665) (lf 7584194665))) (node (node (lf 783713206245908614) (lf 1080971124496269356) (lf 7305739406784581795878) (lf 783713206245908614)) (node (lf 100617327796375) (lf 1135001672419213352) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 972862741596012564) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 9003056017858387312648) (lf 1024123) (lf 1024123))) (node (node (lf 5973155861) (lf 16912449603) (lf 1153040264211398712) (lf 5973155861)) (node (lf 16980091061) (lf 9298023798844391161900) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 1130531060959739942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 1153051256509267982) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531652258) (lf 7895918118056491204636) (lf 1108015258624950352) (lf 1035927981531652258)) (node (lf 127557845958852) (lf 117659958689846) (lf 127557845958852) (lf 127557845958852)) (node (lf 16175145189) (lf 138004279394384) (lf 16175145189) (lf 16175145189)) (node (lf 3162467) (lf 1153056754470141972) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 7231952421693516349462) (lf 1138821)) (node (lf 3825541129) (lf 8855211860285916020764) (lf 9003083092232709718120) (lf 3825541129)) (node (lf 130305886871749) (lf 1080976068271784012) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1130533264412213352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476787339) (lf 89620801503262) (lf 8707691955289546227748) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254295) (lf 1130534357481406472) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 6789149491433807593480) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 12215148598) (lf 1098969576328790054) (lf 99516339626117)) (node (lf 532537) (lf 12214255656) (lf 532537) (lf 532537)) (node (lf 6241820701) (lf 972862741730230294) (lf 6241820701) (lf 6241820701)) (node (lf 141304224686273) (lf 6125057700878335901710) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 86441664369572064459407374) (lf 116557896908840) (lf 1062957271447371844) (lf 86441664369572064459407374)) (node (lf 1153027620231151800) (lf 7822284274044454305838) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047258181) (lf 1130533261190987832) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 9002749779680795328532) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 86871082819614) (lf 8560181045397803286550) (lf 2483101701)) (node (lf 11068532865973856059428) (lf 7822284264148849655836) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100949364644900102929465414) (lf 14362001486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007368016167116) (lf 140754334613612) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758603397) (lf 107213926793256) (lf 8781541981979301953572) (lf 13758603397)) (node (lf 134702859493557) (lf 8265060166213724373022) (lf 134702859493557) (lf 134702859493557)) (node (lf 8191327264458147414166) (lf 891797947900542990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041811574325428) (lf 8781478916191355863048) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 100615985488019) (lf 1135019264605519939) (lf 1153052357631524902) (lf 100615985488019)) (node (lf 2056381) (lf 639016) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 891802896575283236) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1153012773601722382) (lf 3178761) (lf 3178761))) (node (node (lf 794689) (lf 12080775220) (lf 140750776565830) (lf 794689)) (node (lf 11953940565910645915652) (lf 8855446057362144362542) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547813) (lf 1130531062973005892) (lf 16443547813) (lf 16443547813)) (node (lf 3457359) (lf 1153029266679037972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 878288799225069596) (lf 9076770944255903072278) (lf 1006706695)) (node (lf 131403384971407) (lf 116558702215196) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 6124985639985762959368) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105864873598982) (lf 138551552344104) (lf 1153040262869221412) (lf 9961593105864873598982)) (node (lf 93696104730989123407855638) (lf 9298122870339612098590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 698140415546802196) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986815065) (lf 1044909887320621064) (lf 7986815065) (lf 7986815065))) (node (node (lf 5972877333) (lf 14228676692) (lf 972878680488017976) (lf 5972877333)) (node (lf 4094074925) (lf 95669054717996) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942040) (lf 140748495478820) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490077) (lf 140747018469390) (lf 3490077) (lf 3490077))) (node (node (lf 1026919682161262724) (lf 14228258900) (lf 1062968266563715152) (lf 1026919682161262724)) (node (lf 15503777927) (lf 9298167918430513791028) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 1062958374113345606) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 8781695095570539806740) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355835527) (lf 1008895937198424092) (lf 6789149506826970382372) (lf 13355835527)) (node (lf 4362444841) (lf 1080950779504033822) (lf 4362444841) (lf 4362444841)) (node (lf 119311307530437) (lf 1130494775062216712) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419363565) (lf 8707538817509052563464) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1204243) (lf 13087637548) (lf 8707691956389057855526) (lf 1204243)) (node (lf 7010591510958326464662) (lf 95662746484776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 1062934734143586324) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 9076861008551869251592) (lf 2056435) (lf 2056435))) (node (node (lf 5973155849) (lf 864776900026302492) (lf 9076843020541638803512) (lf 5973155849)) (node (lf 4228309039) (lf 1008900880974069804) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 6789077440436839301140) (lf 3178801) (lf 3178801))) (node (node (lf 2751782949) (lf 86871887822876) (lf 140753461166160) (lf 2751782949)) (node (lf 127557845958792) (lf 112163071557696) (lf 127557845958792) (lf 127557845958792)) (node (lf 7315742795) (lf 138004682096720) (lf 7315742795) (lf 7315742795)) (node (lf 3211625) (lf 7305649325995941199894) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 8560117995003019984918) (lf 1138823)) (node (lf 1400875) (lf 8855220867485170778140) (lf 1153056760107286632) (lf 1400875)) (node (lf 14832738501) (lf 116561923440716) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11611021451) (lf 954870333990141982) (lf 1153022670682914852) (lf 11611021451)) (node (lf 64324987297813) (lf 8855247890182446678046) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 1130538755527983112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852433461) (lf 8560036922513145774088) (lf 7852433461) (lf 7852433461))) (node (node (lf 954848892909928580) (lf 107215269249088) (lf 8781623047872106397734) (lf 954848892909928580)) (node (lf 105565532897460) (lf 1080969471201902632) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101305045) (lf 1130533258909286422) (lf 15101305045) (lf 15101305045)) (node (lf 141304157569216) (lf 738668409583337486) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 999903581552459926) (lf 1179688) (lf 9076770969544670511172) (lf 999903581552459926)) (node (lf 1597507) (lf 112161863598126) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1130538758749208632) (lf 7315693605) (lf 7315693605)) (node (lf 3342661) (lf 747678907372978196) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 107214061830190) (lf 1153030366324899862) (lf 4630814725)) (node (lf 12684992677) (lf 105563585773596) (lf 12684992677) (lf 12684992677)) (node (lf 62128917192783) (lf 16107044942) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 1130538762373087342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918820095555354756) (lf 107215269134376) (lf 972867685371740196) (lf 918820095555354756)) (node (lf 134702859460757) (lf 954849988058923038) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798001593970114710) (lf 1130522263255973902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 7305793433487435923464) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532423) (lf 116553870327875) (lf 7969876246530466807864) (lf 118208171532423)) (node (lf 2056383) (lf 1135023662652096552) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 90168208523300) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 8707691943194918322190) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 105562780581952) (lf 9076770970644182138950) (lf 1368227)) (node (lf 15369674949) (lf 7084369478396991160372) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 1130534361507938372) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 972858889278717972) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543626759) (lf 878296495806578716) (lf 9003056025554968707094) (lf 1543626759)) (node (lf 131404458745999) (lf 8855446047466539712540) (lf 131404458745999) (lf 131404458745999)) (node (lf 46734814781461) (lf 90170356359204) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387271) (lf 878297596391964716) (lf 9076843009546522525732) (lf 96216999387271)) (node (lf 101717107957911) (lf 9298239963929923944478) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687700) (lf 828747553519894548) (lf 123159866687700) (lf 123159866687700)) (node (lf 7852597305) (lf 1107960283043332104) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825393673) (lf 14362894422) (lf 1098979471933440056) (lf 3825393673)) (node (lf 8389107757) (lf 8855247897879028072492) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668568) (lf 1130511269750145062) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440927) (lf 9002983963562884136974) (lf 3440927) (lf 3440927))) (node (node (lf 88859811120685952419553314) (lf 16107307120) (lf 140751984590928) (lf 88859811120685952419553314)) (node (lf 13356277897) (lf 138550545711156) (lf 13356277897) (lf 13356277897)) (node (lf 16577781959) (lf 1130537660177088582) (lf 16577781959) (lf 16577781959)) (node (lf 3318163) (lf 9003074038853966594068) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 1134996726765027356) (lf 7969741127546529169444) (lf 7305658333200028598407)) (node (lf 1369129474180087848) (lf 6641602572536254922782) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 119311307415701) (lf 1130511267736879112) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507124990184) (lf 1153003977105915912) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 1008901984982138926) (lf 1153022670817132582) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1135002771930857512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 1098963531162615828) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 6051198666989325418510) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 253979) (lf 86871082598430) (lf 9076861034940148318264) (lf 253979)) (node (lf 12953575599) (lf 116559775957036) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1130538757541249062) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 8707538824106122330132) (lf 3424565) (lf 3424565))) (node (node (lf 3825541159) (lf 819740897712603164) (lf 8781695132953935151192) (lf 3825541159)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 17181925456) (lf 15906726059) (lf 15906726059)) (node (lf 3195245) (lf 8707601875600417259542) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1153022669743390742) (lf 1204363)) (node (lf 11611234443) (lf 7822230220953321111580) (lf 1153056760375722092) (lf 11611234443)) (node (lf 44535523139655) (lf 123158993305676) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823917) (lf 1071986464089030764) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13758734475) (lf 1008913529518686238) (lf 8560172045895129923620) (lf 13758734475)) (node (lf 93091568025198314593222676) (lf 819741998834958366) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 698140415144149006) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706483601589) (lf 9076545756577952743432) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 954862087519248516) (lf 12886237248) (lf 8707908129171172032550) (lf 954862087519248516)) (node (lf 499739) (lf 963882476215304232) (lf 499739) (lf 499739)) (node (lf 14832804045) (lf 1130537656955863062) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 8781388847497343172622) (lf 3187075) (lf 3187075))) (node (node (lf 4362330141) (lf 1080958478233501740) (lf 1153051260133146692) (lf 4362330141)) (node (lf 680003) (lf 1080959575597367342) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 1130512371275055172) (lf 15906709733) (lf 15906709733)) (node (lf 3260743) (lf 828743700665794580) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 13087408206) (lf 1071939182068891670) (lf 13221568645)) (node (lf 1062952877763674276) (lf 112160655638556) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396716473473078771788) (lf 9298167936022699835476) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 61030076637231) (lf 140753864188020) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 918828892453732484) (lf 13086867496) (lf 1098968476817162276) (lf 918828892453732484)) (node (lf 9002857885867424759956) (lf 1134993975838097438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 1130533258372415502) (lf 5973401685) (lf 5973401685)) (node (lf 135805928259766) (lf 9076680864566774104072) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 963857191810515078) (lf 131954482479182) (lf 891813886658396216) (lf 963857191810515078)) (node (lf 1400987) (lf 14362001448) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 1130531060825522212) (lf 14967038111) (lf 14967038111)) (node (lf 3244303) (lf 1153029266276384782) (lf 3244303) (lf 3244303))) (node (node (lf 29140078338053) (lf 12886081600) (lf 1153049061244076102) (lf 29140078338053)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1130538759554515012) (lf 7449927751) (lf 7449927751)) (node (lf 3424597) (lf 1098959680724140052) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4764917767) (lf 878301993364799516) (lf 9003074039953478221846) (lf 4764917767)) (node (lf 1071961176664260750) (lf 138548935098396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 698136016694919176) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856913489) (lf 9076464691784659927048) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6420178585566483398790) (lf 107213927071788) (lf 9076870031144286797860) (lf 6420178585566483398790)) (node (lf 135802505339063) (lf 864785690750451752) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007699) (lf 891797948303196180) (lf 1007699) (lf 1007699)) (node (lf 1693418338862694456) (lf 8781623031379431981064) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 466965) (lf 15033983072) (lf 8707836081472738623544) (lf 466965)) (node (lf 12953559197) (lf 7527136367765052981292) (lf 12953559197) (lf 12953559197)) (node (lf 827459) (lf 137999850012710) (lf 827459) (lf 827459)) (node (lf 3309861) (lf 9003056021156922195982) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360903) (lf 6715326497336932417564) (lf 1108013059601662032) (lf 100617059360903)) (node (lf 15638143173) (lf 112162400469046) (lf 15638143173) (lf 15638143173)) (node (lf 1908841) (lf 118753162035227) (lf 1908841) (lf 1908841)) (node (lf 3473761) (lf 9076870022348193775636) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9731907719) (lf 13087506460) (lf 9002758795676143108132) (lf 9731907719)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 137997836746760) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 738665111048454152) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 954862087988478004) (lf 891803991053746214) (lf 1220629)) (node (lf 3825655861) (lf 954862082686615592) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 738675561106538518) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224719085) (lf 6124994650483552600078) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1269907) (lf 86871082909726) (lf 9076897063737167347768) (lf 1269907)) (node (lf 12819226783) (lf 9298167914032467279916) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 891813891691561016) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 1153003977911222292) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999399) (lf 1008892084880736284) (lf 9003074076237361938520) (lf 57728185999399)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1130533263338471512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3285391) (lf 1153011674626949142) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p39939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c1e482c709121b0a9d1c1591fe14e863d0939103b14e7e02092b0a73b0e6c2e1848b07914e6e24486c0a73311dc08b5397a4ca1e6a9cac78b0f454e4e23c82b502354e463eb8768a71f13bc20e538d8366076c9b281d9058e4304120938b8ba2491c9c4c57b0c994e1e01883aca70b174436393838af6195224ec49d093213fa003d2c50fd90016038907500e642a42e3806b1e2e000c0008005000e090c06381d903161dac3c587a307921224245814105ca43029c0c03126ff426c1ef937d82d642da9bdc24503b14de631893778af61a9a9bac3990b3211641d7537187be4dc29b9c70506894dc673f84b582de42da259c4b309da12d29b7c6830b5a161a9b6c45b075d4d961669364a6d71b6c36a9089056a42fa9b4c5c309260f2217bc7d70e690bd617a833105ed4d9e01c80eb26554ad60d892b4a6cb06cc16240c78366090c0ec80c726c71d9c39fc8050e7d4d86008800d02794d7e006813e858b16f402e81da85830b1419482c0a6bb145c3e1c53b0aa1051603a87c28283051400c8140a6b706d402181c8a6b303c408a46af8a2e1aae26a85508c731abc2b686aa8c6b18e42b58634a6af146c38685548edb200c3b64bfb8d2a1a5c5fd53558e2e155a9a9c5b103a14d462f9864ca69f022405a534d8d061aa29a5c6830b5a1aa29a4c6550ced4d1e19683270a7a06629a2c51b0e2d4d0e1bd82eea683160c014533f81e204fa99ec5690ad6193299dc5a9083218e299cd1d1239a19648e7533782da05847cf53358f161fd2999c5a924ad4cc62dd85bd21fd4cbe078811aa65b0224071532b811202e2994c6ed0e311b1634186ac8d831b042ba86c4a47305f491c84fea63b042c98e5327836e4c962ec81eca6470ddc93c5321866608fa2acc3a10a2e14641de45578ab2138c2ab477f901a1dfa98fc3a10b5a0ef4291847b03114c762918188a6370b9425753198a7a154298bc18102f602da98ac4490d194c4e04480e0a6230a8c08a530f8372087c01452df80aa4b7a986c5c90c954c2e16581daa6130ddc1c553078036161a982c5c726070e6c1e35205a40a1b5c36a9164a40b45fc36d9204a603174c32552ff873601841e452fd85060d1297dc6cd0d96457297cc049022d4bde0db85d50b0d4bd6328872ea5e703e424c8452a5e31cbc03e52ef8baa019c0f452ed8486269a4d6d2ed135a1a4c4d552ed8d2a1a5c4e652eb80fa1d763ae92e9902a1cc23b8c8050ee14b9e2f181d925cb19443f652e390261dba96dd2cd25b601f2970d2c50f654b7e1cd83c725bb01f43cc92db90261cba96cc019003e038296bcdf125ab1b246fa52d3843a0962968c463259f20743dfc80d0f7d1a262c386ef0d1213fa966c39b03661d8c3cc81db0d6a0f22965c5c90bd11c7626a871c9017207436f87278e4e202a964c39907590f0e1cd83c2a58f1d6c962c8130f3107060d881c08def1b9c37b52c382ba05440b48f6ea58306344bb52bf84b2193a37ac6e70de94af695e8c650292318a95ec15d02a2333a95dc6e706a61bda95cd2b90cde169c37f8715249a4aea342c6ef0d094aee26a86a6a57319bc2d386ff0c6218bc38b871506ba14642a8823509e213cc073924d245e491435482a506894ade1cc858f07591a1634284fea56b0a4c2c8803303854ace3528706a56303c408b40bf832e0dfc07340bb8176003c05f475786ae182c37d419782fa065a384d2610ead047e292870882330464008811e872b06d401e85af0566073a1c9c395064e0e4a391c00b0e461c821e8c07307a11d2e406874a87a30e8c25585d707a14abe0db82e103d54ab62c881c0a55711e426b52a98b9e07aa953c5a10bd14a962eb868305ca1b0a951c28b06894a8614182f0a53f012408d529da53a453c8a886cf22b14a7694e91cd0da6477a94ec6db0da2475294dc01f027d4a660788142a52f0e840da804b00514a562d4841507791fee40987faa527330c66084fe8f2b1f5c3ca5291902a1d72947c6830d85498e14883168ec303cc1a247258e4a1d823a9d2630ea54a362e985db04b54a2e12583448eb31ca43ac5289803e04f2943c5f30c954a162ec81eaa50706dc0f6528181ee04f293fc0f1027949f6088810b005149ee2bd86a8a4f3087412f52778a3e11fa93ac5d724e70e8c1e852718746176c1e8526f836e176c0f6526d86be0e42935c36107211eae41287aa8ff320143fc47798d061a9a396c72d0ef149a628d836724cf1bb43845265902a1e423e1c5db03d51ebe41287c28e531ca43d75263904a205a3e4c7e30f91498639387c68f031f243f18780a4bf1e543eb875ea4bb1e4440a87eea4b705f40c080e0a4b31a541a986f8a4af17cc31852558eee203440e52538ba2192a928c21d04b5493e2b486bea49b15d42bd864aa49715a42b5864aa4931cac41052478ba21afa922c35d071548f61a8923ca48706e40dd8344a4830fe427f523f8dda0dac316870a8fcf1b9c3f3523d8dce145434a86f8a47703740cc523981f2065a3bac81b0ee948de1d283a709fd48d625e844508cd48ce1419231843a0d8c1a247e78a2a1be2329c75b0ca3204c3b140e78ca215cc32940e581ca005c073471f8e3e1f9c2b3522f86ee1c5a916c0f1005148ae0be81989033206c40c5229904a1d4a913c35b07151d3e1b1823e8e571cac3a7418982f60622912c3f70839) (ReplayFast.packedGroup 6 0x42ea9c3d0b727f242249f78e7f000a084c0a88ff100e603c40a182c705c20b9483a90c1036616f402981db0eca1dac40a878b0f221fd4002821307a64fac84d83ff0732163c9c3414585c20512a00c5bd27514ffe0379272a7fb163c2db93fb8cc2178a9f7d0b71cfe4f0c9f78ff127f2422400285df01e20fac23b804902360ad485f93b10d9243029d8c2e527614f1e34185ad278d4ede2ec93b6a7f305a473f53f7800a16ec1cd83c909124fda9c0c0050cae199c330938121754fde00286d70da242fc86093f58d064fce2ec86bca7e30ec426b53ef82a239fa9f6c031000a084c3f987358fae1cd403e53eb800a0f4c84d858f0b72178c36486570cce198486190bf217642f49f2c5a70be61bfc31753358e6e4cd42f153d3a66a1cda9dfc6670bc511c623884fea77b147c24047f7902a1fda39ec8130e791ff640287fca5c74b8c13c50b9848209e239cc01f01d1002e0d993d2800b42e4005800500d239fc0398ff107b24ef2002c00b2172001403293e51fe10b261f0909a800b42e400582c91cfe1ce483a90a90b8e00149df53af86c60b0a002c06b1e2e01340fc93a90ec6204c397807d275e001485b53a9836607e49d453bfa77e39fa39cce7f00e24efa164d0a90e72019c83a85c7211201947f8839b009a0b2239cc7391cfd4fa62cf85f30cda18ca9f3c5bf085a4c0a9efc6830d7d066640086448017002c73f90b907ba0662954c1b70289121e0db92a88907120c2728486a72b063478b4199a152002c73f90b927be4f947f885ef20ea0f9485b8199010600ec0b08f86833305847c380f100c234d40758f1704864e5418d819902794f961f28155216d4f8e0a48f86a7c3168433892ca8333050c29f837903314e562e381b3058e0b940ee90c10ed64e549ce53dfa1120f940b690b6a7bb4c0c9edc0cb0e7e1e729ecc5a127af172c2f442c985920f9485b848d07921e843eb876903ee07b29eac33904b14f4e0ec827b25c74b8c3b153d1865609629e7c37505de0ca41c5474590261d129e4c2c903b54f0625182e502814ee615a84790d594eae15a831c855b0ab41518344a74b17b430653918b460fa29bfc5770af200a29bec2d706894dd612080e28acb0e6c166936903da12d69c887a0882f105c20884fe801742e400584b5279212d42c485cf0bd2083c84492af1fe24dd484d85950aca42ea9bac3df27794b6e02a939c896b4dfc9ba84b48ac31a1c1a2455f8dfe1c5a25ac55b2152015496d90a9096a4df402a937f275e01f42af856120e94e0694390bc8abf430402a855f275e01f439b878b0f464da47f892af0e7305a484444b5a1524dfc39c84b520ea01542b0938100f915862b0855b0e6a1f5c3b481d90482091485e93518cda4d4225ac1b7096a4ee239cc0550abe156c9d7807d0e6e1cd43c587d70f461da41e484890e7241d49d2868327551ce60db93b90e724eae85f859927551ce634187390d854b6e2e785cb20ea43049be93af25b54dfe85d859526fd002e85c93c100151fa640a87e90acd1c7637f871d0d4d4f360db81eaa7971e8432087d710014f06107908927824f260fc9074a78f11ec15a86aca78b022c01453c382ba3e1a9e0c5cf255e4efe0a88ff0a77b056485b467f803e02f2005d0b9001619fc9bac5cd0b3e4dd2985c1b300a6171498553bb848a19029dcd089276f0b8c0f553b5873200c41d753ad8cda172432753a38cda4a1a33fd0b9001642a49d190752702171c0d98055275a0764120839b00fa4b7c39887370e5e20543c588130fd21e8c96690c10b964e942bd867f0ace18fc85e93b38cda193a9d6c05507361dac3b1878b10261e8c39783c900fa13149d790b6a747167c2e793758aca17a29b8d3770c5d1eb625192988e730bb439c46c58d061bfc35345658ce6430a005d0b900160f6485b93a320ea014c9b890890f5a1cc440a87910aca0f5484d839900620ebc9ba845b0d8a115485f8f8721820ad41668041265e3fc2362c3990d891eb63d6807c8acb014c0d987310e6a20543eb87910ed2076c2b285c521820f5484d86c580620ebc9ba845b0d8a42fc15a8f86a7470f6485b85cd26e24e8c84453a7844a0d12974d2e90f2104760c3811c8d8b00c41d7937508aa42fc2d086c4a6e30f6425a47ad80620f5484d47738366171416681da801742ec85c90a9073601549be93af00fa1cdc39a878b0fae1e8c3b4800b058e07b483a816921120b8c17090c126d23fc239cc1571fe11c8634186bc8be3195c2f441ed8366171c0ed400b80aa4ebc03e87370f161e8c1cd807900163fc49b490c1274e41d42e3939a80171cd43eb87730e6220543c8872f102607b4844800b275a41d42f7c5cf255d002e39a87d70ed21cdc3c587a30e62205439087e9073634cc2e593b3094641d436181430366171c982867f01de159c1e481d9001617b42f785f10a6a090c21887ad10361ce404341ed87364ec486085c3259a41d41c285cf036e07b4120827b04ee18249b883ad21354e9e2e790c3274e4ed42df90bd0ce249329dac39b27374e6c1e453b385da4ec625186c0a75f00c49d553ada182171c0d9839b0e621cdc39a88150f161f5c3f487a30ed20f240ed81d90d6e09042b385eb0bda42f42e48654a7570f7c84d53a3a55e4e8a9d4c24303b14e9e1cd86c3248e122485e85bf07914e961cd81b30b8e)) (q (ReplayFast.packedGroup 6 0x1ea23a1c78b0e851cde3c587368f431f5c3d047418fae1d023d3c8030f4d1dde40687768f0f206c3c3473b90361cea3d2c81b0f491f3641287cc8ef720943bd47b7900a1eda2b3c7eb0acd13863e884e08f9f1f4c27047cd8f9a13823c4c7d509c11e1e3e784e0864b1e2419247858f0e0c9239dc7850649021e39d8086a1531bfc2d39378a13715ec31850898b8e01842129302a0eb016c9f34ff18a3a4c627c3c4cf26b907b603081ec9e2f06d49a94d39836e4bba69bc6ef262934d61d392f29a670184982411f8dda047a40ac20b2569204e1bb92448fff0e8494a40fd82fe03f2346c6ef0d1908a60dc822883d306dc0f441e7836e079a1fec3a507f907460da81d0839f06d40e741cb836a072a0e6c1b5039907960db81e4877b0e841de45ff8de217fa383c6ed0e0d0a3e0dd828e88a70e9c22941c9836a07220cac17d0329066e0be819a832705f40c9470b8dda1c2a3f3c3590fcd1eb603892848bdf01c42f746c580ea49ba164c525247d07ae02d80611e1d001e19c833305e1001669c80051cfe34d40f58065059242a4003805b00c23c5c83a81b70d8a1ffc10887ac8fff39fc0f587f580ca1f1e01c80828d8b0b24854800700c241d40db805b1e2e39fc0f580651a6a34e44cb86c50f5b422417081e501b209441259281068a1e7e18c835b06351b160f582c92152001c03086c520e91e46014857703d11dae0db814101b207923a3c44709590b2673f82c907b642da22fc0d100510b360c580ce859307ac00286db0d9e1b5484490c1217e12ac95242c585520d120f5c00503d6422473f8ff1058a017c85483db08bd0b163a381eb83d639fc16290b71fe2017c1ed90a883d739fc16281eb216d0b1673f82c5277e4fe2162cff120ea017400380050b7a06cc73f83d72136163c16481fb03b60b1485e876b0ba61e2c9c042c99fe241d402e8007059242dc16382cd2182175c9ef476380d249ca164c05d05911d1e16493c2878f08f41a243ad806a4db2164ce7f03d70f6c00341db83f64b9a003c007215239fc00281db211207ac85b86cf0daa430485f93bf05ca1a0c9cd907483d7001c0ed90890f5a3e1c1648005215216ec1cd8e7f078e430436490c3217e0f8484d803503d641d40fd92e7259a42f4409878f0fda0eb43fa85e307fe42ec32b93e4875f17cc31741eb800e076c84487ad1f0e39fc00286c9217e0f8484d803521860b2403290a9073634e469a81b727920b843cd831b063207940f58815070e0e2415285750aee15a42b985d50f220d1485e83af075a088c3e3845507fe1a9c1fe870109390f1e0ed90892762001a0edc0070242001485485bb1cfe34dc69986db0da20c4418290b705920f8484d86c520ea076c0f683c71f0d1b1600286db0ec642da003cff127c63fc48548005000e41d40fd856521821b142c4858d0b1e0b2485f909b216e11ec341936b0d591b16854800503f6159486085bb07364b9c85e85d1283e1e2c3b581ed02520f243d087d70fe64e32003ce7f00763fc4854800500ce001c84493bf2792020c860879f0d921b3c24987ff217e42dc3a39393056a03bc18c82c7025a03ac9ca4007800a42a42dd86db216e4fdc00382c9000a1b5c3688799217e430486190bb08f21b129fbd0a927ee4f24844523386f648caa15c77104f5509e03381b725de17541268253284d5046148811aa79339fc9df90c100ce06dc00290a90b760e6c1e4936909123fc417081eb03ca17543e390bca77f019c9db538d800a16ec0fd92e70bc642f432b85d1271a507c9c3c78b0ed51fd60fd93be8f5b39fc01d800500ca03c49c990bf0d92430417287ac83b70b2400285bb07361b5c36881ff217e430486184790d061b1485d81db1fe24f243b5878b0f461fd41e485e309121964a1090bc83b70b2473f80050b76019407884a303b6508440990bd0fda50423ccc211277d1d8e36890c10bb2128c9c341db83660e6c3b1879903b60f241638489028550a605492b0a84f07aca12c2d506890b2673f80050b1e0b229cdc005248e42f40d985bb073607ec12281d90ed61e2c3d1939aa84717449c19246a843174435e541f800a16ec9c0c7f527014b9e0d982450cc24b9aa0ed2e50bc51f1e1208e7f0282050c0c580110106036478b93e7085a1e7439f80ce88bf1b6c85b43c7806a0e6c3b2876b102a1e2c3c887a3078d115e01a839b0fde1fb440a88130f221e641e3c3ad075e0f241e3845f08ae14d41f984e10f8e125aa0dc083001e038a942c1b705da4a12a0cc0070bc54e069c085e2a82f0b8c18d5415836e0b8c2ec81e6a76f06dc9db54138fb61ef640d87bca82319642f1536d8732163c9b653ef87364fba947c5d905c64a3a9e1d3c3216d503e0399270a81b1a1427f80f908a5502e03a9270a81303d427f540787320ebaa02c1b303b54f260d985bd2791500e17286c0a74306cc9f3824927414e1e1769386a64b01c40db82ed26494e1e00286d70d861a0c85f46c58b4e1b1273fce7f02d64e1a9fcd3f900094f7e00286d527be42fa9e1d3c3000905160db8144a7f31b3c86053ef891a0f229e1c6db21114dee0d9937aa70f39fc9c393c2a7db176c9ff53eb89c21f1e3e3880d0fa14e1e9f790b71cfe4fe4844938709423fc40288005093e43042dc82130d920f4c26890bf2186426c15a858f27da18e42f186ff0cce) (q (ReplayFast.packedGroup 6 0x42aa2e2c3db07ba43120f5c1d700ce49c20ebc5c51e1e00140eb8f1503d6254478c81d71e2a0f9478d866b07c23c4c2e381fb26d21fb4962865103b20904a0282c70792163c0ed8f1f0d6a4e14791495386f20e424a8c0050b8a3c3c0eb8f1512a2171c0f5854726de48ec4a98f1b07c63c4ca428f1d080e165422187b50f66499496283ab097a0f224a9c6cf0daa51424a8c66b0cd2198c78d8f1d290a3c7a0ebc3db07ba01a41eb8f191e363c4c2de81fb0cd64da43f787ed24ca19441d68ef724e6175c2e98f231e3e4d941228efd26f2075a2e2c5c500b60014212895112a641e41f283e320ee41c42a38c2b08821ed43d99265258a4c0c83a83c50ab641f425e94850756101c83d4c2b800a19a4331907b290a41f24a9c05b084a16ec33593030f361e74932873f0f6e11042a1854720ee0f84838858f09ae1154a038003006a03247c0818b28d64e6a4a8c0050b8a016c21285c721121e743d1873f270e254c1f28243019e2544615818d1fe530ae02d90890f464e1c2e38243084a1e7439f8951019e1edc5d3cba70a8e11025d3c6690cc62e9c0c694851fed2e9e0c68ff892a7171400290890f464e1c3ce873f0b8e016c2128243256a033c4a881fb2741254685b80ce8b8b00142e2907328f6151c1ed83dd00d2512c83c866b08821ecc39e94790d9e1b54952908120fe015c0c6943f019e091c83e45c58b8a0f941ee90ab28de17141f283dd048642ac00293c900ca13140b08f8500764a1499f80f112a2254c5d3837f278a09623a1d24b2595171600285c521320ea461590bb215a4e3485e874328aa4da285dc3db00d2519c86285bd03f64c54a2c4c2b80b2430461583db210e42f43a18385255930ae02c90c52116090c33585bd070a002a2e2c0050972513c2e2943707ce511c61581fb28c530aea3185bd262a514a2e2d44f000a1714856938d21761b3c36a93c32882516a2e2c06500b200141eb944728be151c0fd82430b8a050418d8379245614f42628c2a8b8b001416382e521ae171436581dd21aa43643b387b708824bcc4069310a8bf048425c800528b2517a85bc18b216e0772a2fd45f02c23e2aa27d3df289e5226a4481551fd5522636d948782a63fd2a42c5c927454c560c69314a90706340675451a8a23c8aa40c4550a86135aa23c069288d51e683c947920ed4f7e9ef90aca8ff101c95b547da7ca10f2a3dd07307b641da84cd47b07b64262a3dd0ab07ae4272a23c427288e49cc36785d70ba6437aa3cc6db20dd50de25c83d7286d51de69992e1087551d62cf85e897c32ae40918be0a8e7493436354718f6e110aa37c4b9286f50dc7f7546d8b520ef2a35c065267d51a616b8142a8cf109c93985d32191519615a847ca8c705547fa54618ba649caa2fd2851656130c594545d8a2e11fa95ac059256942661f09098a8b7016495a90b2a54b3fa483b86cf0daa4204952907ea8b316f4a2994572139514e2de86cf0daa514ca2bc58f0cd6178ca2ac7ed0ca24c12a29cfed214a4a948515451a87e3c82a27c3d12599513628c841ca897109c93985d320f951262f987eaa88f109c93985d321a55116970843ca887043407e5441a16250fe3419420a87b1664a0344b5a80a12d41e4543b84860762a1cc32705f110fe334843e8f7313bc2aa47438b7a171c856443f819e10fc3a187b8a86f0554855543583260df41bf81e4a8670d7c0c4543186f2064aa17c493219950b67f9848b1ff9507e14280fc97132e6c0958b88a81b172c3905401851203f2860d0c1211a07ec83753f98ab64b229fbc4ef0aa14f9e246848f21654f963db8792a5df4bbc84553e38a7a06529efc6db210d4f262a390aaa787109c21290aea59b4b3484a86cf21194ea66978d3109fd4e860c68ff4a73706347f45395831a3faa9c9d2c90ab64c0a9c6d0ad03f641ca9b5c65726d54e069b4858f006a1fbc9329406a17742b478a9073217a16f402c824321764c540d3800aa6f30b1c94c50bba1763c6c78a8f0f0cd64dbe9a98d32a17742ec22087b30ca24b149b790ad1a6641e29b7d30520e607ac9b6c5bb26054c1602c82430b7a076285dd0bd0cd641e42e3931521764c129b5c7b708814da62c785e2a6c7062405e535d8b7619ac9819353a5c2110298ac059048607649b180cea62319ac33190d2a60b34cc97dc4b503d9430e8618d32a59b1b4c96652f38cd619a486852ef84224312973d23b1e2a109c85752cd8db6435a95cc09500514ad684485c70486430a959d24d28414ab6121800aa52b1c4c1c9528581e24cfc0a1926f86fa496629e922aa47f1724943523b884a108c78f50c38f464e1c0ec50c1842207dc83c50bf8baa07a285ec66b215942ee0c590b7858e0502412d23728191c762d3871c8ed701c43b540c780b2031a0edc5bd03b51e662c58798903716fc9d0480d8be64ae2402c04f2801200e02993a88fd70e849b7456580c215923f1c39b26d11f8607993108faf1b2497d47d583624ab23abc6e70ead1f4e37692b28dfb1b9c37e41c5836207120e1c1b1038506160ba818487570e641d5418f82ee063a0eec1b303b90f261cd83c883b306cc0ec41d78366075a3e8c37f24751e3637392588df31b9c37c43c587360f1237dc6e70df5021e3c680868f071e343c147518f1a1d423a6c78d0e991e263f187888f531f8c3f0478b8fc6) (ReplayFast.packedGroup 6 0x16bc77e50bda17a428486d803d24020f9c2d281cf21c2428486d92010562432285ec3e32416428486d92010daa487436d839522ed428685e80eb2141439694887ef0bc542868f38f65214248042a390e500b60f5c8e150e587ae0f8c8e1920b215f10949ae50a1a15e4282861c4ed0aa142be85e9201218603ac7b290af21c305b48bb4293806e1674863829321af1e5c39281c2a15f46748f390af225243360a285ef07cd42be78992b5215d43260b08fd8a17b00e485e50c788b6501a861c20703de080c90591290bde45da85ecfed214108de11b81c8a177018c78d50b78b3a070485ad25f280d42ce2f1866b23cd42be8e183dd241542962e785a521474f340f481cf24660732850d06102aa480284ec5b1039d425e2d881cc9fdb01940414f25807a0722791d29103853c7e23c811a9e3700e478cc0eb01053c3e8f3919d24023c3c7898f649e2b00dca0381c308aa5042789c5bd28ad3c3e0fa81ff21b645dc1ca8efd8daa487277bc5bd040207623bec77d059d34c62e38061048a108c8614ca38b8e0184328937503b12e9e31286768f3f09542ea928288bf03c422f933e88e7095485f4471a85a1234a1741eb88e611c20ebc05f27dd06660cc879f1dfa075c0aa8f1883af00140eb819903d63c543cf8efd1946328403383e51e3616ec6988f11277e3c8c24994350d923c847928741284e48ec5d381a5157134c60cc879f02a63bf23cfc19903d63c540eb8067000a1eb47918d311e320f9478d879f0baa4f3417086d11e211e7e0cc800503ae07ac78a8d311e320f9478d83e11e26163c3d68f2300ce3c7c91d865f0da23c4417092991dee00d43cf4d318f5a3c8c6988f1b0bde1b4c7884d318f5a3c8c24585470b86019c5d385d5279a0b840b68f10974f3c7c91d865f26a60f0a3f5c2350bee3c721c6c37507191ace21e87b50f6649949629392887f016c83a824727b50b3614182ba819f17640f440cd844a161a004c0cf001203320ccc1d7087e4efc0cc805b000a109416683e50bde1fac3ce9303078a1acca16848d21991fae03385cf03d209042f7873f0f6e34c45d380ce859b00140eb843f277e066402d842500ce1fac1f082cd0baa34e49e6824105c23c3c98183c50b761acc86b4f0f80b610943cd879d24ca1cfc02b80cb1fea3fb4001935d0b1e5204a0342cd800a016c2128f0f21be41d4123879d0e7e0b3402b8ffc9e1f016c21285c326061e7439f82cd286a17ac7fc82471fea170c981879d0ffa19ac32242cd85c207940a0824105991fae002843f0332016c21281d70fd643142dd93030f3a1cfc6988241048e34e48644d3180ae033c7f9818b05c205023f5c00503ae10fc9df819900b610942a3935d1a7e34f486b8d310d96509c86a874121b117ae0c68493157110fe0028199084a075c03385eb07ca173c1f181e9279a09041bd90970f5a50d43f59485087e42747f990c700ae101c334873d0f6610f221fc05b084a151c0b69085211e4e54203843e8fd70904002842504be0cac1c587eb21163fcc1c2818d154d1fae21285471e1e1fac2cf879d26d617a284bc1d7033217ac1f283e30b9e001402d8425212e5214850909d219a431c2e184070cd2511498150a1a90a151c8509095210a423c9ce84070cd251c43ce50a18db21b4c87090e50b4219c42f4509783ae06642f583e500ce173c0f48241000a016c2129097219216fc33190750f3a1ff432250978a8e05b484a9091273a198c9a94f0f884a151c3f5879d0e7e1edc02b84411ff2196c7fb47eb80b641d41e2848d1ff117ae0cc81d70bd61fac8468f0f21ae1eb4a434f0f87c2427c002819900b610942e186cd2606435486c879d0f6e3c3c40692f321a2101c21e4f0f800a0664212805b0b864c0c3ce87fd21a64c4478747eb83ae019c0cc85eb07c2001402d84250b764c0c3ce87b721461fac3358211087a42548429097080e1b248479093101a4282851c42500b616ec981879d0e7e17643d681e90482033c9ca82110fd54286212805b0b764c0c3ce87fd0fd619ac10890911e1f091c32245eb8bd64b343d694888fd7016c21285bb0cd64c0c3ce92c50ffa1fb49b485e3210a15742c686d11e1e428c852943f214117ae02d8005084a0efc0db83e72116431436886d70b7619ac86690cb260617643f5943f0f3a17ac86487fd1e1d426697093029e1f091c3204d31884a434c988935320e930ae23d83bc8b8b15cc317419983ae019c0028c2b213217143358f0f1a5e34c485b93bf21661b242dc90b1216a42ec0f493cd04820b847f78199284e1d0615783890639066600293c3215e015c3a08198a17730ac84c85c51e1e075c002858f216e4efc85986c921620ea42ef83e70cd615d42b485d527724f0c7c280350f3e05247f7479f80ce0b840f2814302820c6c3cf8377003e0044915932309c614f40c484d7017a11541ff947d280d42de84386d10dae42cc9fa90b0a0e317ec78ec08b04513c3e002866b03ae019c1ed85db28ce3c3c8458145277e3fcc95481e9219a0b6c12086c900ae432c867873d0f6610f41ff8407218e20342d386ff04be089410e86369e1f1b4436b90cd0e42432a615c1d7185607ac8568f1d1e1e421a78ec5ef28dd3c3e36c86d3216250348594c2b83ae177c0f593df0d9e4efc8594951a7ce3fba02bc057290517162e290ad07ca)))) (q (q (ReplayFast.packedGroup 6 0x16c402583bc84a73d9402b82532416487e338921e84a7094c716c00902d23bba129c0091dde084c32b80570baa013c7168e2922ee4dbc0f392a9279a094c12691c3003200349bd90db270a0d14150828f0ada073a9b7d17700123bbc109865700ae013c7168e2905b60b549b78241049a0d149d0939b0086436a9cdc02b00123bbc109939aa74345dc0048eef0426013c11b90db005e4e6e2c8807d0e621ccc9488771038609ec148838306394e563b88278a70b0024777804f26f608dc86d537b8b764dea9b7c2d505b6015c2ea80091dde013c0f48017001a01d48e185bb26de436c9bdc02f08af164422b536f9c5a38a49b7823727094dbe0e481cd055615ac9b5c22906894cd62fd8228a5e715ec2b586aca50b013c03e521b81e20ac408d4457a66a01f2096c3ff2591015e02b920b025a436c2c8921b0b6e3bf422b928505ee1fcc9fd445788ae470c0048eef00a2014c830912902d64804250940ea50b4a1477e9394825b04b43a2cfd900120574777412d808606d4942845723860e8c90d8057241616dc77e80091dde4dac7b2808900de00a4078906100a201f417b87f3025a479c32f93690bc646742c692f3243904b60048eef0086115c8e183a3036a4dac7b2806f011200a4078906100a24a1477e807d0e5e1d1432880ef00ae482c98980e326de062c12084891dee04b489482c725514dbe03780091dde038c93982410bb64dba9b5c043250a0024777804f2436015c90585b71dfa1984123807d0e660bdc3b887f304f24da42f1822b233a163478b82b924394a1602b920b2436479c32f928526d6115c8e180091dde00c48ce802f21b6479c0168fd92436109c7b2808900de4a5c078937b20c14e161188344a6f700247778031233a05641e99200a50b486c22b91c300123bbc018919d005e436c8f3802d1fb24dec2138f65011201bc94b815125094dee02b920b00560024777802f21b600c48ce802d1fb24bcc90e858d08ae470c90d85b71dfa197c2f187f10f6e11041e9854724014bce2d8847b05720ef405581d088af002477780552436015c90585b71dfa389c71592f3008a01048ce8fd90b1e4dec2f1938108b6052c22b537b80ae482c330921aa6df3bdc894536b8cee2722979d1e700123bbc02a921b00ae482c2db8efd0cbe108c32192f3260616242c7858d005a1e748ce921d1fb21edc23d843d07fe0ef2979c0091dde486c02b920b0b6e3bf49c246438b6e197c21192f280af486c32191c31dfa015c8948d3123cd015e9b7919d2436190c8e185bf00123bbc02b8efd1c5a38a4036937b21b600bc9b5537b809642929b7d21b0c86470c2df80091dde3bf4018936ba5be108c8f352f1a80e4b2428584450f9f102c3d387ce8c870024777864300a2014c830936b2251190e32193751fb1190e0048eef0c8600c41ea919c8c87486c02b806f07463bf40048eef00fa1cbc39986510ee21edc3229129036e0224020864300524a1607890608c87048490d8efd0c8a44a402b806f0b9a190c0f446458b824dea321c0412436015c8f386631dfa38b4714824104f209ec11583830c860e148bb864504a24a12322c1870082022403783a3248600a40798109068a092c17c83168c8702248f380bd07fe110c2a3936e80af486c0048eef1eca091c321917725e2194439e8645225217bc830939b00ad4bc6321917727420024777804f1dfa4bc29d0c0091dde00ac017802d21b63f649b2c5a50ff70ac40e7464380123bbc3218031233a0f7c9b246458b82200a321cefd00123bbc02793950e5e486c12393a10ff6479c33186430ac619129d0d21b2737109c8f35395801201f4777539387fe4e362ce92c8a70b108c96f537987ee17fa97ac28305e54a1689485c103b142ce03e92f503b13bf685992852416002477781f9041e0814894917721b617bc0238efd20c14dd60048eef02ca4dbe1ec9200a6d7002477785ef07b245dc9b2c16f24014d7603890a4a55b0b7418d52858012084c77750c98bb607a2859c0091dde42cc10290daa17b00240a88eeea167002477790bd22ee42cc0fc9128a17b00241078eeea16700247778213241616942f781cf20c20ac477ec14b1fb100267168e291dfa4a148bb803921660f94905820703f6436c8948237284e002211bc2ab046d002677e83db238600e485983e5241607ec8948067010603ac7b2805b0b76479c21293030f3a1cfc857921b048e069400450b39dfa4ab477e90b30b7642f2859cefd216642f61f2920aa167432485e806700c644a47b293050ca21fb485950bda1923bf41f091e7233a4c5485e87ed2252194403092b503b23d9412080eb26594c5633585e2a50b3bf41f29284a5e7506498152cda59249742f15285a416479c77e83e1233a0844942866b26d21fb41ed91c3217a44a47898f651947018c0758089194542f6335803926d21fb49628067217a4c0c02d8f191ec94a1677e9285241616ec956c3db23854a161f28efca1933bf42c783e1233942f60338423084a486c2398f6489c31efc27050a18b5e073a787c28306f60bca77ece2d1c52480485090db007a42f4034928524163c3c89492a91dfa176c0f4923321913bf6942920b2142436c01e92011dfa073a787d0bd07ae4a1490590bb1e1d4a9627184b0a50b0f7485e523b807a019c85250e18b4a0732864c1cd1dfb) (q (ReplayFast.packedGroup 6 0x3a2a83c17f0302541aa85c1ef000954260c0817d01d209048595507839a06d42b78028aa0b54041f19503aa0607bc1028c6caa07349c0fc8c68aa03540410381fb1a4d540669e81ef1ac953fe0f788ac91af01840ed48d582fe060446b88d500511f4e29083670fa553f62ed8075278553ee308861d0b0d53e62d485a708f953de37885f909fd53d60209446a9e704c409b8028a9e3111c268847e84c30ae413054ef8446097aa76c3a1074a1072a75c5052931186e30d860f0b0d1a8e34e86a30b0d04e61be853f0272065aa74c52f1805539e2ba85690d5953961f883e90b9a49caa71c37d026a064a4bec4f509de12c24b7c96f034225f2a70c5750aee15e4356931d0051537e2b485730c6e19daa6ec50d0d321bf49679234a9b70c7417954d986da1c1aa69c5111dde5282a4fc529293d511e29494d2a1a33a14868820120f5495692a829e84c316bc0e8425d84c20ccc12e47578a0a511c3ab54d78c421072a6ac4450f991e263c48756800f001c12d54d386da0622a5bc51b296d53461bb825aa99f16bc0e654cd8bb2079aa65c5070f19532622780fca98f1a5ca5d54c586c2499aa61c06d03c95306829818d1eb5524ea49881ca97f178437154bd8cae1c52a5dc34f037a0c2414f54b98b5607323acc3730c7a14e41f980c50eb152de3889266a96b144437d54b383be0c62a58c2e100e249faa57c80b0fcd52b603881e48537495414d54aba94249269248184a253145c89454a98ba21932a53c503098e15220e5c1cb0b5e16ac38554a5898e119aa51c1bd0535528630585110df9527e1b69266a93b14443ab549b86420a6aa4cc3f30815525e22284bd092d525629d8554a9271efc23354918c3e184c2c3548f8b4e18baa46c8070dc1520634a9480a8970daca25548b8a321542a44c0a3012e00a2a43d229031d1e263c48820a0c3143436f90610df1520e2f086e0a9030a04a2cc35328b1512e28d944aa8fb17540f3547b8a3a0622a3cc06d04bd1fa63f4879aa8e7112c07e546f83be035c12c47c18f821cb414f54678ea21f02a25c70d2895518e3868556a8bf14e4062818ea8b716ac0e75459853a1ddc40e86f8a8af0d749055455888e12baa29c3f3086151462f086dca89f01b40144e2b8ada38aaa25c62324cd511e41087a90a91510610386e2a87f14343c6543d856a18e2a1bc07324fd50d664981511a3d50be2e89472a85b0d84905517786fe45da3acc7590861506692a829ca8230b0ca07c339047d4c86990838aa6eb143434986f8a6cb1a4c3f3522d875203fc23f521f8226062290ec60b14b5482e1bb8390a4030ddc12f51e78a3a50ca8e1c4ed08f944a629d9128a33b041c0c2517781b24962894c4cf0aa5436e06c825e8eb31d640c750bd8b9e079a830c72710393f661858bd48f171e2c4104f65903a1c9c3714f1f940206745374efd87fa13fa777c81f0f4e102a732c5a70d5238ae2bd862e9c4f0dd418992268f7711e431c41c9808e07223cfc5a503951e163c2879f00c2017c732479f8f0a3a4402e8e688f0b0144029805520051dfe2d28745807a073239cc0f100823c7a239c06b245911ae2e381d8883f1f343dd846a880b0744059811883af01b43cf40c980d61ce40a3400980123bbc02b80c904a644a40298efd0e8a436c017807d05ee1fcc398929124ca075c8f3832524160f548ce859d280e070c90f921c864b16f42c8931483af075c8e1847300ae032412991290b8e0024777874521b600bc0298efd1c4e38ac96f807d0e621cbc93292910ca24b140e081c303da07641e4834f05020dbc10c8535064a099c9bd920b07be479c8ce841f2592501c20284450f11075e8e1847300ae032412991290b8e0024777874521b600bc0298efd1c4e38ac900807d0e621cbc9488651258a07040e181ed03b2075c1a7828106de08643c2877f1e2b0bfc16744738e8a436c2c8920b00ae16242394e2d88c250f23a2c0091dde1d140b491768e8b00247778745056205747ec4745a17a41843a28e2d036a032402380f1039e15bc04480289c5b002477780c900d605448304473a43e4b2a129c06d08e503260048eef04a644a49ba80c903e64d9402390da819300247778f65009e03248ce803100fa1cbc3288253225250ec71680091dde3d9402780c9233a00c403e8731252249949ba82532252156c2de92c924160ffc9ef90db038208ac0208f15003e03b405c4e2d9c5a45da9fac35f071503269ba8253225200247778f65009e01249b293f524020f7c90580c921b600bc9f3473f8e5e194440240c984a644a49ba804926ca4fd490083df241616f423b80091dde3d94027936f07a60ffc8e191e7211210943ce92df28ee1cfc00181a501914d969ba82532252002477781f303fa080486d917726ca482a9fac00902d63bba9c4c5752711431e01690c6a6eb3f649ba93f524154fee3c08496a7eb094c89480091dde08040168f65009e4f9e39a9304a6eb0024777802d04a644a47b2804f03f24dd48e185c710061cd639a8768a7bf011c9b2425384a6482c71691770bde42f48304f158b3a3c529edc53f24554f262d292caa78b1a1c147521d80ae1a5c96585a124390476020811c84a7094c0048eef0426479c076866b13254f0e2d8804b21454e860f4923327994abe03892aea737011c2d782b9039d4e162549272a6df) (ReplayFast.packedGroup 6 0x54041ee83e519df12bca328cef03de06626c6d37f02420cfc0bf84f3066a13e40c081b7276e07a4014825f074612dc0cc8207290a13cc09084f9096e05f46f28dcb1972386421285ea9ad335046b49557036e54126b4c0672a0935062d5823b039934566ae81fb1bc933be6b0814f19a532f6a8c8fec80af015c6f445f18ca6070203bc33f065a05ec0c080b70176010c11f405780ae32f468a8dcf084a33bc2f88045074201dc6a0833f02fe0cb40c0823f11ea01fc1f180291c1a081c45e4d158be20f5c677c05700ee0cfc196823f01da23d2644c17f030206dc03a80288be3015c65e80771a8213f419f832d02f613ac0c08db1083a00dc2f88dcf084a08fc05e8d15001a322467782052a9a363496f8d690b864edc7144cef80ae32f46d885f11b9e016c03b8d4109d613f420e817b030208240b180c919de08ac02080bc8be301dc27584fd083a015c2f880ed1a2b0cfc196817b030200e411f80bc8be313ac27e841d1b62015c65e80771a8223d498b822b0072322402780c903e608341048d691c1a546c6c640c98b3a00dc97581c080af01dc27e833f02fe0cb40bd84eb030208fc2f888f501d6322402b806f019202f4014841d036e35a402980771a820814017807d07aa0bdc7068c258fe60c92064c077067e0cb411f88f501d63224020815d19dd015e03b8d41067e0cb411f88f501d63224102802f0be205fc0c08dcf0192015403e8d690e5e06dc03692c50052011402083eb19de058c6c685ef1a2a094c9db87e300ad032619f8077065a08fc47a80eb1912350401784fd02f613ac0c081ef00c2171ca84807d001a1cbc17b80bd0ca24b143f9841d01920c9470648f589fa05ec2758181017602d4022841c8be305ec2758181002a53b405e407789fa05fc2758181036a010c6128d6900ee4a5c0148db1083a0e8c98b8dcf00c2171c2f880eb191200c40fc95088be30604021817f00ee06d401483a31b9e30946b4833f066a32f412c88f480ef01dc6fe8d1480ef17c46e78c251ad20cfc19a81211c3e32f4212825900ee4bb270fc06302a232226fec5f11b9e30946b4806b00ca32f464481f9256901de060807f00ed17c60268c251ad2010c27e817b09d60604034806f191232f46fe8db1083a00c405e822b048607e4789807d1c1a1ccc2d285cd0ee217c26fec0731a2a01a464483d302b237f2612c0431c3e01b4033807500e232f46448dcf1a2a1094ab185a5039e561c9718d151b9e13cc27584f927be0acc1ef8cef1c4612046fe84af091a1174612558789fa010c275841d01da4c5aab1cc891c1a084c6e7842502fa06345344e1f9c3e06040bf81b5008600a41d1817d1b9e32f4212889302f621a42b7937f039e4f340cf8e27122d387e0c0804302f605fc0da80290746373c2b7937f02fa094c0e78e1f279a108c4348e272ac503260be83d507be373c6fe85c703da4fbc1e481d9058e345424482410191546e2f785cf09e613e403a93b72a3649caac2c07105c20792ac1c17b02fa560655389e5945a068c4f24aa783520674553550d80de5432abfc00d01d155f69f292c8aaf7162c10085e2aaf301b4074557782f605f458a89ff033e29b24c1c983033a25caabacded0c8a3572ab9c51506b21bea5c6c33f066a097c0be950f171a38e42168ddaaae355b448ac427084a374a447c88f122a069c49d4b8d95162e340d38b9c90c305fc0c08081005205ec0be957110c206bc43755718352067444450c980ea4322ab7d3b7096155b627e84f309d613e46599293084632baab5ccb903f632924b7c17d02f625bcab5896b034e25caab5c1ad033e260a4b7c17d02f625ba9ccc17f02f64e62ab4c1f904263592971c1571b1926ee12292e30c8925be4b789baaacf15bc2b88028aa2354440e05565884a22faab1c893033e245aa83cd9d084636d2463c03d2a0d220e42988830342231aaaed55d035255740be888b2ac3068448d555f8ce617a2aaec17b02fa213c43881a710c9537608294dcaab7555401455599a4e090c65053ad8be64eb2aabc17f03020e8401f8028aaab05ec0be8851033a2202a9fc33f066a54fa47ac425048623d2aa9c871033a227aaa8c19d10c9553e0148df390a60674441488582f605f4442819d10a9342e2f793b71a161f8c6f9554d83f2171c96f45f18be209e2a8ac4fd067e13cc19a84eb09f206040be825b2a29552e683814b19bd5526673816f19ad551e3398c98aa8b334c0b283d91ac1550e0fc80530e6a1912aa0c20f1b1154fe12d950caa7b173c2f44d99870a366293dd27b0c6154ee2df92dea5bb19444018cb8a5b7015496e92daaa7338049fe8da6aa6f36749bd8d2caa6b549c0a58d04aa6715ec31b537b80aa4dea21fc42d087d54c633785d1250d4f7602d93dcaa5f19bc64c528f893e4a3aa96c5d3250d54aea9585d50ba235d2a95ce350bb235b2a94c5f325ed51960bf817b09d613e408b94650229549e0bf817d094204fa9a0c17f030216049a055258342110a9bfc17f03024dfaa91c5cd07d154862b98636aa2354443af551fa5d201f2a8ec18102fa0954074551b87b212c2a8cc2e126c134ae0bf817d02c6052c6958cff05c204f2a8bc24704f154560749292aa27173c0f455118f2a4b223c8c1b70f21543ea878247048635b2a87c4fd09e613ac27c8ca5048a4a4aa86c18102fa))) (q (ReplayFast.packedGroup 6 0x1fbc03e9369009e01442dc8c9f19920bb49b046eb9a8a35346a4855d8be61a0c2d392f688f70c94020800d04c2075c68a847b00fa014c0288cd31a02549c0b28d6088f70c940218041008a004c13081d71a2a0bdc3f9847b0aba0bdc3f9873124ca0e8c68a80571aaa3504669866b0be6174c71693691ae216e42d38d750d06161a2aecd1505ee309223dcd2d1a4e163c33585bd0bc50c9613081d70746345402b817f0302322423d83ff08320c942ae807d0e621cbc9328651256e34b46aa81b5100a00a40378ca08abb05fc0c0804d00a600a40da8d26864b098423d805708320ffc0eb83a319123454192855d00f90c9602b841907fe345439882f724ca1fcc95b83251aa915760bf817b030205f402680530052355442888810cd64adc3c987b72a4911ee0eb83a304c234540bf817b030202f4115847b0faa1d7c17b807d009a556a23dc057030205ec05e823b0746322468a8d270cd6014c2de807d0e5e0bdc32887f3100a3bdc9b4855c84c3075c02b817b030200ac018802f005a09842d48419077a02f41e9823b1a7611ec668455d99420904a864261971a34b20ebc07900ae09840eb802b006200bc0168e1f02f6060405e823b1a5a33442d483bd08ee0fba21fc43f017a08ec73f41d783ae1bac68a805702f606046e2805500fa1cc4932929118b602f4115823b0faa15749714c5b87fe4adc21f41d78dd6345462d873100fa0154029804f00a232bc6ac8d0703ae0b840b48d7e98b74a4462b80791a2a015c27e817b09e613ac27c81810b5210641de80bd07de11d4115823b0faa4ea46a480550b76163403e93d32629315e03c83ea8dd7015c2f98d15001a01140218c5b0dd60ffc0528c5724ca4adc6ce843f1a5a19ac9bd4c5b808601140068d1509fa13cc27584f90456028c62b926525221f549d4855d1a59315e62b873100f9315e0c0817d00aa014c0278d59195e095406f46eb808601040228d1502fa1bac398807d00aa014c0288cdf1ab2341c0b195191afd1bae68a805725221bac66d95371a5a195c2c881c30c660a5c2d38db88dd74a449328d150b1e501c2ae8cdf1a5e1ba608281c28abb163c1cc8d1502e601542dd807d25be1cbc17b92c50fe60f2497686e90dd6315c0d8871e88af1f54963930284c334540bf817b02fa15740db826118b6374c2db866108ae4ff42c787ef0fe6499417b940700fa115402680511a0e04f41708d7f02c64e7c66f44579a2a015c0bf81811b3a0e8402280291c46013422b4c5b9a2a015c0b9817b030201542dd92df00fa1cc439782f724ca4a4496287f307924bac62d939925da36d471484190faa512611580bca5db14d42dd858f262a4bb4964539998b614d42dd8d1502e601140218db51a8a163c9c6931525db0fcc97852eb9a2a015c330842327fa4dec9718045008654da971c43f02f6060405e823b000910fe20c8da084c306dc68a805702fe0604000802b000600c4017802d1c521984711843f194201b401483a12a6e336c11d82611b7216343218da09c4713f40bd84f309d613e40c093a91c463672714c17b030236d47118d44994305ec0c08cab1942388e20c8e0d847602f239fc053001a00aca84455d9c1a014c68a855d1c460034015807d0e7e5452711c55d1ba601e468a805702f606046f6866b26f6351411d80bd1c3f10641f5455d8b7a014c68a805702f6060412286610c8a076c4dd87670ed215742c7822b0ffa0bdc320807d005602f420c95071b41383668a80571ab235b4330937b171a349a6fec7351ded19362f9866f0c9937a6a248e149ad3328483a8d449a9f10b496f4d419aca35b49fe8d549a3b35741218cb29a2b015c0d6c96f035a2e3410982051a7906b64b781ad190a2e341038c6899df084caa0496f92de2e360218d4092df06b4a8185cf12de245464c496f835a540c10285cf1a9e24562cf955e918f0cfc19a941528f24eda23dc47b0daa352244fc0492731218644f88611909227e44f8d6503e634f244fc201041a349a430cc6d03ea31a20d6c33519de0cb41c584f3035a01a4031958302f6019c006817f09d60cec03f896f0aaa154426a83e5022e540468a956b0b56073c48a880d057d06b644f833519de0cb41c584f309d60cec01c88c726fe4d0404181a70aa20f942699501279a1af417941a782f621840d68b8d033e069c4384b8daac2219244fc33519de0cb41c5817f0302019401c88c7113e54040db87ad00520e8c032817f09e613e40be813f095a134caae489f80ca00e46e7937f066a33bc196838b02fe13cc275817d027e020c6f483dd07ca03ac3d68551290a17a4ac18673171a55b20d6c17b02fa222c42781ad113d343e6b48d3a99ff03ac92d4b89885a17aa124c249085a2e245454cef867e0cd427584f919de343c031806700d2019412c8d01193e341c0fd81ef0486344467f948527be0e5468c83e3199e3474242842d1a0a37e62308b989a1f33bc0bf817d00724dfc4638df907c60f94a328d0f027e04f41728de89a1f343c0b08cce9bf354049578cff040e3442463c23b118d37a627984f907ba0f942564cef807233ba6e7c17f0302559a6d8c32d09d618d431985a70e0d36360bf81810afa15fc0144d699bf207d46b04cef9a8235a46c6806300ce01a4a8083e5024213cc27c8cee9b1b35a46a0812109e613e404180eb1b1a) (q (ReplayFast.packedGroup 6 0x341c07485ef261220546bf455b836e345402b817f02f606041d08419005202f4026806d045601f46578733048e4e52130c057171a09dc0b98d5900a6015c0968d151a5e00bc03e872f0ca20982215c33f066a4afa0ebc02f00fa1cc4932817b030203240eb938c84ef074c0968d15074632241ea875f08561da413b83d902d6369a13bc3a3191206040bf8029036a1bac0bd84f309d605f4018807d0e621ccc93287712a1254341ec855b0482154496483ff017a08ac064827704f200141c18435111d1bae3758d548ed3014c1ec816b1ac110ae1d181d3191210ac029804f194910ae19a83a303a6322419f8259030205fc3af8029036a3634096805707aa173468a93b308551bae0bd81811a4e1bac0eb80c88ebf04b402b83d50746074c6448d15067e0cd4026806f04b21d7c5c6842a8ebf17349a8442b8ebe10ac6d0957500621cd23afc17b030235146da802f019201f41158731017a49949c9442b82f60604331842b045602f41ff86eb0c8a1d9c3b487b705ee10f403e8427006232aa375cd271aaa00bca8f938c885726ec69380c91aa9098632294851ba505ce0968173005e00c41308d2d07be05ac69d4261971a015a0b9c43f00aa0efc0e9812d1a2a015c1308b8d02e601f439792c51ad210acab6957120ea37b2215c0551a2a01f4398926500ae05ec0c092df0ebe16fc11580bd07fe10649c68db482e7015c5c681b700aa34540bf818102fa01b49a0802901d20e8403e872f258a05cc46392df078a16fc24486ea82e7015468a807d0e5e4b14398926502e637b462c8da1000a16fc9c6859d25be0f241f9842b25e1231e02a8d1500fa1cbc962818102fe06dc01483a126820efc03c817b08460fa437584d1022e057467946eb9a2a0cb43758e350fc634642f78d91261220561c288b68dd7173c35e426180aa1bac130953f00d601f496f872f0ca255d421181511a31098637583bf25be55b4ab882611ab910fe09685c9087d201694380569007007498346eb8b7e171c6b641d787fe51220e9c00d025a0cfc19a81d30b9e1bac0eb825f03d11d7e398872f25224b14981855b0b7e07046a241d780ae04b40eb81d30dd6003468a818102fa03a4120873f0ce6195c0158ddb00aa1d7c03e8d9928561cca3afc055001a010401585ef0ebe1cbc9628e391a161f56211953a8ebf01f402a954a8e7f173ca3a80568dd704b40e985cf087f4e8c02b41d383a6075c02b812d1a2a52140068d59005635b4a9f85bf1a9e32920e9c1d700ae04b468a948503a600ac006953f04c232bc6598d311981098602981d300fa1cbc32892c50c8a55d48448dd283af04b413083d900a617340218041008a00ac00680571a2a075c21f8cd100fa0324398872f04564994328938d0c8a0ffc9f48cf2887f014c021802b1a2a015c03e87310e5e49943288645087e431c9648d3b1c020ffc064822b27d110fe0218d1500ae156c2ce81d91a8a09049a841d783ae336a130c12d04c20f6421f82ed02ca1baa39bc67321511bae0b18d848abb0414081896c85db13e4006805709e60bb221fc12d001a098402b804107b213cc27c8ce702de335c176c5ef290a231c258927084c304b4020954483af0594a9a8da6825b34540eb82611b5a00c41768d65087e372c09685c700a601f439f92dd0e5d04b60eb82ed1aca014c02b812d171a34f221fc1d705da359402982611b5a00c468a805702f6060421f800d00de04b465c807d1a7a1cc4397823b24ca194405e943b07fe4fe221fc3a303ae05fc0c0843f1a7a11ee0da8043005110fe17681d71aca345402982611b5a00c403e8731252249942ce812d280e070c020810519d50bb60eb817d05da0e8c644804119d6058c21f8d8900a25464688443f83ae09846d682ed074632240218d3d0b3a010467580311a2a015c0bd807d01921cc4115926525224b24a038e2d03860ffc22a8e15052202ec2d386ad0c7215ec37f863300ea01e433d83adaa3a03b2176c26118ad04b61308dad0b3a00c468a817b030201f406487310456499409680bc84c3345402b817f02f606041d085a9008a10641de80bd045608ec69e802f04c235940db8c890052372c026806d00e201f465c8d110e621cbc94892c5038241d43f1859b1c223864a958de884c300bc03c805300fa1cc439792910ca207042ad859b1006076470a8cb9048211d4a8683ee83af01e402b817b030209840eb802b006200bc21f41d784c2075c68a82ed08f6013403783ad1ab911ee17682611aba014c68a85bd2a120eb69f38cb2864b014c0ed42ed83ae0e8c644804104c20574671426183ae34541308325001a0114020804308f619ac176951d0aba163c37593fd26d2351467985b902c638d46c882e3264e09041d687930f2e1dc4392827b03860e0c93143ada7fa38b41d68e31251e54e2375c00d02fa1fbc3f9926525220bdca03807d00a21bac66795192a4e5522375c6e91a5515760be8d2d19b616446da85b70bc61fbc9488815029635eca8c8d0485db19ac022804300820e8c68a805705da34b466d8cab0b22013c03e873105ee4a443f981c30bc60a5c2dc85b71b7236f42ae8db485db19ac0218041074601e468a805702f60bb495b83ff01da02ec11587370e620bdc94887f30faa4ff49b48cd10b7238b4375473780fa013c0ae8c9c85db05f43cb92650e6e) (ReplayFast.packedGroup 6 0x112423e4ca184424de264fc37d0689327611085fe92e70d944b94c9989ea107264ac6052969324610e874e991b220c0e6803d07e132261d985b299030d940c44c7986c6071c63ac21d047d191e32386490b0d1016020840498d316f4abd4c658a06529262fc5bb2629316e0368cfe98b30d4ca6e4c57886653aa615c20d26f5309601b90b6973703dca34417980b250ea043c179010d2e6601b938c88d7018423549a7806a38b24c8c5d3270925de1ab94a092e7148c90f496d8b4a073a11bc043046d23260fd93048fc7017c3f148c786f24962459c42d0cba16fc12385ed0c811f4690286c90da21b3c8b1464d82fa1f42207c5ab081d0aa6154864c8b6f16b42db488f87463222441c04b212d21161b094b6908714a4a6c483d80963c5a41bd4f5017120ce0c4808924f9206e28c854e902b0ccc193823e900b1c3c93547698a7a1c4c2aa476784b6097c044944e8ebf0d349ba473f89163c1220ac62d023d103e021823b03a10b4e207841509fd0b46169832105a1047602081870cfe0472326c0f3278916de0248c2a88f700dc2ce940688af019494c443f80ce17649e1442b82fe060423d42ed8b4e4dc2149c19d034a25ca130c0610c850766a0e81d8834f01ac074412d89162ca2028c057067e0cd402881a704c2317c63e842b087e31e42e6829304b204b42139351191904b6028812d034e10fc63c842b066a098419f829304b2317c636824305da0e8c0be845700e60f346328a8b024a2e6a22bc335067e09640bf8181005203b441a42ed98be31b41218335067e09641ea8c75190213ac27c804118c611fc22d8b98852704b402881a7190210ac02b843f18f20f5463a83a31a2a32245c6804118d2318c14982ed18e110fe0d3805118fa098462f812d190234540bf84f309f206041df8425256a31b40db843f18ea0e84022802900e23194257848d165110fe1df83a907d110ae0d3812d07de04b402881a718fa3214335826118be345402b817b03020e8c1d68c8918da090c789930518ea1d9c20c8771017a08ac13c43ad808a0fc2130c051034e09840378c79025a32040358c6500da31b42e3804d1a2a015c63e8d3127de159464687a3192a4e1c2e8846b0482193464c4261825a01440d38c8109e613ac63e85510a8e09841f483f10b9a345402b832d066a55dc48a839084c305fc0bd818102fa0e84022802910de067444d41d393e6067453141a7834e04b468a84f309d601fc2a8803902fe05ec0c0817d2aaa220c01441a7807234540bf81810856069c0db88330051069e215817d262610ac01c805703a6060419f817f066a09640d39559106a20dc01441a79a2a015c01c842b262e0ffc20c818102f602d4115826102fe0eb40d383a307ba36b46d080290cd6210a215c12d1a2a13cc27c806900ce018c03284af066a0cfc12c817d131625dc4c881251a02090c64f43ad830205ec05a822b262e0ffc68a875f034f1674215412d834e0f6c0964277815618ba0d3c12d0746014468a805702f60f641e98c7d190a31d4335858f034e322401580410086318c634843f1922169c13b83ad0fde4ff42f18c8d0b7217cc97b868319290eb69329291256e156c1ff822b017509de02b80511a2a04b41e98c7507b232142c783a3034e3224015804118c6010c634843f1922169c03a81b718fa19ac0bf9489014a09dc64685b727fa4e043f784552522070c14886390d5a1bfc2bd867b1b6109de028812d1a2a069c03a83ac834f0f4c63a83d9190a31f43358c6d0b7a3c4c9b48c5f0fda01bc32881a70ba6543493982410942076402e8c64834f01bca9f412d84ee34540bf8181034e115c1f08039025a372c6f2873f0ed235940db802919fe559465c47698e7e4ad467f8cb88e7f019c0318d65256a32e2096cd1500ae04b439f81d382f6060411d80b4825b345402b833f02f613cc19a84f903021cfc05a80b704560ffc30c812d00ce018c03281d304b252a425b81990b2210ac3afcd9d1b42355495a8caa825b05ec0c080b707fe02d4115817f26fe04b401487690b1e10ac3af80048ed336843afc66b108904b692d812c885700dca88412d836e10ac41e95712ada04b46e28ded00c2206a39fc0eb00fe373c9a08d8d26fe1cfc0bd817d0cc219ac6f6842b1be64bda39fc17f0302232c464802888af069c13b80511a2a05ec0be8c8518fa19ac78f443f9c5a0a5c86b41a788ae01440d38c6d18f2345402b8c7d1a6254bc64641a788ae345402b833f02fe0cd40c0803904c203ac03f8259087e34740d388bd117e00a20d3c32d09e60cd427595710cde0e442aa81a688af34540bf817b030205f40db845700ce00e4aa7445784ee01446428c790b7606dc68a805702fe05ec0c083eb18fa0e842d48045083200a41de80bd009a01b423b822b0476317c6318c69084a00cc22b427780a2015c1f2954700a20f9468a873f04ee172440246eb8b3e54f20e9cd1503a613f427984eb09f235b46f68dd3256a4a4a0e9d50f067e0cd412d81d28ab700dc2ce81c0887f05fc0c088b1116600a213bcc7918fa32346988c6c84c305ec0c080b503af189405b41d382fa03944d395712ada05ce2168dc4825b357465284271ad901460b981d3025a345402b817f065a06040be82771b8a09840db8b8d1a5e00bc21f8dd30cc6156c6ce81d7009a013c0288029195e))))) (q (q (q (ReplayFast.packedGroup 6 0x55ee2b8857f0c6d54862d587449a6f15a4a90469f8d3e34daabbc5a90ced558e16082bf06c60732a08c69329a532961b19410942316a4664434d86620c9c161434b850a0b0a1a4c9992ac508561a58349069a2842105c2ab194907feabb81ff2af607d4106820a83ff55dc10a81ff041555ee73d820120dd55deabb957b03e20824105557ba1da07cc7555577a11a41e40fe8e82aaeb55d4abb81f5041a3a52abbce81040241daabad0c51db607cc88a55678b5a1a9a6acc33906560b0a255c4ab032d266e035806d1c5126264c4899a9a23490c6888344933726944cd8d5915bd445e1238243222d55962ba85690d4d558e5328a8904c629e2947c36502f615ec6578cde9ab3098c4c649999332298c1328a60933309a41378a7493174a3c6ac498993122664137898aaac313343704cc1802e3302a69c60b06ae534a4c4c26504d226224cdc2631335557e1ab8d74aabb14dc095818eaab716042b786acaab30674540554f86ea0e42aa6cad5033a2962aa5c34505aa0962aa2c1bd212530fe2d786a8979f551461f8bceaa8b1a54aa242e98b56074206fc0df244d0a3e174828ea5c7003c9714f93807a020a06fc01f0032037a345cf931f4607d47c1428f81ee1a2c147519d86a2143c8ce4d4f8a7e353aaa4c1f51d9d29260808a48aa8f2d040de8b7caa8b1a4c5e35419a8321bf2aa0c44d09fd1a262eb86889a8b13bc6a2553f820a48d239dc37117d1086610c834f0e75254e1af89528dfb0d4c37e53838aea4e0a60ec00f003e046a60dd44729ea046a5b5cb6b183a2dfc3048c4e96d7306c3028b6a9837306c5be441586d61052a9dc36b068954e62d686acaa6f16ac31755358d6a12f436f552f803e00640714c3f8d2e30fa343c6870d5154ae1bd9250aa4f1144346552586fe15e42bf864b268154762bc857f0c95546e00f80b6aa331a64286810528b1545638a945694930414524551186a63252a87c039016d54361bc950986ba0e42a83c5cd0b0d4b7e1bc8804849f093c96f550186560e2a93dc5a724f553ae2d594a8a9bb077c12c54d985120d12a66c21d296f08fca5ac04312d952a601e81cea94b16842f485750d5133ce2e78cf2a94300ec08a54798ad21aa2a34c0f7051d4276025909ca8cb1684354544f802200640415449847e496e02190a08e37496c38d543b8086010415d542b86ce41d41c7541d97d2506e35a8c48a7f30ddc4024dbda76636f405c53efa62601bc03183eaa7cf003408b527186ce49c438553c584be096c0369312a767005c00680b8a74f1b048c153a38046005405a539f86ce1a94290870aa7330dfc3e380dd00ca064a9cad335007a0aea9bdc5e126f64dd29c9c5a10d4e4e362ba85e8a70b0d6c984537b89961a4c7b24c1b8c16306a9b8c3cb07dd392677984271c914d462d285a105814d0e1d8927690231e0c4085341837206dc12d533585764a3c0e6532d8de24e9a993c24b26854c5e2cf85e9260f15cc3184135826a04bc0145305a5da01c412c4cdf8dde337a978c04100860b02976c25f04b24bae2ea93cca5c700340715075a0ea210a96fc08f26694b76348871ea58f134424052bf889e13fa683c527015e027468352938ad61a9a683cd0719014a3e15d85af057d327e1418c9ea4e30af42d58d1ca4d70d5c9ba4d019a020d12931c03b022d496e29286210e15489e035813ca43f018c04152058a1e040c265846ca1af0de491550c78a3e107285bc379244d425e35a8445097a04ac24b420b9d1e39e41058e96a11313dc274847ea0eb0ad4a2350618a52511c15a870a9e0b179433b430d861a3c1278fc06300ce0962153c339054e08fa78bc30f1e0b0c4458a4ef78dda0d8c655823f09d60acc3854ee9820648d273fc5770afa192a71cc379071d37a62e58de90d7d38d6107821303f243b2718cee9040e3a32677d2af19e6064a638ccef190a08446384e2d9d4207ec7744e2985060bba711c19700d648aa70fd32d032538666398211190d3856032813c9c231a9c1614d9d9b3a3a82700d3611fd937ce22984fe8d87172c3618de98ada17a26f2c63d1865374e031941a9b9f459c82881571dc5372e03281428e931ef43a44dbd8022050a6dcc067019d36d612f82590baa36c603393cc9b5b0dfc9184c798c3e31e26d3d4cd0d8a079403884b29b3b3a340fa8ee8826f04dc0ca4d99850a03c415d4d91869a1be26c6c5d10d8d047e310811e9b13189411f4d85837634426bfc6f104420d126bdc17f050a48c2697c0dd1a5d35d634984cb20c135b630e8c889ad348ac0448cd09acb0bcc6b0c07103d1357629584fe9ab31a9c15f4b0d8212043c014430d861a0c045864cb38a3e32ca6aac4612701353ea7981969a9b17cc11f4d4587f233426a0c3b30ec534f619c832b067e033269dc33906560af2697c0db005134b60cb9239028534ae1128d049a4f0a1c3464d1d857a0afc68cc04703992dae3038b6a9a230a140144d0b8a4e0d9405781890c9a0274683c1090051341612d8cf304bd34061fb83f90451339e6738188819b490c066834499ff010c8704cf380da4f32673c0410171337e143834499af0e841d183e699570d8c6554cd1832e48ac667c06b01c5332602283bc9983007c0a1476387e21d8c1f34cb980ce0792659c3b1083932be0478228995708fc652c2a1068920ce29188328893) (ReplayFast.packedGroup 6 0x1b646f14799ac664e6c3cc83e51bcd1e666c18deb065e0cdc37685bb0f32199c3f8877125830e2c1c28b191622182c13e4d0d89e20cdc041806300ca32d491592c11a1958f608c811b014e513ab19d39b1be21bc437685ab0c5e1fec6c1962b0dae379ab15c6731bed57aeb1a939b2c66101caf5962b2c772e34b1bc5a50de21bbc0da8e252c6e161c2e785c91ad658e66988e20ac6f23041f284591bfd58ae2d2939b0de21bbc37681b5171a3894645859900aa00c403e873124ca501c3ea8e210b92161c34988ceabd7101cb15939b171a363caf58e0eac570efc15881c907d658ac053811889c311142709234ac6b3394b18963393062c9ab18c407171a33c2b16c6d52c5958be1098c8aac5b1b6c6ca4d77891635dab15c03d0562513c08d56278b5e589a985d6231b5d1fee02387fa9c3b38743648e40a5bb4b743c741fd83fa4c2ab13c6ef0dda4e6cb13562983f235e2b13d0890d4d260e27d84e9171a1072149c293130558961238b9e95eb091457a56099b1606d42d895b51ace220c0fc9608ac471b443648d7d187e36eaaface370d9238caa83c6c919252bae6478c6f06820cdc12d81fb15d5362e0da85a52a0d2bae1228aea9aab17646c095f51b9933666c58d7d1b2a33643328d54ac4300c4a3f55b58de21bbc1d195b4ac3f57ac6c7561d9afa36bc36b8dbaa7e71bbc9f9521b808e486ab0cd6191ac630fc6b996170d9235dab0bc6ef2c2d58661d186f109f60d0c27884e9036a1b3c6bb86890b5e5862b0dc4f1074206d42d884e90de213ec1a186891aee30fc3648d72ac331b546b94d039abe30fc6b9858d00aa57b4025864318be35bc3f687f30ba24b1417b8d770fc601f4681802d19aa0ac423b932eac2f175c24f86bcac2b16c41d086f109f60d0c27884e9036a4c542c68dd71c0a1a243678e3c9b5736ec36a8daaac271b240045315a62a1bc427d834309e213a46e38df10d124b52b08cdd70d923762af8c6f12be130fe37786ed187d4f4e2f193d32bb1583e2de86ef0dda1cbc17b92c50fe64bfc07386570bc61ad42c68e3d187f0acc61f4d1387e212840a88d12ac1b359c3788341066e096465d8655256a174c6e6560b8cba26eab04d5ed0ba6384c11580531376198c6f356078dde1af435f8489058e4bec97f55078de21bbc1d19506ac0b1bbc37686a6ac071b5c6f856018b621bbc37695fcabff1b6c36084a31b911966af685b107421bc427d834309e213a40da86890ba61b4471b8659001157f623a86a6abf70cbc19b86ed07161c5aafccdf50da2360aaf3d5e71b0d57de2d786a6abeb1b446ec55f38aa24ca2af8c5d30ca957be2b486bcabdb1bc437781b5074216c42c353fd84821952980c6f12bda354c6be85bd27fa4da46c98657260157b61d186f109f61bbc1a184f109d206d4af686890b0e174caf786d11b7d57be9fe86d11c6d57b62d585af0f3216f436b8d728f331e64af5c6d71c4957a636d86cf1b2d579e3688e06abcb57946988d830db60f846f155e59aa61b6c1f08d62996f358c4648cb6abc7163c2c68dbaaafb101c2ca957d0885194e2e381ef02f2194c2ad4d9186c236424eac1fb00c207620e0c22d0381016602c81fb048607624e2c9c513aa182c4e149c58c12181c4e255e1880e16549818001259107662de81d8abbf14f41bc8196a4b70acc92d55dd8cc626eaaedd5db1dc6059c73055db82de058c7e555d980a607e403e52ff8b8e4bfaaebcea92a8f055473341c5806e0712853d0a721c611648674bcdaa8e2f32104c53b28a907c61048e851d5a07c474c4209abae08240fe907aabaf423c0f990eeabab019c0f453e780324f9a573c60915cd353e1bc8d4e9b231c4438344c786c21c441c844039016364218fc4c70d26144437384450a5e529c3ec87db0f7a206423186f90dea0c7c20187cc901f14244ba411f86c21c3c08f47c98f92203a9bcc61526f1524ea1f86992925574e0369512a12f14dc84b50af80b642ba789c1fb1e2555761b8955c9c730d7c71c55278b4254f2146c28d2a4d26460398990aba300bc00254e18ad253823b3d3410ecd117e035845eab9f0d945868d85058557361dc94430051572e10381ef221157260d281ab109d571e0d589eeab8706940d589daa22f570c05e4f2ba22e3cac1228f54ab8b0d5c37c55c3803e045aae0c211041e080c74155bf802e003405e55bd90da1a4c43c55bb8b5a0ef2adcc533130d56de00b800d016956d62ed85869423106450855998f5a12b276dc20d03e64422113c2270bfd3a56acc8edb03f63a52ad9c3670e1556c61988327057956be00f8011017156b607a8116ab5707bc1028e92ab4706d4ad155a98a521c2aad3c3eb07420ecc2c3408f811e0d12149c5430525510e22594428d3f0a1c34f4c9f82fa327a70cce19041e084c6c555a5961a0622005c2450015568e0dc823eab4316ac31b559f8c020142acec6a71a3920de0448836a6ef169c9bb8636ab3716842d282bcab3307e41099114ab2f014c12281f900171704005559586ce4182ac9d36f057925ae35a904e85270a4c0d5896aab2306944c342a786c60a9aac7c3670d461c2aac6ce352b1a07ec1088e8eab1b38d474b81f71d55562e292841cab130a14ac455338ada54caac4c33d050e37caac3d5871d2a07bc7405587840a07e483b5583814a00a2a21c2852885)) (q (ReplayFast.packedGroup 6 0x16fc130859503920e6c27486ed09ee158c6c193df24b633942428df108c2269c4a5882925b9158e00e8341066e083c0fb8c7f1abe190412f95128197000c06586711bed032e378930c800709840e489830de21bbc30180cb0b4a172440185630c96195c338873d080e000c66682532c523c6c64d473d8ce238ba2b1c6f10dda19b431740cb84c2032c20385630c1b2e347074563971a09840658407039258bc10881fb1b1e35ac9df839500121b2471240cb8c060efc065843d0c820faa21ec6f106820cdc32580e70baa0962065cb8d0cae180c13081c9104e383c0018cbb04a6359c0fc8641190d000e2ca805b084a10f435987b50f66000c3fb9265258a1cf4af080cb0ac6098c30648278c06195c0e488cb104e1e64109821118c232a49df839519961b2466348cb8392094c46582130c8231ba465c1fb0391209e212944511811e6665d81fb194d180e301879910032e3471047998c0607243cc8c8f2c86083c0fc8d931ade4f7c2f78cf50296346a3ccc261080e18043cc8603130619dc32b86f10dde06d42d287fd084a330c320c0630c811e663018261130622cc71084070cd23082301c2611306108c40088270f3222cc707865f181e260c13083bf1002108c41387991166383c32f83eb119615a41a083370c06019c0f48f1b04bd232e13089831166072427484f70422363c3fd925b090a58c47128461184d22ce37886ed2a6d209e5c6898304c219dc400c4230de21bbc0da85a5100225142c348018b4a108c37886ed0b9e179431787990c070d0419b825b0c051e66203865b181d180e6b58663048a2e7a130c9830de21bb41308daf0b4a180c6d9862f0ce6370a301c2611b5e368c37886030cae196c9868db68c07368c4598db7084622cc6db85bf0f32180c40087a12606013402a882691671e641308daf0b4a1bbc37885c904a6355c40181c903f2209e63b864181d63e4a301c2611b5e16944c186f10dde06d43fe86030b6a17242e78db71aae17b49dd46038de21bbc37685871006250449f86031b8619c46db85bf0c82090412295131aad1ff660789250bca161a3ccc2611b5e368c65684250ffa1e643ce47fd80b61bbc98183c50b6a170c24486bd1b7d1e6637887fd116636dc2e4864b0ce2370a130c1c90422084c0fd8d7d18ee355c03393b70d6d07264c186f10f32368c1308cdd2736209c6d785bb2bc62e346d986650bc61fb43f892c50ee2232c3fd82b10ad20724115827904822bdc21186551b6d2bde699936d1aae01340f448cb865e0cdc37692c11af9230602d842526d9209e3cc89830de21bb40da85a515ee36cc460862e84c31e641308b8d1b6509863cc8af71b5e16ec6d183bf07d609842b485af104e36fc46596071aad232e6dd8daf01fe4efc36b8cd8904f1e6457b930a84c32bdc3cc8daf04c21adeb118dbe8d234b14328839b036607b497f86b70e3e2d2c3018b2684c31e6457b8daf0b16368c37886ef036a1a442c385d90ba2355c1308db68d230efc57b83e70f3236bc2c585bb1b4619942f187ed0c02260c1cd86ef0dda233c41388bb1196180c38f86772842134434886a71b752bde0da87990b4a23046d18669169123066d186f10dde17946e185870ce236dc21188be8f33260c57b8d0d1946169457b879901fe260c0da88c12c0a422461f8d8302c60f9463f48c181fe1bc437784e90dda13dc2428df108c2590459b88c10c0a161c2f28b3499472bdc3cc803501fe260c27486ed09ee328c2d78485217216ec92e8df108c22cdc58e860527014976a3f925d26d142e66f38e17080e118458e4ca395ee260c6518d0d1bcd328e6518af7130642e42038665164542e62dd8af70f321bbc37686672769328e57b85950f3200d437786ed0cae328c2dd85e327021fbc22a846124ca51fc85c4ca38cae2bdc2ca8799006a260c1df86f10dde379c20388bb25920fac3c78793007a1fe40e6822b274a384c97b960d1946359a57bc79913061bc437786ed15ee37ac2d5862f0cae58ac6f385bb276b4e0422a846121731a9c6f84af795ee589c3cc80ff15ee42241df83e92c760f9a57bc79915ee42e4a8f96330b3211845c68e0f2c6e4ed2a8fc79915ee42e42dd963308c219ac9c050b98dde1bb4afb4af793062c9c26a8b4508662cba3ccc7992c6a4e6c27b84e915ee11f44c18d0d21714da62dd866526d142e69cd951f2bd61154378963f0ff60ac42b485ab0392383c115866b18be1fbc3f892650ee2501c00086431c4242e432a563fa73658cca8f8b8d1b1e1b5c7075633971a3892af5c58f0b32385aa8fc455273634341f293b5171a166471253b5971a4ed46454d0d880e2c9a3ccd635273613dc2748af708fa11544c18df10b3234346f393df0f3231fc9dac0550062547c9da4d0dac6a4e6c27b84e915ee11f44c184552c6637ac2dd939b1be2166402384f1066e199c2f187ef0fda1fc493292c50ee24ed4a038c7f00021e649b68d0d056203ac0e480a7245632d411595c304f213540628a6c95ef58d4af5963f15ed591637886ed2c5618ba57bd39b1be21bc41a086ef066e1bb40da96430b4a4f7cb2288cf0b0e173c2e48d5f04b637bc1228af6ac8b1bc43778df72bf617942c386931181590e1df83eaac7f57acb1f9634ac832c943498b1cac7f011cb1f963d856258f40e4563f93064e6c6f88d830f32) (q (ReplayFast.packedGroup 6 0x582433483ef0b92172c2e781fd04f6014c130427b89e213dc2568d5b1ac6108c6bb8c2c84c307e4b0541fd89e213dc2568dd51c6e380c6b781f909162cf2065c00309e213a42a886650002220c1098b41165a10cc59180ab1325013e3fd84808007013c33282130006032a027c001000657b402785d507be359c33481f90195000e00095ed009e17541ef85b5110613c419b86570c92000c2a184d526de0ffc0558d6901ca07f46b381f92c1907f62c581fd0426178a0fed4710fe1000e000800327e2195c00095ed009e17442ea83d307be18042da88830456427419786ed067a4dbc23a8477057e19f438c838303fa373470b8d671c3607e413e85930d221dba0fec00103fa356c1098d0283fb0004441822b18d208043f8877104f9076e332865b1c25013e00083d307be01e430095ed0b6a19dc33480cb042607e46b385d91c32496c02740cb8002220c4c98b2d01564dbc59184d508662d02027cdcd1c2e384c70d839b00aa164c21185ed0d024c0c49e87e8800700044418003013e02acaf6804b074213c427b81b507a6013c06581db0bb201b425b94f301c1076e1a084f1066e096c0718e2301c9032e2e884b729e601ac989404f8002000c26983d307be220c059809f015657b402583a109e213dc0da804f0196174425b94f30525032e27883370bba128c0cd8292809f0004af685b107421bc41a086ef09e20cdc27b92f70bb2097c25b8071252e04cc0f2400389a24dba000c00303b601d42ed8d8b000201e40278d1324e5013e02780010196260c0fe840704262c9a0fec1b50006076cada85af1b16587400181db25520b8c35b41db809e000c6c58001019607f4332858b04c2355c02987f703b60904af88db684c3032c02780010006362c0fe86652c4249943f78c690426586498041fd9b5e359c0188595080e158c964404f8006362c00080cb171a36cc70780310b1e013c6b581c9840216f433593d2809f2e340da86ef0de2000c1d181fd1c42174c2c385af1c4a00046d980311b16383c06590c904a609040e48cbf0cd6013c03e87330ee209ec36483830012505cb0f41fd971a000c6c58e0f036a07f46b595b50b5e389436a8dff00ea176c939849f2c2507f65c68db30006362c707858f064a00020ecc24504c107260018d8b074600044c186ef036a084c0fc8e0f1ace22cc0e485db2921000e000807907d600040018d9f0062032c4c181b50b4a1cf46e88595080e4b243c987f903b208ac0fe8dd5104e195c96541fd8cb64e920ecc0031b3e032c39e8dd1080e0004018859525921e3c32885a507321bc437781b50f3e438400a85870b96173c38f8dd91ab6375c0fe82b31b010006065898300061bc437781b5000216946c58d9f18f6076439e8dd1080e209c6ea87fd0c82151a413c6f10dde17242c3892d0ce2377239ec0031b16260c45986731bb9076600180011b16032c4c186570cd222cc6e840018006000463d80cb0006367c6e6803d03b2356c78986039962018c78c4547884e32c20ecc0030196367c6e68b8d1ba2101c4c1832f066e07646c08211105107660018602800300040ec85470c772e34645454787b60e8c4c186ef036a589c2a386d50d9e389471e88b30392175ca48454787461bc427d834309e213a40da8dff1c0a16ac36486891c0d076630680018746032c4c186f10dde13a427b81b50c761cf40008daf1c26101c2e985870b5e385c1ed8dfb08fa11646fd84f109d215442a38c12800300046db83db036a1bbc37883a30ba6161c2d78daa80030f6c0da80012b6a16bc065840703b238cc12981b52b6a16bc6638e050196260c278833709d21544915854716422abc108818d1b2a051468f41d9836a0004ada85af09ee13a423e80cb080e260c034803d03b2118422c8ce92c7a0cbc19b88271b0e20a61c58385162107662ed8b1d24e6076436a88278422361a0ecc4f109ee0514ab740018196101c33286010746260c37886ef036a209c2e985870b5e00046b983db0daa358a000c1fb0b7a174c332858b0de2178c3f7926528fe00049fe81d8904f35bc33b81fb16451cf631d83a30de21bbc0da8c87191e174c2c385af19261b2436a8c972c2e320a31dc0cb104e31dc2038c870cb618ec300898306820cdc39e8677172a2c8c465825b1c3201bc9db8c3f2a0e325a413c0cb0cb618ec3008983007a01a441386771052101c78c88cb964618ec1a0833704be43245ca82470f3120a62c580690cb618ec1a083371e32097c65690c900b2355a413c0cb0cb618046d784071b5e18ec4c184e909ee19dc1ed8dfb104e16bc70b847d08b23052413c9830c760cdc0da95b5191a359c928824517291c7e2da85c90b96173c6ea8dd91ab617b434081b30e3d1fde100805303b11cf61208245219231ba301d3bf072a58422b1d2e92bb109860fc80532165032e0018dc71b16379c06580031b8e362c6f383a30de213ec1a184f109d206d42d78689187e57e20e4c6f10dda5682065cdf10d921b546fa96171bc5000e00181c90196379c1308df1042608440fd8c7f1b06357c9df92d484c3084c1088c7f072a360a065c00313061694b2285a5000609840e486f106821bbc19b84e909ee06d40658def0ac6161c2e78d5f04b609140fc81f718fe360c320839527be32d46f88ce5090a10b46fc4563800637ac0658def0bda) (ReplayFast.packedGroup 6 0x13c6f3405987be0002027c04f0006360cb0196010001013e00180012bda4274159804f0bb24b5c00095ed009e173c0018de6809f000c000804f07be379a027c04f000600046fa909d05661b246f8404f8002427415980012bda17442e585d70006371c6f88d5f1bce37bc2c688d68007000402c83e103b20004af6804f04f2176413e827904f61b0400081fd165e0ec400095ed04f217442eb81d90bbe000c84e8293116619ec71380ca852737442118e2084f70004af682790bb217442eb804f03b2016427884f7095e1aec13d8d531b0234c46c9427b8db657fcaf28e0284f3076402795e903b2579c027c1fd00b200042d884e909ee0e5402741fd83b2177c02c8001110657b42d883a10de21bbc27884f707ae4dbc1f081fd25ee17643358ba7095a09e459a8b2d167a09ec21184bd1b9109e627880010b6201641eb83e109ee57b40fe85d9095a220c0ec85df26de1bc41d086ef25ee2e9c335804b04f20a4c61d82cb1c0608446c983950ff638cc22e8cf48597000402c83d707c257b40fe85d903b209e42118dc90d9e3762149c4f109ee12b4108827b0846109c6c08dc91bb232c42478d0905c21dac7f6427b9baa38dc2458e0284f3076400085b126de07f437883a10dde4bdc33588830bbe2e9c61b41fd80024dbc0ec85df110607f43358ba71692000444181d90bbe4dbc0fe8ba70cd616c402c83d707c207ec13e8d5b1ac635bc1ca87fb084635cc1928cd483fb00049b7805907c20764001888303fa37fc6b186250cd607ec5a441fd89e200042d8805907ae0f8427b95ed0ba212b49b781d90006220c0fe827b04f24e6c3fd962c83fb13c400085b100b20f5c1f084f72bda1744256936f03b2000c44186ef0dda1a9c0fe427b89e200042d8805907ae0f8427b84ad26de076400188830dde1bb422e86a704f509f60fd82111aa509e66708cf119f609e466a427b9bae389471e8d7304f31894335848b03f62cf20fec6d51c4a18943358b35187607ec6bb8d5a83b30164001800107c6183202cc0010b62016413e87fb04f607f4b0480012bda16d46e68ce10b92173c0168dd503b2356a0fec27b000216c413e87fb213a0acc02c95ed0b6a220c11583a10de21bbc0da81fd1bae33842c6802d042619ac0e493151ab61fc497b87711baa09e4a8b814b048232c468482e1298507f60da80010b6256d413e961b000257b484e827b036a16c410984f1074213a437884fb06861a2413e82b300b2000c2da805303fa01f417b87f307a6585213ec059000257b42d883a10de213ec1a184f1066e13a419e81b504fa31ec6398d8b2b6a1a242e98c8718de0bc464b82cb15d509f602c80012bda09f42e785db1aa909f602c8001110608acaf6827d2c1237346c08d5b0b92083c02995dd1ba909f602c80030bbe38645c68001110608acaf68dd11b1e35ac2e9865900a626ec7104059877e0004af680590b9e0fbc13d80012bda01642ec86f107421bbc2d892f70b9e0a4c70c830104fa38dc3688d9284fb0c043358001084609f45968475142219da180c0030c190a4e00085b10ff64274159827b00b257b42e7829302ba33b2149c27b000257b402c85d90de20e8437785b125ee084cafa827d80aa000c321858d2c6509ee001863a80b30164001866b0cc62004000827b2bd9076e2a1871480b30004af6805904fa000c0ed827b8b9218320edc1db000607e413d427d86820cdc6378c870b92096c6478423048a17945cf405980b209f46378c8f03f634c213ec0030426076c13dcb8d2c71076e001827a80b3000c02c81db04f72e346b541db8002084caf685d1000607f40ed95d883fb00042d8802d171a002467886d10ff6363a0edc0012bda1744441822b0e5e1ccc32892c50ee207b423592ff04fa090418086b52c1e365a02cc0012bda174484e8c970da231cc159950680070004af685b1036a1804001827b03b6321c33281fd00b231ea0fecc8706820cdcada85d318de19dc647825b03f62bd202cc001110618041d085b12bda000c13d81db190e19942c58059011216d437683bf052631bc0fe81fb13aa17442f18241192e1fb42b2869118ce02ac667429384f6000c0ed8c870cca000430095ed0b620e8437886ef25ee176433b8c8f192e108c5968e1924b6541a02ccc870de20d04377833718c2016463785db25ee31ec33b8c8f04be0984b1241db84f60004af6849f03b61754320843d0cae0a4c6588dcd1ab6162c02c429383b60004320843d0cae57b42e885d504f616d41498425194e332c65d879900c2162c2f187ed0ca24b141f0939d196d0a4e00095ed03b617442ea88830c02127c13d909d074213c419b86ed067a13dc0da8641087a19f44e580ab012e4dbc91583e100fe573435784ad02821c6418982f083b7180413d81db0cee0a4c32082611392000444184f10156029c9b78a430d5e06ac6184293893e0a4c6ea449f87ae0002149c27b0c0219dc0ed80010b6213a427b83d707c237346e48293165a08446c083950ff6375c6708481064b1174613429380020f5c02584270c0509ee00080032bda16d46c585c90b9e19a41f181fc84c310942118cc283fb31ec6478c6f0bda108c12293cb1a65032e27884e92be5000e300800301960004af681fd1b16174c33b41fd800257b42f2807907dd032e00180790002220c11595ed0196)))) (q (q (ReplayFast.packedGroup 6 0x161405380a90c6e19e241fc88b049116160bd8585246e14f42c9853b064a0d7c0c480590cf60e4c1c883e527be0dd441f4249803a15dc941802301d201641d19223239641b47b68249226520fe00e802301d220fc469801d0aee4a0c42780590746226410292e6913315dc2c086bd00b2222c724484fab5600122c2c35f066e0e4202cc57d0aee39fc44c895f0b0a016438988b280b3248c44c895f0b0a14740bd892b246e23e43798911119e213c02c48cf9132257c19788cf00020d0473f8015004619bc11f863b017124ae44c895f125314f441349198a1a1114082949291f323e44b4490b86fa065a47cc89912be1a44413c9111245016602c88268b0b23e444c895f123239fc31d866f0c4a14649d185770afa1954905835b002a15bc0e885550a7619b42c283a30b02569c0758199121623bc0de88d2923708140f782071d2d246673f889912be23e4389857d0aee0054011865528ae02f2488c1a3115523e642687fd119f22644af857d0aee45dc32a48bba0de07e473d48af9176233c30588ae91e70e148ad487186ba21c244cc84d07420e8c73f88f30ce20f9c25c81af12461c3c4b48899126a251421985310eae23bc053889a91e7226449a88f3109a39fc0d789231132005401188f910fe02f4a8681a1115523e649a857d0ade215c05389690c6e23bc30591e891ef24d4479c43312890e361ad838c91cf06bc49148cba1b207ec84148b3864a1952450c58f006e081c966489b835621fa320c0d90c8122660d5884d015221fa44bc32b05c2096243ac875033a2282447c76f23d1222e48886b512ad21e6000823e90e3165ca13881290db00041a0832f047d058e0b18f7490d323cc30288f88acb0e941d0841d0ac9219e3d387de90cb06f40cc4279840e09e242fc51f09092176172839290b30c4c1c748578e1e2014429c39306ea41d418c484f8ade160435489730d4d20a621a83f31ddd200600090a28c8702a405386428ff3143c3f1c69724691e5e08a84848f2b14943fc4725886a5262340c70f0c465312321c633293d0e36189838c852b0d6c14a4599861255122b3d07f03f23a220d8c6ed02f614a491b40b780b206c405b429585060c4c15f41b18972145c290851f03610776141831306ea0bba0d8c015004607740d88295017906c643888790362215c3218869072f10cc3ab41dd925606ac43341b18d120a542b340b780b215dc1d18027003a00542c0811703ba3ed40d88397052a146405b84d3027e3dfc2cc835d07221af41ba8fe70926244409188988b3320040d4888a816f3f0c05b829507463ed42be85772a1a45dc3cc84230caa3f8205bc015004602da14ac689035606a4a86891a836307740138015022e0a5443685990d1221c40d7886506f256f40d88390852b009c00a8117052a16640d5863f0a4a1a4c4ad463f802a008c05e459987423ebc2be856f0a3614647e186371fb6101c3498930852b0e847d7857d0ade06ac4a3851b0a323f0c31b8929080e3f6a0eec2950b32005401180bd0a3206ac0ee45998afa15bc1d0886d10ae11840af8105227a21742cc8865035e21c428d851910f218dc433860b233d16662bb801d07420d6c905831310b2214c9e6885f03aa43f214ac295072f0e5c344856790e254340d78864872f146cade4295820621b40d4819d1232543444b41dd8206251a0d8c525002a008c1b580bc80b3016491b81b102f605f434484d5074237040bd817d004e005408b8cfd08c2225c0ce886c83630e846e0817b02fa0e9c2c9847d1c12116444b886d0342251a02cc0590dda1a4c4b440599052253c1d08dc30002354401b859907463774197833d0aee009c00e858103620a4415e84d100b21af43c787971c864b1439287e30386349470e814305c20f946bc81f3193506c648580011aa206c41d08dc30b320e8c6ee857d0aee0e5c013801d0b020a546cd84d100b21af43c787951c86194496285c30d021f8c2b38d2502860b841638d7900c2077469982410c7e195471d48298742370c1d3859308fa382c22c84cd128d209e1d283a71c7e390427f48038fb615223fcc3a50742535a2c9c7f90a3a164c2ab8713124606a443f47fd8ffa20060d195508ffb222c0d4884e8ff34c6445585570b261c4c0d189228d23146c37683a5074e1a423f4c7e9085a108c79447e9a21a109479647998352245a3b8c53b09591a460be86908edf25a43b7892d0c16239a3b7c6050c0e23723b5c20703de445239ec53b095d1cce1bc93da8e3f1bb438b46b786ba4c822cbc37725a507062cb81c08ca708b432946918a7a13fa344d5c92aa519660fb91068c8714c4434464186fe48aa31dc51929d9183621189448937126c2bb85810d79180e2a6854b246d17b61ad83908b270e841d183e70b1715dc2b785e88acb15944928439127d159621984371259158e40180e289ef13d486343ad80720eb2251c2db2849127e2f985f704bd11762b485730c6510f6082810113f50efe57f810313e90d0e2c885e2864b0d7c905430186be20ca165c5a70dfe4d3213ec5170aa109ee1c9838b06c21c5213cc20322a107f649d889b018a23da0ecc591040e317a02cc037280d013e28d8d908007012c000888f29f9000602780031bc60004af6909d03b2360c1598df10daa1b2c02c41d98da61b6c02ccdf50b96379a027c0590006) (q (ReplayFast.packedGroup 6 0x130c59841b1899212fc59d40b9802a10aa05bc01126bd01660d281ab13b9005600a884c804f03641bf927880470dfc86d401d8a7e190200ac023002a00742c983e500b219ec02c8593074e180c19b80eb24b2226431f4023803a15bc2c980b90a961c5c05c86910045005600a801d92be02e447340158172164c00a8691003a152c011c1b10ff900762bb85810b26134c00a86bd004e0074348813f0746016426a8293004602dc421944718360ae407680e91e1e222c9e6863f0b160e848a58ec902ae40d22c5c0b911e6213c45b43a1884645ec779815720cd00561d183a107d6164c26a8293002a15be2b785550a3a02de2c980b9016e1ff22b7c0b912510af627484f10aa900562b785810d4e164c05c8027002a008c2a683a70c060cf419780010e2e0af4339811b049218ec9b143a7817205f40bd87fc852702e42bb83a3003a0e8418e831b0b160fac1f4860d0ce603b4344870d0c760e9c0be80d90c0607a419782490da20a4c4a246d1865e0924000884f115e37aa1d3c63b017215bc00a87fd02f6029c30181cd0c7e0a4c0028deb18fe0814457429380b20e8c14983a7115e1b1c211820518f51b1e1028c8e8c7f02e431f89168d1302e400e801500461c643ca8367273e418426b80bd027203a410e837b1ded183605c831d06360e841d183e90c1a02e4413463f8346224a306c139016e257c26b8973113502de02c80b90ade0e8c2c084d50a7a1a4435385550a3a21fc3cc80b72442472421191f08b1715dc2b783a3074217a41f5457d86b206122b2c3132541051e1bb92508173213405c80a7028e226c4af4563899a152224dc37727e90e961d2908f041e3a121d2c203040a3ab21c7c71512a505ce6ce81f3041a449a064d0c10406081c0f790ec8173213405c814712be02a444d40b98ade00540b980b9039a001205cc57d0ade02e431983a50ac6032411688ee81930e842be856f017218cc0b9918f0b3a0e3c8ec805923c60e8c8d38057074a0fac1f380c90aca479438092370b16454c368849b0011162e1d28701071e15bc1b083a107460f9c00a858100464ee49b143a5817205cc0a387150749159636b86c922a600249df88d72215158e00a80230a8f527c05e43a58afa15bc319888e871f162c05cc015004602e405e40e184063a9a05cc015004602e40a3885706be05ec4af817301c20e3c1f284cd0afa15bc31b80590746468c8e791d10aca10b49b38f48871f05cc00a856f039a00140648577003a03b446995ab03d24f3498482618496128a0b9c14711ee257a070c0590afa15bc33d86770e1e18da064c14712be15f42b786ed01c205cc31b80c9099a37fa064c14712be05cc13086ed0c1a159406483a7045a2372130c57d0dda15bc31b8deb0c1a15942c280c911b905ce0a3895f02e60384197833709d20e941d0841d19ae19cc1c8417389d21bb42be856f0c6253b40b940e180b20e8c0708def1b8e098465a842d1289098607086ed0afa15bc27483a1074a0e3c20e86310a8e0e8c6e380591bde16fc1d08da300020014376857d0ade13a41d2841d0c62195c1ff832f0aee16040118563241619cc4508de681c31bb42be856f09d20e841d2838f083a18c402c8341065e13c419b8577003a1604011894504c2151c0708563032e096c957838a8a8f0e841d284e9083a02a431f426180b209842a3463f865e0cdc0a383910ce61a24278833707460e8491580eb07d50e3e00a8023071e02e2306c015004602e21c7c14712be05cc2be86ed0ade18dc1c78565019223742c2822d074f000427884e900b20e8c1d283a71a8e108c9d44585800208b400240c9800201641d183a1086600146f78da31b8e10b41168cb501d631fc1028055019115964a089250c16237a1c7c0590cee0e8c0008dd11c42350c6f5842307ca22fc1028c8a82e715f4376856f0c6e13a42b2876f1bd5051e02c857d0ade0e8c2c981470e261c442a6854b02e618c431d876f00ae48dc6e88e210c1a37aa0b9c17306ba01642c981470a96153438887130afa15bc013801d00460e3c300862f00a202cc91b83372bf61b1caef8cd124a20b842698142871f18ec03b8249246d05ce1ae8593028e1c44389857d0ade02ac31782490c0605f419a8173071509261a0887882e7051c1c387130e2215f42b78593015618bc02c83a3074205cc43692512646180ca9e8c5b07d505ce2c984d30b26051c00e80230a960e1c38987110afa15bc2a680ab0c5e029c1ae8577004e00542c086bd027e21d40b9888b06261e440e7940f05f105ce2bb85810d7a0074011805901d215f42b7862f001221a44a281730c7a38dc91b41478aee0e8c013801d0b020e9c0a384e304920d74a86839106ea1afc09e84b7107d09260a3851d0a3218fa0a3c5550a760e3c44580270b0a1a4400e81470aee160435e942d04910e3e2c98585009e0d841ba838f06261354aad46c7906220b22c2c6c70ed2161443f819d115520c60ce88309133151c1308def085a32d22a3c059074637542a38dc682e701641d195712ada05cc6f646c78b0a009c00e80150046155429d853d027e1b1c05e883f8aee160435e835d28ae0e441ba883e8d8f15f42b7863b0c6202ac4264585909a161405480a70afa15bc31988450ede05ec2bb858124da0cdc1ba92370a761b1c44580088b0b01642be856f10ae) (ReplayFast.packedGroup 6 0x674451853d0aa910760f88601002606e40dd8021068a13ac0bd84fd017a107445885710b061aa40bd860109fa13ac0098021017a107441581b7036a541449d48b18ae2004c0128583037606d41d881171c2122160dc81bb11620d6c4428344916321543cb8571036e004c0dc801b0b0606ec458834513261aa4075825911aa23646b88243198922d60098025022922c61c48571036e160c0da86a911b244c4a7f90e290ab23ac1c5835f06b606dc2c181b511a20324a3288ad252a27740de81b5061221544ce9092915b06d40db80c910d715e42b885e890b721dc0d5895890ab004c0128115035625a418581011f4d1e5e0f8879710aa0d6c42d886a90df27d4462486b8ae206dc2c181b50d52159c456822d21c5216e0db81b511b224ec1168e8d03f2420a42ac797072120ae012817b002604540da8cf71a9208b449e479783e206e40dd8797068a06d40db95032aa91e5e1c4835f06b618040db8583036a23440649465036a06dc2b38013004202f43cb863f8c7e24d23cbc013004a147c1d8841d09ea1e5a31fc69511fd07c6028924306b621ac42a838911620c2c2bf8571036e06d441588b50c7e07c22b3c95b0acd21561af835b0ae2160c35488c310b621544ce886f10a1230e472835b0ae2160c354835f036e004c0da8021119a155c26a84d313aa230c2b389c50179230e46181bd11d2316447048cd916a233452188ac9207036412c48e58b0615c41ad86a906be23941ad890313ea27544d0886e93eb06ac428486f836e06d443749a183562672481c1b7036a240c4b488c510df06f42b3486b80a2490c1af835b0ae2004c0128583036a26841c489f50d520f8c1f28557022a2754472848310d625a4462886f020206f47c7486b836a06ac428886b037a429a4eec9dd10b52396472885493eb0144921835b06be26841c489d513ea2aba472c1ab11c92abe47488ad0ae206dc00980250b061aa434a8115127a3e6c0fd8fd0941b41dc0fd90c493eb15c42c186a90026009408a89f5141a214446688c51487067408085150d2a22042158911117128360da81bd141a04040828161133a21bc43584d5219528360db81b51f0207ec7c549f5835621440de81b7036a232a4eec1ab120527561ad8908938b06740d5896912221a5445149bba1aa07ec83f49a1934222c61c988b10afe15c40db81b5019218fc84781ef21dd22c61c9857f0ae206dc0dc8583116a2334354869521e645d4318866f04b645e412288b0934306dc0da89a101920c2c45a49a1872615fc2b8863f0026009408a815f07ca05b47e3499f9c9a07bc727499d8d2a21da4c9c013004205ec05a4983837206ec1ae95a32b3e0d12482c9050d2a25824b4c9030d2a25624afc37912bd20ae0db81b51055257e1b0924292b708140f78e9c92af057c725495192a205840b5816d1ca125464a88ea902be39524a8c16902ba3e824a7c94f12a205440ae8f7492a3253c72a81491cd9253e0b0816b02aa392a4a5c16902a240520ebc35d002600840eb95a29293247c4a3c1a910f525161978188928315fc2b880b306d218bcad1483990ee181c42a482b83fe22d23e7c1770a721f3a238c47112a242aa0cfc839033e20aa3e7c3f30f9d24fe0bd86ed06da490a483c9070c0e241246cc8d90d2a23a249ec8d90202215249dc8b50d2a2332299c5330a7230ca49ac9070d2e252247fc69311fd24c61408f14925b10d4a29492b8b9a4ffa366c6cd22be1b2c8ba46cd8d9a1b4c8ff4929938a26744cf86051341249612f934110e909261a082490cde1d9a491c379098d245e373850d0f0d244629e88be92030dfc92c48f9844a4de247bc37f01b2064a479c37f11ad23be2d0877891cf0d7c28e88dd0311238e9158e231065237e227813109612376aef88cf118d193629e864c91af14f492c8015032d234e1b387068be30b8465c4239805e07cc02985f1280908ce11982390689230e46188e3037a2402467c08900820052460c51b0a7a0db40c494f524b2065c04480148e8f14ec3a348bf8a32155245bc04514220ef42d6870a88e717d404683fc802b00542394301802a0c02459c0151a9d22be00a95cc91570054ad2489b802a573a44cc0152b1d224e00a8d84911f0054688488b802a2c3209ac015026921fe00a8d0690f300546854875802a34ba066c015019921a600a8d3c906700544194767802a1d9a42bc0152a51191e00a8646909b0054a79461b802a186a41fc01529f51a8e00a86a29063005493e482d802a522222fc01508bd209e00a930e8b0f00542c34029802a00a23fed35311811e663cc8f55084a46d23ccc423084e3d023cac477253d1e46222876f8a1a524a380c42527b9033e06782f303c91b5e31c934b08fd1b4636886d716a218145ab46d78c16181c5df46d197822d643048bd28d8f00ec03280f102863e1c08d46918b3e18fa344c5cf1b6118fe339863080b30164aac8a0c8c77000410381fb1a5118360008207042631aa301c6ef0dda16b4afe4593840e07bc6b343438b760d0a2c2c5851bd5162e0f7820518dd160600086c71a8d15de6178bad0c7a312a2b7c0f524720c9c0c444c9802a0dec10e8283246635ec0c0943b0052266ca6e442b86b252aa1dfc0150132560a1d3c01501424ae21d1d2c31ca2052473343a186160c3c57e4293887a0efa0d8c1b11666))) (q (ReplayFast.packedGroup 6 0x3fc0ce893e929314742a8441f8dce0e641cf839d0a1a1a4c20f49478166522c2778973076232cc93d81fc928311a42ab493d8a72250a49cc6052ae5245e1cc839f0d261434968875e88d312e449c87bd0346245c49e83991242013c3478469240a03fc49fd1e710f924f626a894c922f134c26a893912aa14dc4a68177073e0e7448b89669273134c49e85390a6e24e249ec7c5097225541cf839b024a1252236c35b25f911a623484d908d91dae3b58a0c927708c40da493590ea066a3c3c39d073e1e1a30ac6150b0d247e28d870a921f01849ce939708f52426020951b022d241e29e8905826a065a2b7c17b0ade13fa47fc1f9040a420247dc48f09164042479c02901360452478c0d904b923ae808901d09164052428c2070385004e009885090d3004c43448cf8026233a474c01311e5235e00988d691bb004c46e48e38026238a473c01311cd132600984c8874f004c1d343bf80260efa00ac01300290c0600983009167004c45948af802622ba0ddc0130375226e009889a9133004c44c488b8026222a09ac013026921fe009887e90f3004c43c4875802621d2419c0131065191e009864691cb004caab484d8026213230dc0130c3520fe009883e8d47004c3514831802620c2416c0131059117e009845e8b0f004c2c34029802600a23b9c2330399017602e87728ac3158438348e18096220246fc1ef040e449246cc4e3032d23461028ea0803707e4746401391a2006c115801291ab07dc1018e7891a32344009826f123d233629e9356918b4344462911f03e63b92462c20d03ea3a62461d1ef084a3daa460d11d219e07cc771417382e63674841820121b122f669a84fe91770dfc2bf48b9a552566245ac67b0be619f23e1c4d30f8522c6033803d0b5e2002456c2eb05ce0d12343c2a50d0d22ae37f82ec914f0a24a6440df8af618ca047c06b011e037a451c2b5063122862d887fa811f038c0c8808e8f9f1b9c30287ce9113141c34a880b0f1922161b695a891030acc850487b88ee284243bc011001a050a435c2e105aa03f2434c17f1059215642a89db0352299242ac19d034627e213cc279000921461bd821d04b2077c376836b105a05fca6c45139f42052c7544233800208ca215c51308551fe608387f8909305f46d6443f800210fa41cc00126b920d600090a48e8f133c3a347fd8a7e237a31fc93f118115961ba8564838b16740e246238b424d320d8c33303611616000923a88e7104c23945798b4a52a22b8c61919410d060008d2886770004635428b800234fa124ce231a59082e1bd954a83af33046de41bb86ca22aa0dcc33b2b1106deaf693c2836b000410541b1868221a20d0c3751009067e145868c804b112c23f401391d6004c0da81b080270684475819f00260d741b489488027004c053884880272524009802511f6482c1bb82491071067e0d088eb128206dc2b8819f106a25040eb419f833e06ea0dbc941036e06e4193835d0b0a06ea0cfd525033d06ee4a388f083630dac31f81b0836b0dac31141a191d6212405381a11291067e0cf8947111106c60dc81bb10aa15fa0d0c35d2b46180402885790c4a212405388510e2619cc0d083790ffa21ac0d888bd117210cc46241a1836e06e40dd81b510ee0d141c380c9034121de0d881a090a32124053950d10a121ce1ba886f86320e4a435c1b70ffa0e443378def048a357a2bcc35d0af215c4424457f8dda54ea0ebc1b7028e075ca8e45718afe15c413b95a290ab2154468485b83de081c8934855864e15e4424857f0ae222b442a80a7015218cc830831c90ab15e44a44643917607bc1028e8e8af315e42b881b7036a190c46885e910aa0e1c06448558dda1ff64c1801a8c87190c3fe8851914e067443d4643909215fc2b886428c47188cad1483986ee260a415c37b05f11ff60be86ed12bd1e5e1b182ba8d5710943fe463fab3e568a2c2d51d04b5160e29e8196890707bc1039122883b143434984bd080509f6269855683fb09f428b91c283e30a04a8c4021898a1ad436f401b80360ddc47588fb04c6234200dc0210dda2594010801b0ae2160c37686a911d60cbc1c881f10e2a195c0fe8695121107f6376857f036e06d46a58d73045a3894abd869107fe106470b8dbb0b7a22820f8c021065e0e44475801b0ae20084376857f0e2618c40fe81f112c219a42c241fd8ae2160c37686a909e213a471286ab0c7d07c62b885830dda1aa40da8607120a08b46a5401b80420cbc1c581f106262344010890f11d615e42b885e9036e06e400d802504c6212447d825904b60364338813d114e048c69241f1804223440d8c1b7036a18ec2c98d3e804306dc00981b9037600840f88361127e0d1402889930c0202f4422811f083a4e7c4358483071603ac1898259003603ac028860109fa13cc27c817d036e0094ac583d707c204f42578797099a06c40fe956a8f2f06dc0da8d0f2aa9120e0be81b7036a540c0d0441d83e224fc0098021037206ec1b08345017a13ac02886010e1613f42b88583083a1ab20d0c85111020684462441d8762562a0f8c5710b0607c43cb8855110a10741ad835f07121aa445a848310560f942ab886f13ba06d40de8f8f02c2432a415c6010cfa3f944838101107221ca241c8b50c0218fc4158607120a19f41f183e5090520ae43b885b0a2e) (q (ReplayFast.packedGroup 6 0x173c1f541e783ce51f42e7867482973b64822814b1f85320e33391e898f70ed41f546fd8d721aec37e4c7798ca17a2637c2211a9931ae1ba872298d34c8c2cb82d518d11c0e38186171df931a61bb821d0afe31a4324871498d30ddc10e835d265a0d14325866f10d901de300807695931a5c56446fd85b21bf2633c157207131961e585cb09653186271938e98bf019c04146598cb2453a62dc3ef07d2168c9654c3fa2a207ec8744c3b86f204e418c838a986315b49274c158d2a159a57dc30506162bea226c03f007611fa0cfc44d033d304e99284ae914f04cc453419f8d72067a36bc6d709012eee2848503149d2e565ca820f1775303e377861910d92f06aed8eb51782459a2e2c5690b892fee5e991d90cc2478a5e9c65d0cce476a3b0c17f0ec12f060b28faa916b19ec45a8654977f28441f8460d8c1a321a5ddc1f71d252ede0fb8ea0941b1394586943709591f962238a0c8dfb35fc2c3429b85361bf2396c72d0fc92e9e1f3803f07dd2e7e2f2867a9393139464c49c384d226a2292c525113126ae34a8bc89177087445d497182fe4afa2aec55d12e204044d549c1938210dc21989c29383272421c89c0972b3a9c0fc90e896b30da40c44b578c2e2d469798884967717e4048c09107f92cb6187830516592cc609d813300512cb61858bb696472fec5dd869317712c1e1828b06961b1394952462b85060be230cc62b0c32161a57ec5070a06273257bc96d213a0fb2233c69308cd24d61bf893495eb459c80f81591d692bae226868c955f007c2278efc92c3026c4b04a658c521ab2521c2890afd28361b484e5089e0624056811a93eb0ff42bd85730d7d209e1998e23104d277629f837f2456065c098887493ab2754ac84985834a26124edc9c70866272a4eac53f134227541bf922b032e036c056884c93ab271429f83791ad127160d789be83e30bf40f8446988d2315a468c8d1210526860d58974933b0dd4a8440df8ada037a4c9c4a30e46191c12d49838032003408d4969803e03cc9b54967899a31224b2c6470cf120ae0f0882a92c70ec426a83e88c7f0dfc31f48a9915209624b0c0ad0051257e34b810518c9257631486170b0d256e1bb89598e2a49b24aac56d2135253673294489287178418486e28e471bbc9514047808e073a231c51d08c50e661cc8722926f0ddc1ae821d26fa204a499c35b241524961bf817d0c4a0d8c10e8c7919be21b405886471af62492497c0af263a027409a8408924f1334490c30b1111247626586931eca4d92489d4c303ca01c4a18490d86fa241c044925891fb233ca2346818a521a02476d0750725236e28c876885cf0b9c454c0f700e2050a452c71306492276388942a87330e640d5892e912b179c33e4891844604d2446c3132709107e232922a8733107c1cc895c908f0de429f88470e65221e2479188833714fc426819a90cf219c2f4487d813a02bc01448678b42167c4424399899a0e6241dc045263d20be29f819588ca20ec0ca4399883e25741cc882f10f9212e29f873306f2511c423c8cf032d210629484470d4a044c963483b812a21321ccc39912a90e5e2988396905f0694454884b0a7e190447e88031242029c13288ec900714fc1bc81971c4604c41d34495889e04c4084941e88ef10dc2a444698f4a200a232c0d501a200a2204c37f10ea064a1cfc39b06fa064c1cec12f074d0e6e06a94e2873321f41cf892f08ca0e640d7892087330d7c092812107320624291889d11290e66092852f07320e74020846901520e6c4468505112210242a4439b82420104094943107360c044a64469824204940948469286220ba204c867081111a61cd830110810e6e090801900de01b4031839b02360774486439b82a20e641cd8eb708ee3b121cfc465125e21f40d2839b073e14bc24a92610fba1f1440c87a5035e20ec4a1893329ea511c1b6852907360e7c29784950f8a1e94244841f07320e74282840d0c021c2c98f92ab1b523694234483b87320e7441d88a5105e141c05480a7111a221c305840c9077211c48e883b014e236ca4e80a91225211e29788470a92256442080a9124e10cc49b48478a0a141c42349598a4650cc1af8379263a122442583a701aa064ca71894788ae03b24a1c0a91095238e1af837911c525061b68529116d236609a8456913b0de446c94329123107c44e84331121119620f895d07320e7c1cd852f0a0621f442580a91266250c21985490fb21f6c3d787bd092a0524232493f83aa0b42497c41f12b910563888414908f24bc05488468aa7146c388855288d30e7c1cd8468922f1a94164446386d2026c0c480ad11d1107e4258463083e06a443e80a704e623b23c3c4d30f864d142ab441f883e24fc29e86af08c6259c4a684cb122d107e20f88a9119a258a234c7870f8a1252231c9410996256434984690a1e0e641cf894708c52566490893f1246259a4a3c7bf103a4d92234c4691241250649f853d0d5e253249fc41f115111a620f8469115124f638995088f9f14f428e855488d3239c43e441f8346107c23489210f131c442ab441f9282259c49e846902ee0e7c3c4893f0e2625644b18943083e25344a389330a2210d43e74959833a21f249fc1a31241218e28e87c28f13067449f86e702ee0e7c1ce81a310c620ec05380a911b6244c2888788927f) (ReplayFast.packedGroup 6 0x10e42a487d90f561dec49b8a290252030c4208984818729141f98a5d1432099c31e8a13125a10bc1ae80c307820e2c17d8a290d6a09ac06382d0926f05f44ea8937143127561358a04926f190447b84f1126e261666b8a129263076c4c2484186f20874505452383b6148c4208c0312622fcc26194e90a0a10cc2a487db0fba1e9439389d517ba29c4010cc570c022214347802094e330341cb8cac93ab029c5b48397181a1bb40ddd4f50376025409a88f6926306942918aac9083148c402c1ab146d148e4ea835f034a076c29180a727f24c2417d839d100a210467d8adb15462a1c5308aca90830e749fc80a7034a389c9ad8841153229c454281bd157e0012420c0a709863394543439d81b2190447b84e3073a20be4a39432900b4fe405381a514fe2b3c26683971571148e0d28505105e14bc261852325be029c4028841176a30e45f6843302521ad41b785490fb21dec3d78931292e2f5c4b98c4690830de49fa82fb014e130c420897314ee10cc1cb831f16ed29de5f18c2916e6298635a955e90830de468448059c4e0e6c6838805176a2e141318b4a900b130c297850519fa20843d4854908662f1448c8c288a47130c0d285050a8620143608141154604a435a8305209e41b426b870f0a462b6a402c4c30a5e06941ba880515b6029c713850514c215243ab87db10322102530c0a708663314545482f95a24b7c053882e9417036498288f693ab06940d581db13aa4fe450584c319aa07c466e4a0b93ce294c0f884cd14820e5c50549d5835614144c2852f0986335496f8379143233745228a5f06ba10cc1c5854905f61f643ed877b1032532c5128e271452281409486b5127d26160d58a54873b0e6c1ce497fa9ea4cbca23460f80ca03b20ddc095288e0db4294817b06fa0e6c1d38831037625a43078b50905f2dec617882f189925e60948125154507c647b864109e203641bf817d0b2e49e449b80710c924f320edc1db03e1158e3048c0883b7076c2b189dd12f227544d094f519e125e60ed853f0c82158a4adca830c162b5a0edcced03b626140d289d512f2182421c95b90a0a13342a487db0f4a315c4bf4841950a1e3453b472d86f64bf235dc649173d14b60f1825c83b706bc0ed8ca882230444085846981a6035c01443a186220e820edc56306ee33549fa8ce9034a256c26681db2b2a18042828ccb08722b04298846883b706942b18cd519d2029c0ed895b0d761334a2394f506ee0d7c0bd811b01e64cb429486ed02f61414557852d199610e42a487db0f4a2b0462b8609150d1aee1bb93f510820c620edc563014e0ddc9fa82fb24da389c0ed944701fe1aec26687291836089429486ed02f61414557852d0e5a10e42a487db0fba1dd43d2872714fa315c3008609110a298434794be94fb2a4455b8a69298e29f2396ca97157a2a0c5378ac7069e10cc0de94a70d2e1cb414f46bb8d76158a685c3771a130c649fa495b8a86158c66a8ce912b51aee1bb8d0703be04ec06b825904ba0ce411282f90d76192a674c56319aa4fe40d280a719d1341e1af8d03a63a0e9a67ed49d0f1a2d6a67dc37727ea25cc18c4cd784e228125c3ce27144925c607680390179238e7b2878c905f13341cb45638ac607c641781ab034a28fc55a89c71096065429f813918462f0c4718bdf03e2305a2b1c82f0ac606ac0d28a19151e26a442581950a7e04e45da8b8711c62e2c0f88ba48fbf25c40144563905e158c3ef884b1006275467847df99ae56442b181a515b2029c1338a868e53511c376835f02f60dd423687611835158e66b882f035606944f787330182291452e85310c7a24b439487df148a10cc29885050ac533de38a950c99eb06ac50c4cd7905e335c96f8ced905e335c387839319aa41d46634ce1834a27ba66bc82f19c2335c676880319e313344ec89a3072e272a676c1a519ae33a654384cd15b633961cb8ac08a47148c4b99433153603fca404abf88662afa662ccc504c629a2670ccd70356133466eca5f148a0e5c5094cd987120d1266bccd7014e275266bc82f13aa33541bc853f1c46065c098882c99ab0694ae34cd1834a06ac09c89ee999f182490e4ccd8c163152665c84b15b1331e439926c998b069453e4cc3976a52745a74cb7996e091c1228f28997732ec1fe41f7a21207dc8a84cbf8c0a18245424c13982612b2351c6a31a4d32ee2fe8344996f44341218f4a8ee716ac3b94c999932369a5e9c66917a52bee1888afa90a31644428446d86ea11b2483c37d120d246625f8918868708341a14cab90da32aa010c305004113261b184c8905f06bc5f7882f08662fca65ac21f04420ff2658cf4f0486444a5dcc103177120be0d7882e832b14fc24a80a1032932a60d28aac905f20bc0d281ab137e2ab42a18ca9146d20be4df882f17de06ac5f984cd146e30342988757195b029c5b4482f937e06940d58aad146e14fc376949f0a5253d4239856f105d32a629f817b0e324ca4294836d288e53d44178109263a15bc557847316a1329e5c186051709089e1fd822687770eec2d94ca3ab1a265a03bc07700a132864d48987018a272a637cc6f0ca9326e3e891f8976f2edc87b81f91d692ede1078bb699334324a0a82e10965325eae58004992700fc1de4c8f842607e48934c8d8426081486c4c0f843a078460784a28ceb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178418146e18bce3502181c6b5060624fc40886e0961f0c0ca414afd8d6a26d2425c1ab10962afc0108af3940a02ac1318a12957f02a40104ab5804202a451b484b835606bc4df8ab512ea008408f854312e6212c26684d710fe2744073899b0d82272c4da89d70c7a1ad49014ab78c7a2fca55acab7137d076e55a81da93370de4189899b29c52ade0108ab7016625d255bc021156e2ad44ba4ab7804227442618ab712ea149ca1980ff1346276457e89cf06ae119c9679374956f25cc4ba4ab58a4e211ca194aa389f6340254bc6b517d92a461358996950b510c08680f927792a065bd86b516b929c660c86b517bd298606a83be8fa730e431e8c548e370d9c352871b0fa51df6020935884330a041b782190ef90dce1b9945e943b50fc34c810724a927062b593d6920b0df4482495d865250e24a3cead02ba3e9245dc06b2536069a387c073027d1a865408a1d15290a9e007957e8343020403f8028802706841b586ed0026251c0be86a1043a008c06c837f1176337c12c8d7b014620b42ea807112ba24d415384e32b651a864a3870f25be1a82387cbb1180e09a45a240cf819e0bba0ddc5d10b0d004e0d081bb0e1e4fe44a3821d02fa008c06c88bb11ee49340099468928f0684053954c8e1f06ec38781a1014e251a387cbd10e1e06840dd80a706d630ecaa6470f8e1e068405380e70d82314452c8be918922984080941b02523f7c833887726b11c3e0d081bb06ea1a8438795088d4331445d8826b168918a631486a1110906ee60381bb138123b622293eb212d14a62b4924b1a0906ee05381a194e2068408f8c07015227020d0c1a1037629c438788ed128d06ee6038a85035206845388a590a5206ec0ca8973288e20ec5f486c11892506c26b894102121314094904f1b9601cc1f4472981a653ba0d0ca7103421ca44a3d2df2a99068660389c117020684a2394f5150a2a444ee80d9128e23da548ca9104de2d12542ca85180d2a465c882631629068653881a1180e270453881bb15092a2e137826515e52a160d18ad494ff0df41cd8a43032529c65388c5094fb29f40b481531ce129f67578151203529de18982832b3617a4a9e85cb0ac929c65388b8094db29b40ce89fe94e309c45a24a619bca2ec2521c12f077d259e2628966947308949294a1d837a29b24edc345049a0be2292c6270a4927060d48a58930b4f5417c497b86da14a40e54709a12e1c24aae495f83d20be23c0c6b5060604ac84b8781127d1fe68ce94670ff124dea7392a692631ebca46492d8a361c442aa4921811203a2233c44508cd22264448816912314f435748898a6a53523c5c78b0de921c618494a290b31c4ca8648438a2e1202420d47d0cf5186e34e861a9077320408483a6906f0a0c16147db8e2250b2153c2a728911f661b586290b421c2a396c31d0e5a0c6a3dec21d06f6290a3d5d52307e11ea643893228eaf1ad444445238a4628740828a388a4704040818bbc804300844e381ab147e148c61080a716da09c459347398a421a9493845238042148c0d781a517de4b7c55a47298e1e331a0ddc6ed014e06ea291c1af0a4600840ed8c1917de308c1af8729178606944b98ab5138e305c1bc80a71c4e0e2c5b68bdf05f62982394c1db0042306426185231232305c49081a50d6a2ad44e3839f17bd1a061ad88588a4700840d58a3e89bb010488b44978252049454e439f87360e7c068883310620ca405083a7026a51ca21cc22312e1102e34c953e87832a341398a74859b0c4c166438f825204944bd431f84461cb2010c1af0041030e4488c9e8043008406189be85af1d8408d40c38042030c4eb831f134618244e081db13a214bc26185050a921f6c3d282d681870c7c4d181db13422744261852f034a030c4ec89db0ead0c7e0ed89a113a2130c29785050a860c7c4e085490fb20e3c4d78973139e135c22289cb07e637846ef87cc871f274429784c30a0a27042a487db1032275c3c6830b13b20e3c4cb431f83b626844e885050d0227641e089af12e6273c4ed831e8783130c297878d10421ea44ed8548872f1ad4587438f8fba1c9c3ed87a509861784371868f110a180416bcc571395030e294835f19ce022cad793b3106e511c37681db13a205ec2a1870f10864aac0618379286238e41a282d71981030e38784c3027e0684828812912f500860ed852301860084a748c031816130c5f98505087215243ed87a5014e2da43048c568043076c1e08729014e1ce429784c30a0a0e5c21c85490fba1c9c3ed87a50fb21ebc1c780210c12315c2058be309ba10ce09486b5092d00865b9802116b90e3e2a1838e872f130c297850517d630dc5c18433072e152462a87db0fba1e9439380208e73029c1bc835f189630bc5bd86090f56036432088f72612138ca19929908ae01c40398c5711e209643d385fb2496207c3258633293a172439c8c4c8e53029c1cd842f1a0e1eac29784c30f7a1ca428284390a921f6c40c8cc304ce09ac57447bd898614bc68380a70a0a30dc5c18c4508660e5c222854918aa1f6ca2387bd012a222c4af8bd48f57312c5bd826717590f0605383c1034a1dee543827114e51ce6442959510761ce41f64729a88e1ca404a82290fd6222c5a8442f81b20e7a1e0c1a515b1030e2918cd512622014261852f031614141bc81ab14ba) (ReplayFast.packedGroup 6 0x30e0d281bf03962afc01080b3018626bc14c80210a4e50cc07f8abf03b627440cd89cf125e2bf449341bf8396069414c8021013a149ca198abf109624fc41881bf06f2351405781db11b202cc10c86f319660ec430883eb0d22254a14ccabf2b21086655f8021016626a44d1826713ad072e55f89be837f01bc0399430834b06940df854500422afc08f8a36837f28340d2c1bf111a2afc52a8a5d034a571c00e8a19157e27520dfc1bf0a8a06fc24a84c1157e28dc52e836109862914283821906de2eec0e583192611086655f8a5d0fba1c9c26186b5161e28120dfc52f092a13044ec897513ae511c07f8021098604a4059809d0186268c4d7834f13962bf425d830b0502140c4e7836f1062136426d804d086608643e287cb0f5e1dd43a68783100e0a640b882d1161e55840df8dfc8a07130c3ee8727161e265a24aca29092a10245064495945212542818021157e2eec0d295c7148a13340e545038a06141440789bf13ae271c50e89ce9453223455f8cd114a922364ba89bf13a2076cac844c1936a2afc5144495892a13042a2cabf14bd13060108abf14ba130c50283110bc229141b787dd0e4e1b8c34782c904e2284a24ac9d912ea26fc24a84c1135e223442544c18982511c07f89d70a8a273c0108a1d834a261c4978a91135128364df8b7713b124be1af892e927f0de42939433015e24fa503cb490c7a2cba25dc6b5292e1f2425d49f381ea046a284c50914a927c6032813e92bb3fa40fd8ff4923310dc5dc48058d6a2f7228fc1f920e510de0808105145d072e0d781ab14be008428f8805086e06ac4258a3706c202ac0e5800508ee284a402c40903562972283c0210156030a266c0d914fd102601084090156030c0548b5c88132afc0d295c7035620140108409099a036453f8a28899b20140d58409099a24642618a29149e00841d880ab139a0de41a9850714fe034405280eb077e04d4144844b032e03f42788c610c02184437d88c1103a1c9c1858695124e1b8c35885df12ba43241f54805835600844f880a9100927c60d581af1569273606a860f286110ce262843286a30d4450e400786f6001a4e2d5c314d9266e1ad8a7688cf143423349938a1e3ba244ac61d1129263e055935a8817143420546a38aea1a8a3dec17f0f79212e148884a8e071bb4381498186f6264a37ec2df0df925a62718a0c919705fc55748c182fe25a22b0c6ef0ac122a650c863d1489201608f8a5e8d9b1b3400447ab8f5617a41f84791865648022a2c5030a5e15123abcbef151d118689b916308c23e8238dc8cf01d91a0634a8c468baf1a5434b8c468ac754cc2d386a88a93182c2b14531840e081476744df8c0e308a23bca25037a28121e0cb9f07810dbe298847685ff175c9ff42cfa086475424691ac84330dbc140852f05fe130435a8219059e137c9fd45458a92504c3f144bb8d2e12ea296c30928a1102626084088a131ad451444bb85fe54d2204c2ff0ead066e25d879081bb0374503826f13e50376132826913e1030e0618503004203740cd8973015206944c0419b8042335406ec19b12e62684148884b08120d6c0cd89730186142428385431c4e297c06c88f7003a25cc1bf817d0d4a03740768a851b9510260cd8973018614242838409035e28d2204c19b0a861c6a0cdc0c30a8a140c283850117760d940548189138a273443f829110960424057840900e2266c0cd8dcb0152150c29284d71a32561c4c740c38186271401080c3015213360d78804890b06c42ff439d87fa35720c9c197195a064a061c29110962fb4061801d073a0a4442580c317da007471388f706ee0364454887719820d6c984817d0a5a4b7c076845712e213340d582fb142628a452f8a550d6a202c347869305861214527452d8356284c0ebca0504e2297206ec8a910ee330426b86a5273e1dcc161810d2532232cadf40c397da0a4442583770a8626844b981db2732030c9fc9385099a135c340802110fe149c06e852d286633bc1588cd6818726845f681db0522212c9cc89730a86133426b80c30e2a38e4771802102ba054443f8fcb20a201c415888c1132d030e4b9835b03b6150c26b84cd0522212c9cc86ed288e53d408484090186050c0eb80710a4a346466bd587132d332e04c88ca9017202cae2468186ee0c4c6658680954713f45514ca7994e2db2665d3850e310c7e0c0831e858b036407642b7856e0b12663c211041e3b3a662c27304e22632465c1a101da035c1df45258ad215ac292464ba44a192a242d4cf0909216e42d88ca9987181439244f787620f9a242c51f05420ac43b9888309ee12120c9d34f032532b60228c609953485c8df849320b532366468e30991f323c71649658d7620fc44a896498af40e424991a28a5b19242964c3ba32e124c81248a9867222a2609c9d7181309c44d1449593ae10dc4e5419b86fe12540578875013a066a425c84b17d925ae095896a818b03143844bed834a00840d58bed2b21058e0b18e6c97df2b0431e8ad897db02a44f74bdf8d8a304a5dec6550b9219f25cfcb9f04da09945414b9f9556099c53c4b77823e00825b4c7150bd9212e4258b69004202a467a4b69909626a25a8c57528f1212e4258b5d157e2d425aec1ab14492d4642589ae927f4cbc4c18e1e91b323646e9943090230324792958c8607)) (q (ReplayFast.packedGroup 6 0x39c51d8a81060604bc0d08aa114e229ea550ca61118d29c631e86570c6a137c8f18eeb086a05a460b8b27147e308c5388b6c950328ec8bb865701ce224446380d112460bf4aef8a1902621f0c26981a10a3218d453d863d09be47f40b58eea94f730a45978b73148a30e41888a7186aa4dea181ca3b22ee195c07388912bbe04844918a19060624445384303947645dc32b80e71122577c090892314320c0c538ca7b0c7a195c31a86c109be478c004843514e129ee61484cb14f50c0e46395df01aa050c8bb865701ce048450c853d0a321d3425c8a810c7a0c0c2bb4a8181ee1b041bc8aa124722a8c1ad838915f62a048bd4aa18d8238dc540c267150128f602294e49477195c51d80ab147929ee6178303965e0c0c5f14a3d82fa0de41ae95df118e03541c587c3173635fc29e950d112203441fe882d11ba04bc91c8319000221b445582c29477231c85d950d0a9a1464274837906ba0e2c44888c701aa577c8bb817d105a028c46e80f7026204bc1a294e506321fac11895bb194928664488a7b147a28ec17e91770206286253dd177174928f651d82fd22ee286451e83590a1a49249b24a3d9476248c8bb8bb4947728ec0d491771432029c1398b4e947745dc5c944038d2614342014a0fa3a24acc8ea4a0984e227aa4adc1670ec5255e65984ef0d5d24a63c184fe82cf15a4983416587464b0c4ab416382ca058c0b781671c950596733901502ca3dba325d2870c95137e65389290c12137a494cccd184123d650486071479200e65f8a7b0c0e2aca3fbc95b156116265078ccf14750cb64948845018504560928129154101de0bf832d02f605f41bb807708d2035c075802b0716010402292bd027e0454913831305c2200c14984eb29e104560288ce319b619a45a04077865a0ddc1c580510c020cfc19688f500ee08fc85d925b017201ac036811505624af208ac0b100a2180419f832d047e05fc0bd84f90482533484e81cf022a200c42f8589052601446698ceb0fee318a47ac0510c0223d2401d5031006003405c4b098172239a533cb09163a1c2453348e7867e0cb40288601047e23d2401d50312da55a464281fb18d90c0619e800105750bf6473830101850a0617e82810d325062180c80306012abe3498aae961f1b04759495f8432125460a84448603239c18080c2928f3b4c0a8903e905f251c0b4815f1cb10c064af882f060250c2417c30121ae138c4174301814e036406a830111ce135c4b38b0e92bf0e6c217837901420e9c0538095026a2d3414482290af615cc35e895e961f341c05488e703961b048ea80a1074e02545a687eb045241c4004856b0ae6480c1de928324e6465c88d91b7080e108c5874b4d86f20d7c0bd8b4d21ae065c07b8015068a13a4a194b4d86f20d7c27184f10ec250ca5a2c35d1b112bfe212843a93db0d8c051888e83ab27b40ea8afe96872f4c5fd86630cd6481a524d07903f23a0a2fec6ed06ce327c1be853d02fa146c2bd85730bee17f435e95b3273e13fc41284530c5600640f440c589a6302c6228c371246031444ec19d15b103164918ad914ba312c44e837706ea2ecc0628bea804300845244a8b80422a2a009c02100251aae01086aa96830084abe4b3780422f32599c021179d1cee010873a965700845b5430d80420c32590c0211e2d2c5601090ae961f0084a3b4b0380422d3221dc02108752c060108c4e8887008422144418042110257fc02117b52b160108ac495e700845fb4ae38042310256ac02117fd2b4e0108c4893d300844f44a9580422a52564c02115a52afe0108c04957700845aa4ab580422f1a557c02116fd2a9e0108b6e953300845be4a9180422dd2547c02116012a160108ae294ef008458a4a6d80422d0a510c021144129660108b3293ff00844ff4a5780422c8251ac021168128a60108b2a943b00845d74a0d80422e724f6c021172127ae0108a5693ab008455d49d3804231424dec021183d26867e28f9903ea3e224a9c07300ca0faa49fd15d03ea43aa497c207040a321a3fbc6670fed249e1f7884b07d523660d4819d154e2a9421a8aaa911b28cc0d189ea909713549b7480f937e068c4c348078e2e479c38a47dd811203aca8747d7981a068c0d489ec8fa3134c29d948a8f97191c3e4c1b104bd1f1635a84bd292e1f2458747af8b3e0eba3c1c6ef0de2161a3bac26b04d226f23b7c5a50bd10726018858f03911d7e28e8c8086a313641a8474d8a324c62206c515293a182c1f9881f10421e9c395840d245a0612350c06f28c115160108a588a870ec465986ff08f914be0108b5516fe50fc5ba4507a09a06347ab45058a0a2a4c3498a988a0b1a5456445038a06326c3e8916d0da64852281c68f0fae1f448fd86d922dd136e3048aa489b3008435044c389862cdc34a8afe89871a4c34b8b02898319cca5b44bba0aa06347ae4299897a0a6493544958042314a222c021168910ce0108ad4881300845c0436f897a0a643af42d1897a0a669678466843300845e841db80422fa206fc0df08a5072e010941c837f181c3028b5e835f111425e876e835700845d841a5804230ca0cdc021180d030e4e98021835e06ac0d280c3033600844d08ce1003a06fc2048a54837f036447b83770de6150c38a827b24160cac01182590baa4aba010c9a100422bcc50c419b946e) (q (ReplayFast.packedGroup 6 0x4ea214c0c10bce03b41ed83e10b6619bc0c684d913aa42c421690dc83af18e4599896709ae04ee0c684d9219504ce01186f31c4e21c40eb80c10a8a04cc09d86cd1a0e2ccc31c896709ae413209dc0a71c4e4d6c170825d0ce203b4032946b1a0e2ccc31c896709ae1dac7e48a8f020a2962099c429027604cc1d344298046029c713935b015205ec06083890de60dec36689851a0e078416a8b330c72347c7fd8aeb13b61f2c8328a6d150a28a452b8429084e534a536c2070bce415a4bbc86918d121c6217854483af075c01146cd8046389ca5980d71309158e3798219088a10244de8695037a182c7fd85631fed075e17d8e270a8a029c05484330432111420489bd0d2a14cc1a981bd0c1614444bb829b102e0c84a43402386f64fd41c988130046284c2a2871303ad008e984836107262b840118347892a1c4c62a402395c229b4366930906564804060837b06520bcc0908023068e0e4c4098ae708661a5491e8817103a48a43bb8b25064221c2592c533031d21c6222887108112b9e3898c3716922e0c56c81bd061214e434a923d102e207491487772936063a572cb2f04e22dca570c6cd10264c241958023033a1dea54acb8504e22d2a536ce270d9a4c241958023146b067454d46cd8d9a0e4a4e2c203040e44e23becaeb051a04fa366c37b27ea389c984832906c20d7417882f303c2095436680990efa28d44e249ff93fe2a5251ad35b14fe03b401c8b310332136402c81bd13ff067451049c594fe2712432ca3510ca27123bec7130a3203b4926924b0e86192c35483e10a051b36713930906ba4d6c1b08bcd0d9a1c4c3be89ff0e862f1a4ffd30906c20d74366871309bd20a641489ff15ce2c924ffc6070c0a2b82414cc2115ca182c5a3477d96920dec9fa8a05164e2d2c4148b2e8d9b0dec984836127ea1df43668a6d13fe295c51a882914511b36713930906ba4d6c1b0877d16562f341d28bd127c20f943664bd1a6b62cac5e3477da6120d841ae8bcd1c4e0dec19482f104aa4d6c338877d088a2f1e1889169040e423a3becbc701da389c9ad827906221df484a8f11211a2c5484386cf07b64bba3bece2706f64fd417983110efa08b41038a13157604047d14bcf86f651ba5e6c66f0c692f1e5368a850c16295a4c2c37b13092eee9f28442977317cc69b8654976b1734a6f4bb382ba05447bf49199cc2052473b4437923210dc50d4b1d97aa040458e4bb1835226fa5d7c9ad1fc92db631c81190aba26b47d34aff95fe2db47f581591cf52db60ad816f1cc52bfe7f9908b02ae3a02532ca65205a45040ab8ec494cb299480881591d4929960ad816f1cd1158638392670ac22992147c4cf0e8e0a3ca2a4abf82062ad2313c6e709291856313861495432a842048abf014e28b2550c22b10ca2a8255fc86503352a06009849490cb004c24a8abf0cae2a0406c801d15fe086411580ed26b6219422248298a2a20a213dc0d904f623da57fc6570812004c67b4abf8cae1bcc38a950d0812099c0d54aa5a0263a9c0ac914e94ef109484c8afe9467001476d95491d2528b60d485448fa71f4c5da4a15957e30824f2c50503462c8a446cb6d0352178444649e394ee27944f14759834606745198a31142a28b4092875893cb06a455248d991b222344f2843513c6068c5154aa39546302a5d2c855172e2e9473881551dbd2e960a8816b1fe607cc1069007208e168ca9e4b9d97262e5e3ab81a3154628ca5c9cb9302da054c8254b93a2c2055480d45b78b6e03cca21959293431204a36891e927f1394861468b8d1605840af893f21151a2e4d0816d0d152e4618e8b7e97032dac5ba4b07861e2c1a5bfc3a1074520de1b1883696fb0b0c141831a83eb07d4aba48fb91f6452a5bcc48b091a41625bbc4752b752dd651b8b6f833a2ab25b6c5e114652dae0d181a913dd2d7e1cb8b3e94672d7c5194b69911a2d7e0d4819d15552d7654e89df8352277a5aac19d144d29de0d18a76969f06a428442bb86360aea53bc19d145507d60b0816b1c9e395c0fa8e4c927329dc0d489fe90531814414893895f74324ae983ee957f2e5c31e8c1095472adc5c947b988ca4f8a273c4e70f71292e27393f6915b22b4a564a1d969a28ca233c19d14ba067452581a308ce2a8c4eb835b2416287459e8ba9014e098c5bc4a1d833a292c0d184671546275c1ad920b143a14744e94a1d814e525451a8a1d04c62a62551ca33157e300428e9494949706744eb8467154629744318c4a8f7f292c3498a5a88cf275c0d1819d18422bec5518c0b08ce29744b98c4488cf1c4425f8c5514ba479c05380ff08ce1efc40e949d17052bee4eb81a3033a2d546228b4f15f62d542ab80c518a92d564b98a5c969f308428886e70a6e068c0ce8177169e28cc55f875f01fe2fc41f9869309c12d3e610838d17d61444373853702ee23b41f98c369603068c56c81a916012d3658081a315b12c765ea810514952c064eb89d322ee29745d980a704ca2e0a57dc01316012ace223844f02352ac6388838c91a7146c469489791ee03641bc801304f71c5413d889707212a8e009871495431024139819a95030dfc0098b6894f718f45f14805900a300a538c557268a154251dc66b23d527d633491ec90df17b443744a7894e27d427f43039122231c068892305fa577c50c91770cae) (ReplayFast.packedGroup 6 0x1a5413d87130266155c25c94af140909ee0c280cd064645dc112c89d14b904ee1058e27030a03349ad802305ca0c8c1bb84c7169606f462a871304f63ffc08c81491f2104ce713818526b6008c1718713044903360668323030a0ddc263917702750336191820b030a45dc01186b106a61a5406681330a5a202440c923d192a28fa099ca05033a29ca066c657030a0ddc2638023019a204c3e892b306a1033632b81850a32082c1a9832306ee131c01182fb05c60b641a08077019a051c12d832b07220d1c19f8f870266293c9bd8a04868f195c1a34351867e0d1e2e5816716850cfe32b833e819b0ddc2e892b324964934a4a8783071203321a0c2591472097219fc6bd0ada25542f48b4286770404215432384160ddc0c284c700461ac445280a927ea029c17d832306760d4c6ba833f0a761a5426f92bb103a1c9c36e85e10d5e2ce219fc69509be4aec40e87270dba1b7c2f084c5167d0cee19180a7030a0ddc2638a94864706141bb93f505f602a493688a50416131c01186b118420d1c1a986950a221be440e87270dbe12e426289490a76312a105ce2706462f5410580a7160a09c45ad420b84162e1a191c20b030a389c4528a2486431e0c066427b86420612112c27f0aae0f9442d420b9c4e06148bb8a34830b01640c28433033a151202cc18500b2008c1bb82252a02075e47b87ad120506160c28a8100461ac4713837701524fd4053935b05ca11142048219137a158c288949d0d2a20744058777029e52ea02cc01306ee256402c820b1501016622281d7112e01620ebc8651412284a0c2ce2706160c445474111868207e419d40238046004c13d849480470ddc2638023030a31541bb84c7004604444528a5e8223008c1bb84c722ee04420c2c02306ee131c5a58377098e008c0c28271170906168bb8377098e008c053813b94be04460ce8ada804704440ce813b22ee0cfc0c2813b0a2e04440c18377098e008c32b832301da1abc26a81d709da13c4279849f29f21ea4318433f86422b620c2c13b0046044406b81850306075a0c2ce2722ee2a6c08883590a2a180437d88210e5604040c2432597aa29bc0de8a8283af13542ab83890d5e14ec27984f109da255c28b8e2703ae5394076909d008a022463a80bc83af113407587a903ae02f2191c0d70c1e1b32190c713053b13542ab429b8a36004a13dc0230222060c13d82251c4e0a6c0c1923d13fd0a6e1ac851510421cac0c1829b0309089606c822503e229fc21c427b8de60dec13d820b03060164432427f991e1e7c00dc8d103de006a02cc19d00b22b22105c6f32a2901660c1827100b104ee08881830de6389c08c86390276082c599829d04fe2ad214ece270de62ccc31c81830232040c7f2422586f60364a1882e11205082e09d8e270de618e40888183023245dc105822504ff04047f242258de618e47f28103033a2a4a105d1770222389c379819d0a0904ee01181110276389c3798b33071218e40c1811905f60dec1058ccb099a05fc144829d068a06744ff821d06a22b12105c1110306082c0bf833f044a2f3c416420b80461bcc09d8e270222060c08c8639166609fc14e838906f6082c10e8bcf068a0a24416429d830633e414dc10113fd08960c0807712e1082e713802302764d6c37987150c720e241bd82250416128c1a2898104b60a242f3866f077611a2112ce270046044409d935b030609fc379852b0c7204641bd8339044608944b883fd04960be414d839d01f206844af429b8a82229c24e8b310952068402283e884ff0e240be80d90c820e6c4bb84f112e2075e111820a8277008c08881338e2645dc713851502662f543c688210e5646740ce8ac6826745dc71386f30c72060c08c82fb0266067456541338d262474081866b1f7d044601182fb1c4e04cc09d8713022229740eb8a05144a293c1a9937a83af389c0888a2502663e1c09d87130222297452a84c5140a1a5413889431426202440c9511015628fa088c13302761c4c011838922ee1bcc17d8e27014e02a44038635014203fc0eb8bd518420d4c34a85110f1a516440e827f0e961ddc393829f0222137c14d4111a2ee341c7c381110d9a51ac076429b86f618e4997811b1c4a417c17c876102aa054412586e323fe0a6c1038a6e83af075c34a8353026604ec38986f30046201c07f80a9014e18d48bb82fb1c4e1dec26f86f7102e2074914874b0eee0a741908ae50a720c8c07680c10222063c31c81511dd90c8e01180a90e26029c31a880722ee0bec713807921760a6c4a4853b28d61b34683863923fe055482f429b81fe12e43dd8171031a3d8a0ebc13301521bcc09d8713014e389c36881d7103e1e9c5e185110e4a2f120ebc0a9014e389c5e1949d16b504ee1928e27144a389c099945726b6155c1928a1308ee1bcc34a90e309aa18e2099c133064a1512099c6f3297a008c37982fb1c4e04cc4f58bd5014e02a434a8353166e2a645958c212576144440f829b0eda0c8c117413380461bcc713813302421b3409d8545014e4d6c6838b330c72075c10c8445037a3c840a890bb1d11075e3798b3305f62aec542852f15220d4c40e84cb020a1ddc39386e3040e0a7a09dc12111ee04ec0c689e88277008c09080c1130a0b540f086cd11ee389c1bd80a726b6341c599863903ae2bac3e5842902aa)))) (q (q (ReplayFast.packedGroup 6 0x15fc07b858288df0ccc65a923888d311a423784750b6d11a635286df08d203b236fc0130e220e4a234c4690b6f0a6c1b586de88d3028c37080130d4a245c14d9319014e512c1b58951119e16dc23480e717391b8600986a505364c64053944b014602ac7c389510742117c46c8aa48d4b0a6c35282c906d622dc051846f0026013c076893f13421b8423487bd021a0c5a370c0ed0d4a0dac23782c901460a6c009893f1342233c385823b2632013c009944b01ce029c5d2446f85360dac385860100a21c1c16480130a96025c45b846f0e051a9614d836b0d4a11d436fc0ab116d1a9614d836b015622dc352831d0dbb1e2400946d1a072198c82546cd8cd619848aa46878bc20c448b8464d803622045db461d955604946004157862218720a6c14d02b6055c72a464996022fe2320cb01162d18761878b168c1f0c4442a45b39da605747de459989420faa29fc6630cd645aa28dcecd02b639aa255c29b0a36030a252d40b27fe096223bc10102062d4a217c0a90779106e7d3815d1d610dfe34989aa858b1c4c19141f18ce251841f741d795fa27420c9c6390526130c7d340b5803a02d429e80c2816b064c05a84130836189400e837f2456065c12481f1119e25120c9c0b50826106c0be853f032617941e5847683271874162883e816b075c0c980b50c9a036a0c9c0b5079a00743e38193085e075c1e5853f02fa146426987fd075a0fc449a83b308221294494442f816a0f6429f801d2916030a0c9c0b50a7e0dfc25540dba8c23c1493940b5885e00741bf85990b66064c06c81d70a7a146492c895726ae1b040cb80db10ea42ec467860f016a24945b6460f86fe065c07c817d10f2062431c832f051a092420b83f707d617942f38586832700741bf82fd1026064a2d9c42f003a0dfc18d831905fa24940c9c1f103251666217801d06fe02bc0588877032510be00e842f13ba0ed41f484d3018511de2178c7b13b910be01c89dc858b1e0caa041f1998221dc05a41d7803a030a06cc311160d01660399460803b45dc55089d301b20dfc47b922b003a075c17e81f100b2072c360842f058a135c660887712e2009c43788f10c92264433886e1039a259c8ea876b22363d6495a91b6858b0b1421782fb22ee2a840eb80590896007406c89d3039607c417e837f245613b447b8457198225c49a183b10972217c34794af0a8910be8bb81d700b20dfc1c5832b08ed075e00e80d911ee10bc43b81d6885f45dc2178a2d22ee066a2b1c5450352066a0ebc0ed11ee019400e91771542274c009871916421aec93981d7026a0c6c0e593a683af007447b80d906fe09040428cc1044609640eb82e122b6460c79e914d0b861c022a0c31126f514be312867c8a5b3f947f386c91fa514ae0928123161500860108abf144114a6554819d146113667809011202e2c5480944cd8d120972013c2e100e2009c9e644bd976225d20a2c66b2419009e0a280270bde4dc20a2c02705c201c42f892af028a22e427184f109e614ec29f8e15197a4a0493f90cd06320c6c009801f0ad20ddc1ad94331af60d143a2824b1ab255941d88970828b0b8403880f9027a009c22392af0ad205142f78ba7219a213462f8099077912a68e7816b1da1009ea0585ef07de17bc17080711b9636c42f88141289e4bac013917707ce2a8400989d30cee106469b449f810601a41f3433f86ba5334a42859f067d11fe07680972af10b361ad82cc84f709ec5ea447d90d227b223bc3771415112e21c84948127024c1a241378a7e035409b44398026030a214c339264d0eee1be8c9f032e04bc41343b98d2612f4a57435189a605021a3cb4308ce2b6213bc21d06461c4c1bb84c7004614a41a386f104ee21b21a3c3770046087419187130a52204c05382a9098e0c646bd80a3022e11a405587671b6a4c141d792bd19550cfea9e814685530cfc40980a7043a0d741bb84c70046145c26a86af127e13c42798345068e11fc15481fc868f0edc1dc87e10d0e120219fc4d5067e0cac111834701da035c4198f8729ca0ee41d880bc868f3e1c011917706ee0cfc195838b0446050418c94430341045608a8c4a867f3e1c011917702820d441bb8347067e4bb407584d5129d0d460118f8722ee0d440a0944319950d466658f87004645dc0a08323068e1c4c1bb84c702fe51cc225833d12ae49ec9de885f0a960b4a1a3c51706461c4c1bb84c7068e02641a8803b1e3e00a408680f512ae49ec1d884d508f90d4626a8350873b00241a9c65d13e90d461a380ed01ae0efc07a810d06ee145c1918713098e255c99d927b08f90d1e1bb802300820cfc68380bd01a64bb219fc37701ae56fc12c897329664fd2191c377004621ba184c15102ba3dc216cc12502522a7a105c505033a1a540c2c697149904ee7bd81511cb904ce0a88e58819b15b4af7402386ee0614099929510260334191820b098e45dc0118e2726b604ec18482d90d2a296c0ce8ad686132d4439042d996920c2484981bd170504ee9ad92951f0e18e409d827b16920c24849819d064909ee34a8697188504ee5098a010f7e1662099c18500460ddc171813306ba24f492885972566492c03b86fc82670bec0c280cd0646082c1bb84c722ee008c358813314262e1434a94af0972155c389819d150504ce0c282fb0646082c01186b10276) (q (ReplayFast.packedGroup 6 0x29ba47ac15120a523c628e883a91db40cc825848b20cd23ae1e8940b05e1234e3cc91d091a3284c3058a2a830b061451148cd981a2c443058ade9173308461a860b16e1136e53c84db1555024e04984fe916f0014ae880371d71229e21b811916463e9a220c4411895228e66088770179227629e837d24b2065c0978a608c0f3bcc0a8815d20ce3f7c9f392988b132d841238b628a931624509860911e906fe60681bf0a922d92099c13302ba0524737413382663dda2a4c6070a92308223bc47714252266565819d034628ba289c0eb0a25225e7e3815f22bd21e60af81610292405243ac4e309ca4c6c256487195aa091c57940218c72008408c8fc88b1722ec07641118b1604420a2c66902890b5e10e837b24660b5a432c32727a1217e21184251e7120ce3348520904f16fc211866305a1123e2bd8f1d19bd064e08c8192859f0b3c62b848f091640aa39fc8270e7e123c2498f408e7f1cfc78148279e8a3d642468f0a90332c4c3498b188f8314ac535479d84321a5424a4699aa120d7419994b68c37186c38a44418d6a2faa168d30305a21e72205d2e108750b463db8440848f040c168424586ae06f418381050d321f042054243848a091c1219008848b3bfc1228f08901723ac405914109264592405c48d11f5201e403904f02a23b82404d58702d6055448d8e62900f05ac0aa8e74893f127c1f8480391062e34a2647fd8d1e130c1ad838d02864a641a5447f997211fa0cfc19f0c290b4616893748fef432485e8cb907d51f861ac835714251f6e8eb91cd0cce473ca9891d50d9220348e947bfa5f64c0a3dec53b141d06ee34181ba8f5f19d44e847a99876461a3bac98d0eea2692241c48313751bf686581ef22311b3687d81ef213d1a9629b86fc8ceb1a9433a44698d9a11a2252d28d09491e7e5d989188bfb17f421c432d8c020cb2147c53b051d1e262888cc28a4300c45a042bb8a420aea3bdc66d0f5d1dbe2e7876e8d4715ec3514759a6ae004a390c4ab11311c66a31801286030cbc180430386062a8238ac8d308711c2e50c8aa08e0f1f6c0094703919a004a380c4ab2b651bf60bb88ec8df70dec4ed46f995162c0c1348a848def0a9c2db811684a3094455243c1973e0f0454446f184ea09cc1368adc8dc744fc33191468dc310e438c46a596f2411c24991fa8d3708741ae8377068919d681791b1091e46f21b5c36b13ad193665d84fe8c7b200c3fb46178cee16665a189d68aff067c35c868512fa0fe45984159a02e45740ac8eaa8ac315643e1451b8bb601d429d92728a27233c4a8444992f2399a1ddc005040a3a9a1b5c9cb0c7a26a21a8c26904ea2e8a0b2d1f7208e46c47a88b8923f5058e0328dcb24de04fa0a6c163029a059214dcbb31de9034e069816b02aa39c2069d04b02a23b7a062c0d30536004c06289230e22013c49686df098e5254276833106ea050403f882d114603f2062c0ab01a6004c053944b05360dac376835126321544279853b018a087439688d90892215430787d92a7a196499b815528d6404a062c01306a20a6c2a8853b263202ac06280a72896278c46c88550eb209ac5b58a8886a302ac062801301a6512c1b586ed014e020403f83e510d21124073851306a214f428d83bb0d99144e07385130a7a146c23483bb81b20eec1d0451b863a0eec18d451381ce23645cb91da88d345ac33191508893007410e872d11b22154307829d911a4542062c449053a004c053944b08d22da41c186df098e0314237c375063111a6009892307470e8c50e44498026512c053829b2632155c3888b68853b004c26a829b0026512c053829d0e224c645b4429d853a004a1d1c1a918150d46446885482c7058c289814f02b2394215dc69b08910ae6334866322e5094628d816f18cd034e069829b08d20fc43ec8013289609442e685e884a311a41f480d381a603b211dc5db0ce9034e05185610476035c069801304ee007401487bd04a20c5c1a883a284a308ec06b80d300521ef42b0825110d2004c1b58277043a0074055829b0dda223c44982570572232c0a0831b05761a9415f42b984761ef423780d3043a007423480ab0026512c1b5856b0ae6185c48f823f193a0ae40a085e90b311586128846f0476035c43480d3043a02ac00980a705360dac37681190146224c01480152b5a13fc1fe85f5123e0ae411f425188de08ec06b886900260dac13b821d003a029c14d854b0e0e028c41685610afe094432688548ac30dac19882850ac111be26a80128477004c26a823a866b1d5c0928576847711bc11d8097034e004ca2580ab098e0cd211dc09708de0a9c06080ab0026029ca25829b034e03a4abc806f04761b8436f83750e220e0ca4a86c101ce0c64062864d0dc6251c3ab8577033a049428490428dc71b8c5948435163d1b8e5338435165d1b86009944b01560cd605380e70dc108ee14d846907d61f6419a83310156004c053944b06d6013c38587070a960e04381823b0dc656b4161831c8dc74f5c17a46e191b22e5c4a345b7803e0064074446f8156004c14d836b0dda05f4491853d01a203542aa882d0146241c23785b706620644370870b04761c0c07a82c3062e0e8e59683a28dc30a6c1b586ed0dfe08fc2d782b909fe1a1407a86ad0d4b0acc06c83a2857313d41fe80fd05724bca2dbc17d0026) (ReplayFast.packedGroup 6 0x1daa11ac1350316087c0ea80c3014622cc4e6882d216e0d6c1bc817d09ae043411a847512760d2a11ac0c303aa08d455089d3139a04d40c5821f014622cc06d801303961b0485b80cf06f205f41f5893b01d6237c0cc4235831608d409a418b826a07541bc80c30bda42dc1ad8013019e2a844e989cd02fa32ac33980a3012e164c447413583aa0de406185ed06b6004c0678aa113a6273400e817d0872138c076811101a204d433987eb111e062c02280a5032a0faa09ac0c309c603b4068862700260754067884f02220d6c1bc89cd02fa04d44478045014a26f40c586c10396002447f84071d7d062e00980c303aa033c271862702fa42dc0888379055a062cac384d10186189c00981d5019e138c85b837902fa0d6c0888345054a159c07680d1139a223c05289bd089602742a285150c7618842be463b889610e43a8882315c65274557418b82c205ac4cf41358186138c07681d506b600741bc817d091e189c00980cf089602742a2851508720ce4657856b026a211c161868f0d4e1f9c26888212b0e1cac0b0857c826b004c0ea835b018600741bc817d1542274c271848f01da32bc2b986bf049e189c067884f031604d44e681cb01b623fc77984231d91138e31381d506f2030c1ad8013019e273404e801d02fa03ac01c87332862435c0cc86c10396330445184e309e207bc103888f224a08a43f583e32449164e31d8593051504d6061813504c62a9a313c1d5216e0de40be81b5018600745c68cff20e22512186c0c3003a06aa0eac09d127202742a281a900260c6c18680c31542274c00e81d50c7e1b8442086268c7f004c061801d03aa0c3418d90bd0c4f1b8487b456fa17a15ba310c10315c515be3628cb907dd158e00983790632491224ac4951cd915060a98ea6892313144e8446f82d6252a205c40b26050fce2d48c92873f113c39e433b934633144eb419fa152067a14fc29f13ae0d644e78541132d0a7e0c189c701861c4c14f832906f221642f689a30aba26b42154329833a261a14fc0c30e260a7c4c391290282274426280c3136a1b0426a896a853f030c28b876884332174aef417587ca155a09aca0d003a2752080d49d1379033e00e8912804301843df40138186004c010839f0ac5004e0098e27027200841cf8545019e0bec2228135150208641ac851502ea189c0808ad3137a1e740d284c507e61e34a57853508de205c40e87cd0e961ddc248829f041a05c209ac0131c4e0e6c010839f0a8a29fc068832908ca04d4144947301fe2a0428a857d0ea2208c3ce87e6865300441df40cf803a004c713839b00420e7c2a2837d248a0e2c1948a810676290c067449582a63aa219dc219081226f43ce833a804300844e98aa1018500862b7809d092a1bcc09c80208adf125404e85451c4e04e41ac81a910e1125606187030929149e38687190c424d5c33e83df18c1008659984d712ce00820cac6a1176a4ffa089c0ed14222462084c3e32aee324a049c0930c9902d606191e70226271c4e789cb0a1602d4389871113ae27643c486050d261e2a05ac0c3138e272c8f38113139e142c1f982fd130e14741c689b5024652544e881410d82075c69086a4815f328439f409d8df2042405480b30a4e0bf405a80af031202744748988816b042405487f50a7a149c17e832706560cbc9a3836d06ca388c0cb80af10fa061c486952f026215bc2088315094a0fac05a80d9294a258c4d6841a8213042437c410fab0a242c0f241098c7e1d7c084810f1172065423287b902c603b245cc63f0ebe043c17e897713124cac48046c79172309c62c8c348c7f18fc37c851d0142243446b90bb268e4f8c363818891af1be431f80a1012a235c17e890d062a00744bb851d26b614f41d080ed08ca26a42b78473135526a6a6183a10c8626a246bc51d066e0cbc46b8188935720bc75688cf02a240624d4cae9074226a41168e7a93530e840a8815d15d208b47f588cf1f05269610288288c7f25dc37c87f50a7a0bf44c4863f26b60c743578639074226b48498eb1040a265a4d0cc2b22d92636751815d1f391fd63fa93e31303018c3e346f992ee2604061801d0df125de4bb897c93030bf40cd497d814e030a4bbc0a7132e0bf423180a7138626fa3bac77504ea275a43dc3eb10f60fba4afcf5302aa3c1a4acd03102aa46ca4a2c6771686274a49ac02f040a01f2494c30b1435245e0ce8a1291c7231c9a3891f0e2d1a5632e85b28c1340f40a88ed088df1a54471434f963a09ec7eb4281814e11bc32b80a90f820d3c5bd828112e630646178c4d187a10d41f99410869f1474a1980a7108a013c36f85a70c6615ec9dc86dc850314743e0943301fe11bc0548c1917961824133834f175a0aa43838023187a31341408be68f83245c60142818a160a02237c9171896147405387c108de1b046018713058a1da40a0906d16f62eb41318b5e88df11bc48b89288f8314742378c81012a0424478810f122e312c09087b90f8224a67138c028f8324a494a871305620684076806d00361f02494caa902462f62237c917189611bc601492581d63cea237d2950e260d7c2378390923319ec35083ea885f168c2174917814e2dec0d18ad1003a09945d64903959e00745d545298a52068c0d489e689b7278c3048a130352067426d48fb96fa0c7247bcb170346))) (q (ReplayFast.packedGroup 6 0x4a389d44d00251c46421801284ef09dc00942a98552004a386c92300251c0e42580128df3525400946f39292004a375c95700251b863dc80128ac31584009427d84fa004a273c4e700251b1649f80128d77292c00946af9122004a352ca710025193655880128b07160c00946438ebe004a31fc74d002518ee49680128c532164009462791b6004a310c93d0025182e48680128bef229400945db8f9e004a2a9c553002516fe3c380128ac7241c0094559923e004a2abd48b002515563e1801283fb07f4009455191d2004a2a7c8dd0025153648880128a9722fc00945459202004a15ec2bd002514f68f380128a77577c009404f809e004a263c4c7002514ce46380128a3b206c00945198ed2004a28bc84500251456a25801289c7496400944d7a6aa004a26ad3e30025134e94a801289a33fc400944cf9f0e004a260c559002512de9a38012894f4c6400944958d5e004a23ac53b0025118e2a5801288bb1354009444b8a2e004a223c70d0025111629e801288731c4c00944338e22004a205c557002510262aa801287f7154400943ed8a9e004a1dbc54d00250e7e28e8012872f1464009437388ba03142e2403d8c02014442d8c8f007a516c141877286d30f6c1abc6a101d90d161d0831d08d10cf60a28c8323c10c560098b31073d0c365cc92e912690a3e77a86631db1096621185bf081508be26191568413007432741eb802614642e493ad244a193a0edc6eb04b9075600985190b92192a0b7c7710025056e81a9043162a3c2a0acc04507d5053600991e706261572056c0130082233c07881631f0e1f0c28e92b0813705840ae8edc80eb004c1bc853d1c46577c4228f8d1fae396410287fc808f13fc0f589f2802b004c28e83690312026c03a8369043a00541bd876112c1005600981d5063a118c0a68075267e00549e68b2d0bb2029c023409b8026029c0ea831d08c6053403a933f06d21f1c00a833d0dda0cdc9f982f3013602b49e6883129c2076a03ac013014e08244c181d5002a077c596831500ea053423184d502b1053600983690a3a06240098015029a003403a807113062acc267873c829b2584009801503aa029c00c944f089e03cc078814d279a0deca6d82e309a608ba0a6c0130a7617642ed84b6808f0a3c4e84015802600540ea8317029a096423180471782056c93f81412252260a023c0a7002a075418b825906d2087402384c11945011e0ea80470e2d056e6e78af502de056c73b42bba8f6004a0a6c14d002509660098259029b134c0098463002a029c0a081d513a20c5c596814c84b3004c12c801503aa029c23183150f8e01a415d42ef80d2518216bc2cf0cd6275a15dcb2d02b1096643180128413004c1b4947a808f005410480468473134c00942098026118c10480130072029c700808309a601a43f2873c8413004c05381d5062e2cb42318208808f004c053801503aa0c5c5968463008e08264e88141029b1b0414740478026134c0098047014e00540ea8317165a02cc231814d02b327440a086c110150536009944b0a3a05343ec8de918ee1d1c4bf414d802614ec376851d02f60fb44a087470412129c00b9288808f004c053801503aa0c5c0598463045614740a6894107aa0f4c1db909d03fe1f0c18b8b2d13a205043608b5f008e05642de90f4829b004c053846304b217342e993ef04b9011e0a6804702b207fc57f83970b22407475990f5025208e2147cafd071e407212cc01304b200540ea8317165a02cc37684630a3a0a3c29d83cd05762d5c4658c1a8577004c29d86ed0a3a05ec3148447057653c427f858707f620c2147c141042d096600984d509a649cc00c8c1a846b249c009401580260da428e8015031108be117846f092908be0b68216802b02b400a421f92c6004a00ac1d5063a005210bc46f2bad00560098369013605ec10e837b0e46096c12c801505ea0bbc19e828905ae23cc037828f284107560098369043a479c1bb88a5102602cc26381d5042e54ac92583af0ff608fa10bc013114a0da41bb84c7016608740ea894d015a026c40980a723ce118c0bd8c5f03be128ca58883103b726b4a1a41d580260ddc26380a713b2029c4d78013014e02cc4e3851123ce03fc40982fb114a275ca88881f0f4e1e24a4089b2835705247dd41a586b60b0a0cdc5f704b5062e321820f11a904060558cfe819f2e3467f867c81873a140fc907a8027066c2a280c30152112c0808013103e033a080c0c301522074067c0a70201004e067844b0e4e030c053818b018602a400984330e76076c091853303aa26f40d2876d060a0d7c204810106ae182c40b922906e6063c0d580c106ee01fc2228db51a06085c571822f0d26132ca2041d5802610cc06180ed0182029c0c787530201072e5de86788337004c0ce8432819f062c06180230356066c06784448337004c219819d12fa15120c5c0130336068c21941018202102209accb90d7636c2009c44500260c34067c2630811004e009856303a9004e22280c303aa42dc00980cf06f205f409a818b043e028c45986c1039624ec47f8235054b3a2c0f78e9e846b05f409a80c303aa42dc1bc818b0146004c10f88b30d8208d449d81cb019e0f94075819903de259c88d423583aa04d485b837902fa24ec11a80c303aa004c09a818b043e028c45980cf12ce) (q (ReplayFast.packedGroup 6 0xbf431c827b1cb905ee076807500ae08e422e81190082061c22f817b073e0a0405380a9013a095c23c855904f618f40928e7284af19a463f865d1db2095c76945218cce19a4767441b8f863a9a1a7cb1d0c721ea413d88331f590bf628b83a284af118c59d8046823b060c29e9447014e02a45a681be80eb117432b807501da04741e983df0cfa19dc223843904ad070601781c10eba24d2136c15d1f1d095e31c909d04a60c741d08e35098645244d09092823b03b403a865700ae08e422e82570a42047426983a102a22634807804108bd0476076831d0632145c21c83750cf2139c310839104a61c4c08e815d0c723eb47ca81f90985095e076824f0a2e10e426986390cf219f4273831904a61a64a5a871306ea213c1c8926d09860a4c08e8fbe849f0c741d082090082117c0a89012841305740b48f9e80eb195c02b845d01da01d416285170872134c31c867d09ce0c64a5a95d307be1a643898375072249b408e824f1daa082475e424f8036130a104c4070ed2148c72641ab880e1da203ac0ed0472117418e80750232010422f811b0502082431c83a1013a399c75881250a0901d618e805708ba01d402280a1014a0e847538e51131a101c2914075863a2dfc18e80ed01121174035802902fe03e4104863900ea2c8c0d581a30cee1414a5a801d0986574c0c541ab863a06aa104c4470a4e151a0d5c0ed04721a84044845d0c7201d4591830f18e6279475a8445076e19c4a7b84ff07d610441fe40758836057c72e405780ae08e403a80ed0082117c0d58ef102a2418a0d5c0750356015c1a782090e2d06ae22e89830232015c1d3818701da307412784390355093e05382bd0cf2176c074824f04ae1d8203ac07505fa09b41a780570e2e170e778815d1fb50bf613680570472117410482fd026611de191858a84db015c13684390a7a139c33e80ed07be1a640448713017909b602b847680eb11741a7863900ae010c136807508ef0c7441740758472117421c86790cfa03b409986a1016e026c03a426d8146028402b823908ba09b417e847684db11741a7863900ae08e421b8fd704f62c8c136870b08ef02dc0994437886e2c741398476869f145c02b81ab863a0e840a2c9ab01d9015e1ed83e500ae145c18e83a122a645148b48b1501d63cda02bc45d07ca03ac1ed86390c1201fc0408239035647648dc8f5b00b6109402b8657069e051202bd1d90986015c13d82d10cfa16d42e185c70872002488f831d019a20045e341ab8c7218242618211040e06649ad80a7023206ac13d867d08720c7434791528357195c0d5833c869f118c1a786090c7210cc18e83a122a645a4347d145162a3cda304d1e52382482458a8f62869f1a3c3a681ab0076046444280a726b6130c2828199040e53020d5c68f0e9a06ac2199447018a0c7442a8f25178d06ae347874d04f614141a78141298219ac0d5434f84f62d0c26182751646008c69c933d039e066410381ef223d082628b845d0c7208e4076820905fa0d3c13d85050c1220bc3be88250426130a304c0ed00ae0edc231804102324cbc14080a90c12049468b80470cc62cec82e434f82ba05447eb905f00824cba17ec5170c72153c17e8303069d1df61ec845d0412145c31c877d0e8647948e0921910870154413482591ea233c0ae8fcc8efb03b422e8517296a130c18c80232ba6030a104c5170c723bb413d8ed10cd6198c77287431dd5026e0ae8843108e026c07f8ef1047211747688c8b00ae118c1db80ed026620bc0358b9b0bde3a6403088271dd617243388b3b276213fc4128d350af608243be484782ba210c04d83ff1d0a3b441ef8ebb17321da43c786570cc6194477581eb01da090412a8e99018611aa422d50d0635210e0ae8ec6908321047bb815508ba3f1a420c45d02c2052482441ab835640f2411c19d0ead20860a09443062d206e1bd8340902f0c74315831a902719d433582ce901710e42054269967a30041348ba8889b1c5c9cf831c86ff0e5c93b844d01e200a20c2c37f0309200e0b08fce8933126407c81628ffb1f5c34988988feb0dcc94347778eee029c4f18b690c0a1f5a2a3c011003e03142a347e79546068c3ab47e588ba102a3eccab9033a29023e0c7c10a5111e623c92f30c72046460e86ed0956527c0bd846329ea0ff402347d18c7a06742a447cf802220b224ec4ff093a03e420f47cda88e2d6431a47c382be394a22bcfb902be454220fc16308ca27c201dd46b08ae00ec097c37d025e107a3dfc15d029239ca0e9cc97196e074a3dec66323311ee681d81491f711ea613d8b1d1f7d1e763d4879d09161234813479d910e40823c8c1a912e91e360af8fb68f172bf43c3c8ff12363a2a3bbc63d034606fa37ad00b091a440a256c47507f61b141f384c1186212b2286c50d0de912162c3864709091dc699c865f0cb647d23b6cf331e9a1b4c7a4476988864f945cc40c3818608140f78e9887db0e5c0c0924085db22ac17684ab07d91d7e63293708ea71e449844751818a0d9c99a46f18de22b7c1338aec8433559445840138432004a0bac17500251d3647180128e9749a400942818502004a3a3c8f100251cfe44e80128a4f149c009473d8f7a004a39dc80300251cce39e80128e5751740094415882a004a28dc51b00251c8e3e88012858b0b14009416382c6) (ReplayFast.packedGroup 6 0x152217bc16d112e0e140df42e991b20b3a0e8c6710e85014e8218053217639d2029c23903a23ff42c8820d00a6178c1a185bd081d0746109807903a241ac2c6823900a6178c2de85bb081d014e3f887b705d23ff40298031204e1c0c1ff844280a71fcc17b823900fa014c02a840fa016502c81a42e984721fcc17b802f250a3c2c03e8c2b00a640d49f6900a83a339d422e85df0b5e1d74159863900860ba420781d10012145433289d68ebb05a480e474b82a2052472f470f9cea05747be424984720cbc1ef8248865f117450842498492011419785ad07661c6c0a08643106e105e05e95bf25350926022817d088a03b4044806b119e11944498747049203e420b80bd16ee3292301c3eb0c0605f422280ed02b2022403588cf08ca224c12480f9082e11741de460387d60cbe0a082831c4e02dc22e83bd01524ac4124832f08c6162c665817f01f2105a197cc8d10a909261978602846b117405b870f049208d2387c00102820a0c05b80730e1e1d1c99f801f049202f4062823108fa0b74ab1956524e5092605581cc8373111439f81b901da0644124832f0002180e30182c2822710e413e81130cf90ba6207805707e220f4055936e846708e402b80b704660ba2282c6390a0a0f6c4f283e504ad141631c8505098a2c8c8b145058c72068c5658505097e458a3a4cd372a661af2395c6390986460237ec4271e611be6211842d1e651bde11c940a8deb130c1498fd11df23efc58a8fb28d8f24a445342ad855a046234cc83f09091a5e2ce90b503891a5621c867a8d1f10e433e4681a1ca070a329c0ed142201bc06d461b8c361d2a324c39f08721be230ec6c717a910d64e389cb086a275a309d2e500b918260948497024a277a2acc28113a104be1be812f032d152e1bc8140804b112c0868024871722a452e4243a8ea1714a73804e847f409c2039042834b01dc1ae827701da00e40558097034a00042d294b5046205d471383dd08724f5c3a185e907ca01fc9bf86c502de223c0a083870c122e4a0d2c07701da02ac1f18097007209dc06280a706ba152c1c58175087215641f2807f034208fca898339034a02b412194a503fa0462121c0ed07ba1b143998e271bd21824309861d04862eb230ec15511a61f62309c97911d9182636287330aee1d5c167866308cd06961f286c507c61cac3049393034918261f283e30d8a1cac1ee94a506320c540cc814b0c1215dc26286fd1e562be2304cf69238a46848958653243115662cf84390a8d0e2e1ae84d307162054105c59f0a8d052e282820b033a287c3498a2281cb39c40ae8f7880ef022403b80e501d6029c0d3855902961824a3a44718292396a0a5c55900ee03941538089034e55e407580e9009a01bc23880ab014e16dc436814b0c13202c21c845d0dee1e7a0a5ce270e8617a46f4814b0ada15ac2d183fd05360fa22acc07701ca0a9c04481a72af203ac074804d00de11c471380ab014e16dc2ba85690ae6172c2e483fd0ab221b42eb814b053631dc40380d31046142214dc45d08c60edc11c93e7257a37ca0a5c5d71c4e102c3f2827d07be4f9c099814b0536285419a865b080e110481345d7887219e22acc0ab0bad11c6055835d12da156423894b70baf17941b944718ab2172c2b4857506ba152c062833906661fac17c86210d52015c3af85d70c120e743098577169211c4ac381ef0de9184e86f8ef3225a07bc0e0460996be1104334884e8baf00245af8595ab0e1b2c2b345598156156419987eb0c4217a402b93908ab31564062835d296e18042cf80510c5e161c2698c6b063115661ae8221296e184ca3a454b8b9231ba03bc35d04ee0ddc03b821d278a152ca4294cc8a9708741bb9385290a32aa2a3c3730bd1148e0a0838f03ae0dac83345219732497c0e242fd85fa2f5220dc2090835142e21c8b4889bf216c149447983162d7a1d5c4450a76065c1be831b01b22c3a194c32912e90d3e2228408861728741398a1281bb06a406e426d8d261ad45f2424f952e240a0bdc1ef0015015e22e805700ea0f940bd824f0a2e0c741d086670cd24542127c639049e199c33491dc849f175c136417b80ea0f841f283db00ae11740bd867d088e10e431c831d0742093c12b826d97921a4c5eb4257a2ae45b48a48b151249093e1d0831d0c72093c08286971f4e44ec8ab8119080e1da4053935b2125093e31c86812276455c2ca840708864f941d5417b97aa0c2c22e84b9047201d403c81710a2e09ec31c83e100fe015c0bd83190356308426f80a702322c743d484071f5906ae0118375072e02ac389922518c20efc2a58f1d09fa13ec1448cd882f744ec8ab81ab080e424c4c78c2082e30e84324817b02e2142c2878c21015228720bdc09d074505c65ea8649020a2c04600861d02e21d243f1411d8382001203ac07500ae08e422e80ed02f6047408c8041030e117c14080a701524d6c12b8669049e001428b89a484af117408c809d08f2156413d88290c7a04941028ffa823b05ec03a80570472117412b8bd5023a0bf458e820f040a09b428b80c5063a4d6c7c1426d8c720d3c13d909d04d90bf65008b350ff22cf212bc0570cd205ec03a80570d2a1d0c333815d1f7105ee03a805708ba05ec12b82fd0a7a03b433486951ca614841298293296a213a17ec31d0cd2106a12bc11d163a))))) (q (q (q (ReplayFast.packedGroup 6 0x7d6188846883ab0f8c0fa81d52176097434485cf06f61f220fac59f18c2186a0eac64703a906ae4eb81d7073901a633587bc80b301641ff82210356195c03483d707b642ec2ab87230332146c0e3d5cb013f1da410386cc80d3071c034809f134609bc4df41c7835608841cb8099014a07d41f883b1076610440e3865283eb06ac034822100b21d2c18d831d050611741e982390516502c43080a501320e5c07683690ac601bc9ff82ff123203a433b882b08c6104c45e41ab80d2088404f805903561d2c0fa82390636502c3d4878101320294054856316d107d602c809f044201a40d5839707e20eb41d9841103ea18fc04c80a9038e502c3c08b6883eb088402c809f00d206ac1e787a883570f5c1ed8039093e0f6c1eb83970c7e02a420585570e461aec362851b18c21d8c3b581670a52150c0b9c4bf113101a6110809f07ee05cc03483d707b61f1c36e85570e46256c630417384420fdc04f805903ea0f4c11c940b03fe05cc21987810f5203b403793ff05fe059c3c381ab088105ce11c940b02e50fde34a84390ba6259445a41f5844201641f884190d1e0fc41d883ad0aae146c0fa8781101250a44eb43d5872e0fda110c3d50b9a0e5c11083f78b0e489430885e8879f146c2ab422187b20f54058c59f0441027e04f80b10b9a18641ec8220816302ac05880690f8d088663085568163027c0558059072e0fc422e82392816088491287a90a2a02c42e985870caa322463c8638816307fc05580b10d2a203c1e6c60b0635088605586250f51027e1eb805907aa0e5c058809f07a60ecc20881c7281621841d883cd00de0f3c2c383f7044215c42cc8597168a039a2ccc4450156203a1e6c3d708320f541cb80b1013e0f4c1d98411038e02aca308616838f11d49b883cd0f061f7a02cc3970002071c1da88830822027c02c8475079a1f7a02cc1c7110610643fc87e311420ed41d983d307ae16643e18059129d166605585d30c2d0fe638b8c8e838f1fe43f181c70ad20f2c1e78b8d0ff61c4c4e4804301720fe40e781cd00520a8449d80fd0a970b742a5831a838f1fb43fc87e300020e5c2c385ab18c21c4c11b84fd07f60f6c11c927327fe071ca0585990462165c3964599846e16620e3c3970ff21f8c3f685870b5631841fd823927fe49cc1ed8237038e16669ad82b101da0aecadb41c78b561fb405581c7063a14bc32785988fdb0e5c3f647f9872e17341ea85a50b0e1fb65c692248fc71f8c3f680ab0fe31aec39d47ed8fda01a47c947ed8fc60fc4001958c8fc70f6c11c940b2b191f0e2c38571039914be21c852e8f53275c3c0ca33123619ac524477d82fe0efc584476d8e2e3232306c53d11360c72145c92f0c1a084c145474bab821d2c73d821321191d2e10282071d5506560ca83ee8acf013c2b3874b04f5090e12194750156059a3a5c9ad0606052a09dc14b0f7e04ea387c74b0e1d13be147811509dd12862508140817702ec05e8323008a08ec0f447498fca044a2d3c15b20b1014e02990588a6f1b044ce874889df1b042208e7487ef0e5c3c192730b0e00641fb8df28377169c0dd42678ada4e32132c9ad0acd06be31c89ad21aa0814773412b8aee1ad42208a7b1715041e0838a45048a30dc0ce8264820f041c6148245186e272c15480a71742099c5b9410782562f8c1ba8e27098e2f1461c81af01fe041c29e8a448257091461b812b04cb2b0418189ca825704ac29b8245186e1f14597424584ca1db43d48c29048a2f141c68be309de30bc2f6893306f22e845978781158113be11c84ee848b13bc3be82910eda09944398b2f0f5230a43b68621098e2dcc1228c388f531174277477d847230ba16cc2d917c11db6132876d0bb62fcc0d18ac08edb29140d48bf28e330d7c429839089df102c132c43917e6068c0d489cb15822914053801d16e609945d044af8b7607ec2f187ed0ca211ac0f68241058e508a248c15510f23dbc257849109de13144e88555073e2422257c49109de11bcaa3807f0d8a1c6423a8555095e1bcc1ee84e909d60f2c1eb887902aa3dbc809900f202e046407584dd1e024e8478990008e33131438c40bf888a02fc3b6471989220a0614084cb0e311db62bb8b928e33291c0d4819d17ea14ec56144918922133c237954700fe112c25384ef10f205547b790130e321db446c810b074d1db626782a901ce2e4c3afc4c50aed1c6626984c50f811246267849089df1c8c205846f2a8e155c2778719072e13b42a18cb329f2124465983b10e460ffc05580eb171a06640aa9013201e1da432b866324ae406a38cc7230aae1244222887902aa3dbc26282810f82046471386c10e321d7480a84c515a206744e882810a111d761888b5e8e3340740b6904e8cff08e433f8b0d0aa919fe391855504720e4c21c84e5073e112c0b783dd12a21c6c21a867f25c64ac233fc53319421db230dc3e50aad16be2f3864707ca162c2e485170ef619c42f385870bf63dfc3fd874f009a00341f286710a2e1dec87085af04a603b22d7c01b20c639dc0e08ffe83cf0134006831b03ce05040d290e12b7e0a044bc858d00362d7a2c6ce7500123ff447f81c08a93439c0fc8ea48a2f03149f487430ce2172430d80570e31103e28b92a70e020c721c2d5bf26c219fc09e4343a2be05542459019132245120dfc1bf0352) (q (ReplayFast.packedGroup 6 0x1fb43a295210ad24d2204fc45d09ed019e85d872300ce071c293809f007e016405880a9015607ac1f384f70fe2106433b8d3902e61daa0f5c21508ba097c0d18998838f00fc3918067013e374c40780b18cae0ffc34a84391a72102c297889507c21d140e38198813f0f8c0ff4067813e0164058806707ce00fc07384191685027e85d803f0e46019c02c80b107ce0ec44eb82bd04d6050416181eb097e027c2f8831105e33cd48ae91410d56453a161c05907ce0ecc1d8803f0dba389c35384c5013e2f5413d85f1060e458a15ec55914a20674566426b87ce09ac6dc8675040e113c0cc426b813e0f9a0f5c35117f1027e262844f0ed5019e034839700ce102405883e118c22e3401c8c5f10b5019e22e872300d202c401f809f00ce203ca108db9289e27c421986c1019a0dac3bc81dd135a17849074067813e01a4a2780b103d609ac033887d065109ae5a180590bba186460441eb807e039a04fc9d700d31c8c1f080b1007e01641ff80a9013e36e4a1090bb015609ac5a18b8d033201a464b409f813e1c8c03f877d007e117405483e101620e5c1ff90bb01560efc20482bd09ce13b4630873b0fd606640f581c716d20e4c2f881e505b60b5415680fc84d709ac1318917150509ae546819d142d07ae138826b1426067453a409f8e460f84058803f00b20ffc85d80ab03d610cc073824b171a059c0cc95d5192e027c034c06917321e4c3db81d50875092e02b8b431c4e110408a81410b4d07ae01f8723015202c40f580e704432d0c5b441eb80fe0efc3be8081007e01e41cb871d171a104c38b846308ba12e4376870509fe039cad680fb058605c61a28170816302c41f2803f07c61c8c02c839721760fec362840b09e213cc63093d7171a1fac0cc824b00fe02a40558099077e544c0f5814128d60dfc07b8737062a0bc411083750f810c5648a82dd26e6059a110c2f106ea080c44c84bf08c107ae02c803f0e460f8c0f583e5217602c49eb824b015208845c982f38eae06741c5422180b200fc39183e307ca42ec205839707f602c49eb824b015631845c6819907fe24540b38433063a0a443e0879d059e08843b4424ba89e27444f880ae81630f941f180b083ff17942f383d483ab4b9c0f787e91e4e109c880406592f2404201fc1ff07c20bcc0ff8065049602ac4418099003a0f3c01f805903aa13dc1d981a10c8e0c6c33b8315107e078426c42f383fe019412580ab1106075406483e107620ecc4b28647088e19dc353883f0bb2140a16bc6630cd64152125c065003a0f3c0ff83b10e4612cc0418065003a0f3c0ea82f300ca07fc1f08083013206841d983cf03aa0b5a0b2c76b0d8a0a1407e801d0ec2092c0cc820702c90b5e18d84d706f623e416b858703c21daa179c0a903eb07d45b4408380ca01fc3be8099034207fc1d983e1007e01640ea82f307ee0dec14482d70106174419090bb10ca06643d693bf040e080c248915c810707fc032809903420dec16b8059007e0f841d9807f0efa0bcc1d8801d079e075426c85d504a61e0c0cc80a9040e080c041946b05c245740b08fa289b31dac259c0a902e705cc3e043f780b207fc01f806501320f840d082f3003a50bc1e781d507ed113e055888287ef050402c80a90f82204c5b442f3889e0c54923816e85af000484e8d7b1105020e975824d05120bcc36282ad10d501960ff803f00b2075462f8083243e0f841d9825d00ca191c391825d13a20b5c40d8d8c85af0b5c33a43cf83fe00fc02c81d506ee0fdc62f8083243e0f841d983cf0b2e01940e683410966066410387ae87ef07fc02c81d5003a0aa4011827711060f8403f872302821b0485d8199040e19d41fb81658cea0a040b243f785024bac3b5438fa66618c40b38d2a83ff0e3c1e781ff18260ddc10e8f1f0f8d0f3e21c8964871f07fc02c81d507ce08e401c90bb0f8e151462f825d12a60e3ca108984871f0c6c06c82b793a20e3c26c41ff815201640ea83e7047200740ff814100fe1df404c81a1010211741ff82b706ee0b14360852906320a4444983cf13921c4c07e90bb09f60ac4156819907ee09345a181150882169a1fbc3f7192d0f3e02c81d507ce07fc11c852906320a4413b82c50e0e00740a0808107fe52e40b38db1250e325c1e783f712b90f3e08a83cf262114a613b82c50e0e4e1402b881102ce36c215bc05903aa0f9c11c801d03fe050418d80d9056e1b04402901d092e1f02290d0170cd6404a15bc1ff00b207541f380d9063608e400e8141056d145613a8b68856f007411c86c10f8206a43048509203907fe03f877d0132068400e808100b207541f3823908ba0dec011828903fe1dcc05580a900ae1d14292821516d6097e6068bfd146e091c3e042158fc2085460641ff804601fc3be81d503fe032418e80a904be0ada1fbc09f079f081c0f782710a4243ea15bc023003a164c9198b6904ea09c448b8a7884bf01640ea83e7192e08e41ff8657013e42ec0cc41ff86f601fc3be8099034201640ea83e7047211741ff81e1217606640ff86570f9635b441f85270c722724389867709f6093415b886b04f21da44e241ff80b207541f382392176066405481e1072e192c0ff422184e214820ffc02306f601640ea83e707fe097c0d881ff0a4a185402b41ff803a1c5c5b48345052209c410385212335) (ReplayFast.packedGroup 6 0x201c02993df0b29014e40380d308660bd4532825108de1104095865b0846051c16c86911cdd013e1f485a32a7a05044cd8af7265e14f42b3401980ce001c02c83ee800f019c02c801907d6001c02983b30472006422e8067009e274434a8439023e14bca10867d0d4e220c42b82650aca1e2a027c06700320a2c11c800700a60ecc22e808f032e013c44f814d0d8206ac2ac80b311061d2c10e835f06320a8c1bb832103c621fa0d5d2f927ce4b6497581e506ee4c8c263838f0c2d05361ba8e27113e0e5c08c879506be03d41c8841108c613fa027c0670032014c003808f051606ac3a5823105aa013c07388e70d36304a027c00708ba06ac11882cd2a72013c03380190e9604ec02981af009e05344d68e5c835f275c988820d035d08c603380190356001c1188433191908c6033823900a6001c29e86c108ba0064047828b032e06ac3a5831907662744353821d069a35649e2885725d61d3cadb41ab800e019c22e80190472014c047828b032e06ac1d98883213a10544e886a7052a1b0411882a1043a0ddc95e9230846308e436089d1270a087607385228357050403882e705c24cfc3a58883213a19341ae898a832f11740be84450a7614cc69a825305a6185a047c06700320a2c11c800700a60ecc3d4958d110642743fd82ab05420c4c360819702fa14ec2998849011d065e0a081d70e1d001e0038053101d001e22280670032016463d845d072e10240d580070e3e0c6c1be8563032e34d41f641ab888a05f41d980670032016463d845d03561894441874b05160c6c169837d1a6a065a0d5c01900ce19dc32381ab079a56320d5c2530baa358426a4053803211740338053022606ac39f831b058506ae033801908ba014c08983b30472149c20c80a9015619dc32381ea80a7019c00c805918f6014c003831b035606de222812e8357014c00c8067089e03b4054841903562da2029c3b3047200640338059015603b4441874b0832015c30183130a761b040d581150882014a0d5c78104a62d0a09dc5310009006618a8018822339f40f78e908133108c74340198462117403383df047204ec003831d063609640d580a9043a04440db82b90b3e4f5c12f862b06fa00641cb80ed0812026420980e90b6e0a6a12fcd3504be11142c5425f872e11cc27f421d8276001c18e81ab01520c6c11c953d0bde0b6c29285830156085422e825f04ea2c020d5c231035608741028004843b275c3a1813b07be0964003831d00ce0cec331877506c608742c0872c83571d0c09d8007063a0f7c12c823100ce0ffc0d585252a7a0d920d5c7171d823b64746828f0ed104ee11c83df0462019c09d899b0d821d0c18882a5047651d40d542a583ae0a92188c2390276266c360823100ce02ac0768cf3054a110418893170866006a152c8ff05490c46033826b109d090e1ce81150b1904ee22e8937009e04ec12180568277304c188845d126e013c1188067016604642b385ef0a7604ea188c3df0462019c0c5823b28ea1adc609423186222e341184365836e1dd2188c6010b4a0c541ef85e90ede4b2c18882390b9652d467f835301560ae44cd81d6862b0f7c0ff431199fe02ac4eb42318b4a000468a823907be07fc3b793d7296a33fc00482310156075c23682b980b2019c1f58259036e001c18d877501521cfc05582b884b313f44b78712836f001c18d806700b20c740db8259015200741bd8111050648c41f582b999fe213c5b4826b8cd2030a12cc067000e0c7418d837b02220a0c918833a836f019c02c821f07d2001c18d831d05060dec1f5859f27ae0be469a811124620e5c67f841309fe0066231801a800f0c4412c806700b20064135800703c2077c3be81b12a7a1dbca3a83b3036d09ae033805904d617540ef877d036209ac62d94850ede0f7c0dbc3a5040a083c0028833210906c61f581b70e95001e1bd958d0316001c12d85a50b9606c200cc0670032039c1888059041e152418a82b8803309640338059043e0dfca9e859f2a26006400683650b461dd402b83e886cb0a0c9a8959b06ca045a1bfc0e700ce01641f5874b06a3220c20c80ab0c2d0c46188806700b20ffc7538ea506fe3abc211866306a10dfe7528ea718b609ac1298e45084a016c58a8eab290a0f7c3b78ead1d4639ec33480370d6509aeac693c90315096606c806700b209641bf826b1d4a1524109820522861dbc843437f80ce016410f8c5b058652149658057015216842d2933d2b624d4469d818b27ce095497642c380ce01641f5844f0e9509ae13582b9062a0b0c234835196022fc218acb95104e01ec0308e8e85871dbc24383bb009a209a15cceaf042608140fc916b21221dbc878426b84d63abc8aa821303f2217c8b58cf321e109ae21186f91d4e2e541098cf322a1096606c806700b21dd419d89d704ea26dc4d8826b04b21b8a135c9b700ce016410f89b913ae316c11c89d10a6a04a43e2425988d209645ca876f0775096633182b910be18b48be8cf3038f48bc928416387fe0962033c39700ce071ca27803f1ba615540b184d4838f019c222803f072e129c11c808102e6007c4828cb9038e09ac18d90bb0a6509ae1cb84a7047202040b980f7088a00ec1f290bb015612dc9ca8810838f42ec26a4173883e1b82058c627072e129c39f83e507c232e418d80ab0192))) (q (ReplayFast.packedGroup 6 0x36ec6f88c5d080222220c3c0ed007202f406283db08ba0f9401e818d0b8a2e3471584731156061c13b85330d7a57540cb81190dea052c24141978a6609dc076803d034205fc23183b707b611741f2807f0072224c9d78e27015a56b427f81d3032e110408a815b1c35065e33582d7066a384a0c6c0ed03420f6c1f28b43031a03e426a8b69018f031c02b418d81da00e405e886d07ca03140d0817f007a118c1db83db08ba13fc1fe857b0ad615cc35386bd0e9a092c0c3c0c501da1c5c01e417585420ac407e4163895620ec1b68885012a53820a6cab7146e1c2c5b74147807a10e4338831d026b0e84071411f93ca1d1c3fe41118cee04165a18b48820310e43f240e3848a038c89f86f922a9038e42f86fd228d031e1258e270d8102663a38854810b1644340407b863a0c641ba8391098e0d7431a405b8d2e0a4418e403d8816021401e80eb1e9d00f601e80ad07c202148ca8fc3006a03041f291e10b1e00f403d8239010201fc24c841f02be456c02d875b0f1e269ca0391f1020a0e54428819880b7016c2dd8651258a23249819113085a21ac97591ee810b00f403d83e107ca03ac0568099010a2c5479f408580f60f9401e80eb015a02642dd808500e63bec33580350221021604083e508ba01ec01e80eb015a08e420f801f0132163c03f83ff080e2c5477d8f67006a057c5c68f3d03320214a2380a726ee183204ccf611fa6016c212815f104e09148b89213013201cc16883ff0fea0cf204cc5b50b8e4abc893408583b2081c3f7843d1e4500f6075804900f60f8411c83e500fe13540718099010a00f40638f611e5e3db479f85bb0cd607ec2c786130bc5031e21282450bd6063455e866b242d02168f08f4f222632c42dd8149031a07ec5318fc3018e0c8c042831d1116215201ec0e300be00f47b08f2f1e7e19ac413858f095e3daa01ec425048a0b6416f818d14d22af401e833c81330f9411c807b009213541ed80e300fe4efc04c40e38202047c212818d01c5047e0a9915a8203054c79e40e3848a29a43438abc8133135402480991952124c8f98b151ed902662ac80990f821f64191833501ce230a04cc67b217e0b143e0407b87b60f8422e83e500fe46bc6ed8ddd231646fc33580eb1e8e3c4c882807b009213540a48153031a3ed48a68ad90cf604d485f942705b609340c382ac80f70f6c1f291bf07c2462c8d780eb1e8e3c4c882866b047202040568499083e1eb47da91cb02be453443581350881018e0218e0c8093411403190290092102a039c05b14ed018e03181751cee20cc831814700c601ec0ba8e77006201cc0719543013240da071c05502c601ee03d80630202260478683dd206e1094122843480c7018c335905a80c7416c1d4811f00c6040407187dd0bb64fba031c11f20b6163c1d483ff08861ed493292c9006a3dfc82d806301c73c34355903707b6102a031c03901d6018c04493ef0aa2038a08fd05b1cee01ec01883ff02232eec95b4101881601ec1ed83e5206e416c58a80eb1e1901ee73b8031020220cc831840b0472047c1ec8111206e01ec4138147a90a41a208fce770752416c1f581c9013104461ec90370faa41a428b877a820339dc01883a9138e101c831840b047210d412286570202416c1f5858f281640342de820127a504061ec866d206e108c834404987c20f7c82d83d3206e411422e8e770f3e05a4024901f02020ecc43d904520c619946158fff05621012080c703077a3ffc2d48c2b0cca418a04cd40b2019023e1828bea80e711d411c851c80db2da426d80c50eed019e2f981ba80b30954abc404f969e201200cc80b155a06a44f780a7150e09bc539400d8e9619c4122800d002f0eec00b9087040a3a9200bc42321220814757400d8406083c00280991cf9000e00382670ada003400b801900060ed4441909d009e4e241a8404f87de08e4003828706c61bbc2ba804f18e206c4264807100da036405582b6809f0c6c4409417181e13e4346401987d61bdc3d54017801a001c133874b063a0c6c1718019002e1db40ef869f0dde15ec2ba869d0e2a1c840cf8367051a502c18f8c7b0051005e00c800704ce1d2c377857b0aea07a400b876d04521c841b381ad0945006600382670eda1a74164400d800e099c2bd85750ada563418e801904720fe434e8721059210641f593ff24e603b400681cd0f51006600382672b1a0c6c2b683ef0f56013c44180191d2a1e0435c82df098a0bfc1a08268809f001c133958d063a15ec2ba83f90c5a1c8200cc0070ada1eac1da826707de563418d857511063a54a828781098a00649ff927304d201cc4c24019872e11d42bf40078032001c033805907de0404033800700b20fbc1f485a3009e54f42f485b518b60ffc4279587015e023c20c826a811f131422187b3258a0f24047807b00c23a6a057c111040a147a047c4230785006602789d7003209d44df40539dae3b342458ec2809f001c1cb84a700ce001c02c83ef0bca0fa42d184110d32161c41f83b5043e091400c83970aaa102c35e8671088e17fc3e1956706720ccc195804f11f6014c40b884f119e0752029c3ef2a2617bcae993e701da02bc2ac404f831635942b74019800e0e5c253880b0e46019c003805907d20ed400c821f08160fa42198c5b2ace013c1f485a30bd215cca9e93d7129e) (q (ReplayFast.packedGroup 6 0xe641fa821b010e1ec4aa18430821b00cc016805b02a2009402a807902ba3dcc08683df27be0014ae882050382055c81e823b122904360a8802d02ba3dcc03c805b004a015481d887b042601d481e82b1023900b60a8802d02d640e2016c05b004e01e41f783e900660094016804b109e57442d1831b087203b462d93d7008a15845af88cf0b66550c888404b8b46012c26084a70aaa0502016c02700f20b1c16e82e502220434ae8802d27be338c0bb909c82230b9416e80270b46213c84e804b27be238408884f902ed04463888d27000e0ef2019c0330815043601a910725b64442019c05b02a200940868111026a01e40768055006606444678169029e0b1c0db802b0086213c01a414f90de0c6a088c10d07be016c0a8802500aa04d40a7831b058e061c8119005022200c401a418786360b1c18e83df05ba444c0c381f9006b015401a4187aba200c46d08177927633fa0b4c15d1f2d055e03e87312522408c80281c1061a156caa1903d07fe08ac9f4903e829f08e403c847700670f7c03c9023200a0444018954300fa05744a387311ee65214948803300e904d60a8805b021a17bc024411183f24012086c05b02a201e41f5810d00ce0122086c4450bb61534076804501a204bc42280bc80cf11745088075047209242d8823480b705a40a8901300f203b44678208806b1cd40f6403385220ad4158800510a2070c2ce859b23ba0f7c8c84025804a3b0c076815102ba40ac4678fb0804b00941f291a5006644fc01a81fb040e43fc00293bf072a46b436491aa806b00cc89f8025007a118c22e8239010201fc01a902b02923ec4042863b00ce50f48d691ab00b62d7a042c31b063a06dc04c4067807a009401a902b02923ec4019913f08c6117411c863b287a1b048d5805b9c4e130a01ac033227e00f40128463047200ec01a9403235900d6012845d007a3ec41f09185006a00cc89f83e5234a0edc2dc86c923561d041ca8189000a10f404286610cce46a440691a68067009401e84630472057c0a98fb1007640aa012c025234a468c01986cf235900ce01291a507ce468c03f805b235604341488111276e4f1c1ca9331192e3ec40028033010a198433391a900ce469a088c6db227d043602d91ab0d0600941f385ad007a1aa435682cb0dba111c22683a1227d016e01291a50daa468a012d1a3007a00940888fb100b6043400285a50af20acc8d5814f20561b2c8d693d705ca10e418d405ba3460f8c8c281111f62116c01a8025010201fc01e8dc52a261a242e788350046245400291a7045a016a088c025234601fc9ef8005021a4efca898689235a008c9d586cb2355043601283e321fe07bc0864025a27e00f409a93e1004a04448d44135a27e468c36c91aa804b168401e93e107c6468c0ab81350b964f6431186830ce600942c38227034104d609a91a282af23bc09ac6d32359044601e86dd088e1bfc8d3865d02ad04368c291a302223ec4086845508b246aca1e86dd27550436086800507ce00f48c28c25045608b48d380eb290a167c339854703b6104c3628cb7262e0e5c2a18af08223043400283e7007a46148d180ff08b6309411691a701d652142cf86730a8e076c3628cb724ee2bc2086c3e723464f7c0b08fb081f70cbc1f74097ab0a03b426a8045007a01fcaea8cb907c20f8c47285690ae6326426083fb09e2025c1c484a3011608a405580a70071025e07695d50aea0f8c04b8419000e044204bc0ed07c20114aea856909820fec2b983e3007a561426a8c93012e0dcc22380fb0c6d025e076803d0cee113201cc0c70cee2e34046880b01f600e40648854807303b403f808d018e19dc3f584f1021a49cc2ba83d701f6202c1228b8d0c02014411e80190c3e025c416803d088e00e418e831b004a224c44786a705ba4ebc07f8177026a074a0bbc0c7011a202c00c80ed0cee2e340cc84bb040e215209ac53902ee03b403f84210fae047c44c89e30f821b9c28884e0821b19dc11e809701da01fc416860100a22e34405803907ce04240868821063a22bc16e888e821b038c1d08893021a1e5a07dc4f10cee08f4076807f105a1fac300805110161b1428d847f115a0f9c25194010212038c08683a0818f0234076807f007a031c0628869105a03ec5c683731c5608f43b1927307e616a4357858709ae09dcaea813503a6061c3b58f2b0f322bba0c3c15502da0b5c23480f7070e35fa09aca5d033a29bc56684c50ed503ee06380c501da00f438b8b430a660892063c08d0d8a03b403f803912e2007c0b9841f018e2d0c61080fb14ba2e0c1aa819d026a2b2c566824715ad04d62258355033a2af42068ad681f71b745b440c78c6a0dcc36e876324e616a4319857b0d7a0ba43e0408d81da00e401e83e507b6118c07d801f012e05cc04684390c7618d4063408d88ba03b407d801f012e02340c0803d08c60edc1f2813509fe114c2b685750af6061c31980570e421c5a0c3c6770eb254ca09ac0ed01f6007c01c8173012e022c37683370ece07aa07dc0ed007a118c1db83db08ba0f9401c81a1017a05fc0c386770d2a187c5c68473047a03ec27f833709c6063207dc0c501f6114407a86a7275e23ec09a418d81da0f940c386770c0200e405e861f048a1a54062845d0dde1a9c37283e108ba01fc3eb811f1132278c3e085110a1a) (ReplayFast.packedGroup 6 0x55481f4075a496158495940538066012c1f793bf0d622e9c1f380b7004a4734883806103f6014c1c1807523a21cf492584c107f501d60fd86610015014e03f8084809702dc01980250096014c3a191d1085a03ac7a44053809600f404080b700a600142d2896d039a4f5c96580c50e2e02dc01982771c4e0694362830302de1104262857723d9014e03a804b016e017402982e51bd1014e262802500ea01842e383c90f464e1c05b803303de014c32282c70d8a1d0c0b78b5f23d9017601280610b8e13141e487a3270e0f8c05c84cb121e408c0f7805c8173131401284cb00c2171c1e4879b24ca0f8c05c847b232502e60308de9058e07bc029407580ea012c05b8033004a441c08680ef000a02e4244848b22220b9436140efa7be03ba086c155200902e61f190f90066441c04080b7004a043423a86f30172172c362816e821b0f8c87c80810ab202e42e487e908be03be0b08f96817300dc9539475221e442c22c822d0d2e0a4414b93591f2d01d605b804b007a01fc34485cf2a2651d4011840f0e2d012e019802d1d9a012c0aa8e6a80a7171c25a404b80660fa42d180b7005a00940138e930b8e0184029804b109e01d41e48489028221dc26084a680eb01843d1938700e9014e012802d0066009c74980610b8e0fa416382e50222014c25a40b7806600b4012803b07de102c76686711da610b4723816102aa394c4678e6a80d33b340b68ea6807701fc019803b0e8e02044058069008e03640db860e80d301fc019803b0e8e0204405831b036e00cc00c81a310162dd2023c081229e4cdc24880f12562133c20f403b90160e8418e914f092202b499b4033805a00ec76c8025005a00cc01d8e6b016e01a47538c7f08ba08e402a8463076e03b40a48e53008204bc05c80570232011c209887b0b3e029c2fa86730c6502e60a48e531c4e0ac43e0812509263b5c171884f10aa021405380d7069102de17d854080d33a9c735823901da01a40a48e5306320ac409d8cf3109d01a63608b5f1dad016e09283c0807700cc01d805b00d208e43608b5f22b2410c18d852b0a7602664bc8a6a80d300cc01d805b07ca01fc22e8239016e1b0404c91592086477c0a4820700d23f0205bc3e500ae0c6405b40998e8e013c284853b033a2b2c568810312f23dcc81d9013040e01a6158800480b708e4360875d02a6410a01dc03d08c6020403f8033025e00ec17d805b0c76389c1ba843900464f3c922805702ce575202dc3a10e8e183a01dc08100fe00cc01680550076016c04c8085006600f4012802d00aa016c04c803b0102118c09783e500fe117411c84b900d21d1c05c8447111a1ee205cc7fd0f821f5c44c80b9207641041038395000902e60a4812509260dbca5789e08133404c0a48f9e80d30f9405c405b807600f40408463025e0f9402d8069013202e602b831d016f53ac13c409987ca01fc22e8747013209e43fe939b22ad026603f874707ca11749d582b1000a1ff410391dc80d300ec01e808108c604bc1db83e500fe117437680c5088e01a43a3836724c656b400f84ff053a4eac1588701192e17d49df82db11820a3413081e10c2a25c2034c31d26b609e202dc03b007a0204231812f076e0f9403f845d0472016c37680c5088e190442a883b183602a41b68057008e0d1407985f50de21bec066863280b701fc04c845d063a1eec117403b807a0204231812f08ba18ec71384390046015ca75805b0076046405380a90c69016e1f28c972baa15d403485c4807714f401e8e2708c618ec22e807d032500ce22e82390066016c05b803d0102118c20f803b01ee02e47cf80ef025e043436f8e2706ea4fd40c9410d807a0edc03f845d047221543e0883b288e1412077c45d047212e40a0809d05261d4485b80ef0352040c58940ef93fa27dc50189fb13f21ad420140b9806602dc0758033016e020411c803d08c600ec1f2807f00b602e409780ef01320e82077c45d0dbe389c1ba93f50c721bd205cc0d90a66050205bc71b0835016e019802d00b6001413c83e501c1016e019845d047200b402a805b016e00f403f808107c2118c20f803b01ee115c10881fb21d202e40a082eb04661d44713811f0432095a05cc01d036e1fda05bccc71d4d016e11c83e5172a01c441c9513003a02da019c239005a0154012803307ca17bc2a5805b010e213a02dc2390a96015402d808782ee52d202dc2390a960f942f78e9300c20f7c75c8005116e03b44678e5300b61d940f68645058e3b4c0e8814e80eb11ac322824101ce3b4a02dc59d24ca4a443749406806700cc22e823900b600f403f8081083e118c078807502820b8464b808500fb18ec189853d0526130c31c8fbe80eb0edc231801d036e043c18d8c970a32019e1818b4880b700cc22e823907d603b40ac813b00d6233c04280670492044c29e830305f900ce01680550472152c22e921b046e0aec0194055830205fc0d08c7c80672e3402b8043047224ec0da81cd1106022c2b6856b12a602f478e8007003a05047138084805b009403c805b006600b4076810d00aa0fac033832f02fa064403a82491276220a02ac07901da01ac11c85ef00aa010c87094b5017224ec1c392ac80ab01e407688cf02d2171c0d9806b01820154ae8884f00fa00d4398872f058e1944962814308d60f2498180ef0a6a)))) (q (q (ReplayFast.packedGroup 6 0x14ec18188ab1c5634d458e827b19f213fa01bc00f013a1abc1a78555002206dc36080370872111c18b8b2d0c72229c02781a9030a45fa01bc4a70aaa00440db800f00ae1b0404e86af02320d3c4558037018a10cc18b8b2d086e00ee0278fa8806f1b0435781190e2e0c0c58e827b08823f8a007c34f013a11140be800f003e004414280bd018a0d8c01d80370e2e0de485b854f247235fc49d93af291e21b201bc03b001e004400f809d017a0d8c0db834f0872012c031831b1b3200da025c09d088a05f443684ff01f200da01dc00f0022007c04e803b017a0d8c06280ed036e0a141a785550d5e11140be84f509f611cc1fe8b3b196a024c3a7856b0ae633241bc819102ea4ffc06c871714fa00040a2824508463a9441991348077003c00f84a70aaa027401d83fd0bf203ac046403b8022129c04e844502fa00dc24e833701d6138a01bc011036e0a14357844502fa160c29d8327066e0c6c27f95ad08a21d444c5400f8aaa003c0408172801f003c1a78037088e15540168033013a0074357844502fa03b406a8465105a137402180db02b2544c2ef85e50bce1e0c27f84530d0a00ec978400f869e00dc2238555005a1abc007858309aa1b84198832706fa035404887cf0af615ac18d959c801f155400788771b961194076400f869e00dc2238555005a00cc04e801d0d5e0e6c0db80db001e02043e783fd02b215ec2b5857309ba010c2ef8d610d4e0b0401dc2fb0076012c04d80c310323f5a025cc0d042a23344688075123a098c5c7403b813a007406e40378aaa00b41a787170aaa00b40198037094e027400e86af018a039c04680d108ca02440d085730bfa4ffc43b84dd000204cc33483a2806f1554016834f0d5e11140be87170dda1c0427f869d08a500ce1a78021018a009438b402d8a76389c4e68142804b129c1a78555013a19bc04680d51059008623984a7069e155404e86af088a05f401084470ce619bc69b808d01a24ffc23281a102b1008631a86ed01be13fa002c3970aaa162c0118140800300ec0aa803300420f9c012803b00be00048e68153029216ec8a78fb7260622843d080050fe6081c2c885e30fb619848e8402180661b1401d81210e66009402f8001005a012c76683e302a605248c6914f1f6e4f7c0028037059e04a49df91070b8e07bc0104037800a00dc2ce8559078a1e6c93292911732501c1ff845502320a440e2822b09b9012e0aa803b80661b14016804b00a639ac3999039007605847b9805507c64f7c002805d200a4efca9382cf03fa0a0202ac04b00a600cc81c81611ee61b14399800107ce40ec4508005040e13145944053800200cc0168025004e014c7669107010200ec2e3806900e2475402a91cd03f6008435a8b2880ab014c019802d1d9a020401d806900020094013910700c2171c98187a3270e01542a580eb1e92021ca85817880a705840294071a80601a6362855502de21d46f484ac80a700b402980ed119e394a029c0ad007600cc0138f9700a607bc0fd80051f7216941ca93d71f7e1b2c7e040538002009401980271f2e01842e393030f464e1c01d86c5004211ac32282c704823ef49c5816f025a3f02025c033081600b4034804b1d4e453c01d8085266d012e019840b005a05b4766803b010a1e32000c0330096014c0008069a02605b481c400180a600cc36287330096000405b802500e201a400e80be80e312340a9914e80d315644fe819d14d5014e016804b00a602dc0198069010a01c499b914e810b020404286af09a24ac2042c0f1010201fc70a933f08ea1bcc9ac92b11c4e0a0c38b80c50e7101a6016804b006601a2038c16d0f190006016804b0066015400083e707de09e4038843f253901c661f821103ed000604280a7009600cc0168055012e00042c2865902da011a000c001006600b402a83e904a22e5484e80710b9e4e8204bc085009600b400280e1014e00cc1018046810b012c05b8033005a009404b80850172080c00240b98efe02e2042cea7010a03ac37c40b991060fa204bc03307ce220c13c40859d4e4554040924b039a1d0c13c4053807a3b62025c0cd0066012c1f7807f174e0f9c05b8053088a1abc253801d021e1ffc0738c970209014e01980530d8a05bc0668005009602dc04280e7012e572c01382cf0aee02e48e84097816e021404b80ef169200cc02586dd016e021407383e7012e4cec5a140ef8de223da042c03300960fbc02986c502de01fc5d3808501de00cc02583ef007a014c06680050d8a05bcae58027059e1f041c483870552008c3948281063206846f1816481df00cc05b804b07ce0fbc01e8053019a0014362816f174e00b402a924b09820fec27880ef2b96009ca1382cf07121f02077c03307de01fc5d3808580660214154802302822d7c167828123a9025e06680ef012e09dc648831c812f00cc02583ef019a03bc40a80eb09c6029c1f380b701ce025c0e940ef818a029c019804b07de2e9c1f380b70b52130407580ab0aaa0ebc06340cd8066012c1f78ba707ce22841ca85b11106130405586c50902324a03ac58916cd014e019804b07de2e9c1f380b700a600f403f93bf0e2e03144418c970109014e029803300960fbc9df8ba707ce02dc362807518620334172873280eb01d42b086c11c4e008c17281cf192e02e45038af88173) (q (ReplayFast.packedGroup 6 0x7c04380430096029c03e831d102101f6007834511ed012e007834516d1010e043807f001e1d1c5b488552b022d0c16b842300fa05248908fcf03de0ac4869401f800200f400780431b72007c1228439084610949088f5d1176415424987c0803f010caea807f03ca36e401e800f009610cc713801f011a2d0c02b8675057902362b985690c6202ac1b9401fabaa00f4219807f03ca389c5a883750aea003ca3588bb027e0b8429e801f248a25c40b386eb000e1bd2025c07f03ca36e400787c10fce4844249905528d60b847e7815f22d5010e000800f009636c42ec808d00860c6c0a0870704ee059c5a1811508824162021c04301d61d4a021c00f0282010c06c818308d22d34605408d807a091421c831b084603648b5404b8002012c043c245084610940758f5c80970784011800100fe003c3e0808716862da41cf883b00ae012c9df92af0ce9012e0078b4311ee2da41cf807f10762f54183805722d64574211804a810f008c0078001010e01f442a88f700f611a4a35815305ad021e1bd872903420784011800100fe00f400793bf0e2e157c18e828d0e8e185446c407d801e1f0403f807d28d6021c5b4839f10762f54183901722d6049c413408785ae054c29f407d801e07d403dc39f01521f3203bc06328e901d607d83ea80e30bbc1ab4067801e248407640638aea001c1b940618c5e02ac318405f8b3e003c19182c50e0e01dc1bb925703361a4202ec3ef07e20eb4a0585a90ac1009e0768089001e069c467840b00ba1c8c2aa84cf12a212ac508802707e219cc3bd81c70c690176362840b01da022400781a700d6233ca72814108322844011837b12a21c4401386ff0e2e07c492886730329015601393bf1619012e2628c2c808b2af40d18bf080870c6c00780d916d2148442a87c10a2a125a01dc00f044100de0048669208500ce3608c21022a110411f8008805b2d7c010802b85ae410a010c52b013100765658ad10a1e040c4c98a9728ce15f200dc0ed073a002435086690001004631a8056801f00440d4800f0a9a00441c1801b0e2e031404e830a80370044007854d013a1abc223801b003a06a41878a4f083a297a00ec00f014a06dc00883830e460274027401b801e153422380110c7e1c8c05281b7097202743578b4f03520c3c5298403148d0046007863f0e4602940db86c10a9a007400880e70ce219bc1b48439100a006c00780a50e460e5c04e844502fa03b41f58465082200842c1870f066e5022010c63f00ae0e5c35792b10371004600780a5036e1534391809d003a1abc00880210866189c181838b025615dc3e98c45011e0ee2010c011001e1c8c05281b70d82007455188050cae006c07680d503ca036418d8eb32b2e43d200dc01d01622c6a008c00f0e4602940db86c10022201406c831b22f50046007863f0e4602940db86c1013a0074357862706061104303802b19720f9489681fb2421003e00784ab003a006c1bc801101ce202c21c9509177217b402b401180360de400784ab013a1abc00880210a9e00b421c85d72a1217b49bb84c305263f72016c01b0022019a015c3030a1600f2010c01100360c0c010880b1691008600d854f06f214cc29d800f09560274357844504720edc1c985ed2a1a015c31c88a30c6a01f4122803309860a4c2118fb28023006c29980d1139a003c04e802b006e008401d80110146010c11c83b7005a0e4c05d805700f6213c1228033084602ba021c037003600841818533003a1abc4058afb2b0e132c622403b803600dc010853301a20de429d800f013a00740db884d017a244c4378621076e1d7cac34037803603ac299402b803614cc06883030a76003c04e86af005600f404083b7087206dc42692b108821b047ef8161240500ae4e6853b003a008402595852a261d2a010c53301a227341bc853b013a1abc0be804326de2e3442680bd29ca015c49d92448037003c255801d00420edc01e80ed006e00ec16381b70056010c051801b0c6a34dc1228033177200046b0804500a702bc211804b809607e4102907c80973a1c0f78e9a808b000401e804508464414aa18eca808b00f48e3912f006a3bd200dc00f00420edc01e803b036e028c021804501da00dc46782390956027402b804b25e20b8402980331232006c04d8fda803700f400d8a0503522332029c5c3003620a2025c02100ae00ec00784e902fa1abc00e84ab076e00f407680d1006e064446781b70086028c0258c9f008a08e404e9565055e4ffc41783eb26a21a9c2bd81cb037d012e19582291ab2123c949403b801e00841db803d01da00dc467819101aa034411c84e9013a00740be88a3028603dc01d805708fa012c07386c10b86013c1a983a2809719e42fd81ca80771fac1e340378b060df418d800f00420edc01e82390b060df404e80d9006e1b040278151203900de02783aa806700f411c83d307b22462010c033004200dc18d846f01b2575a01bc02101d61352010c02100670e6c0db8139010228f2010c4450d4a003c25584e5013a00743578021026204dc5ef831b01b20094040926308ca20b427184b706624e549ad819301920f740a340258a2603b2010c09d0d5e21dc958831b009e1b0406c802102c24592010c6c10075003e253834f013a1abc222817d001e015c08c8473006e00840198025018a) (ReplayFast.packedGroup 6 0x3c3e08141098a1c24368845d113100b60078b2d0e8e0c3c1828b55153900ae00c800f005208e41ec8141000229f4015815110864042015ce670cc60452014c025042d007e0088005003203b4007824506360364021839f0aaa1f040a0892b14fa000421180648023001400c80ed01ae004433b867b088e03b4044800f003e11741d680270052253c0858b80803f1804028807508e603b40078bbf023e08e423183b709421f049ff85752aca50d43df84ff12f2114c07a8f7a8023001400c800f002211d411c87230aaa133c37983f1075a23643ff8bfb16d100460078141003200442778151009100460078141000a1f0400c80ed01ae1b0438b8011062e1d1c5b4804f0c1200aa008c0c50956001400c80ed01ae003c53e8011107625ec596874b08d223da008c00f16d205341878468800b090400c800f064610e421982a9004609dc0028011005a0504360801d003e1c3c9c28118805b03b404482390e460eb405e401f8032003c0a086c1003a1c3c08c82b5003e0104ad684dd1a4e001a00fc6c1028200b45a4401d801e14240ce8ad1049e09b400e4011804603b406b839f1076342a002c27700460aa419184330872006407680d7003e017ca68833906564c24002839f014210bc2aa801129c9001621c8433003203b4007800500661c8c05283bf0d8224ac3c2803927be046415a95ad0486349c0038b5e8073253c07e83df139100ce3e884dd0265007e0118cf301d9001600283848033007c01c80eb0032008c2664019803e0f9401f86f309e2003c1cf8555007214f4a35807f074e0d7c41d83e30d76069400c803d08664c5c38983dd0002544c02293cf17261b04019865b02560022022c0f3070e0c6446089c105f100fe01c801f001e069400c803d08664c5c1f183e50d761c4c3e8803f0b96002436283dd02de173c000808101d6105c12e895912be0bcc21285eb20b900fe00c800f003e00e40d283e307ca1aec01e8433262e1c4c3e88081254e07f407580bd09ba022c90082f323fa05847ea40398032007c0078039007601dc42a403b8152082a01cc019003e0f7400083e50d760f8c040807f007a003c38988d90e2e058c4334019803e0f941ee803d00fe003c21c8019008a1d1c01d401f80fe00f4007801f07b600e4939803f088e10e400c804b014e02a45da404b801e068c5ba403f803e01fc01c9273001e00fc025837300c602a442a404b809600fc00f807f007249cc040800f1686058c5b4404b807e007c1ed84d6807f007c03f803924e615cc2b483db0d760f5c01e843300e6018438980eb018d00e600f83db001e1c8c2aa84cf079600e401f804b068e389c1ad803d095613ac23a808100fe38ac17686bf161a25a409e928113160d2c1c38772809716fc01fc01f07b611d4379803d001e10e401f40398aaa12ac00f83db08ea1bcc267803d001e00e421c80190c720c740ce81a30d8d00e6391801f07b611d43798555001e00e446c885516d22d0ca75827900aa325a01cc4750de6133c08c855509561c8c007814b0c72012c58e80391f920f440aa8f7a8097003c5a1863504ee0bcc51d920e80732c747e88fc90d9e3f8a00fc03d0102007c11c8723099e1b141f383f302121ccc0b7936f168601a404287ad0d162d2200fc04b0072389c360800f02820d6c0398695003e0004040807f00f20ddc39481a1112605fc3358b49022a11040fd815b1a464a2c805407985e632e43358b49022a07ec8044039809601cc01e84330d2a007c000800f00f201ec13b82f3007218e40a5807d163a3f7201cc04b00f609dc039807f001e125404f80390b6e20b203dc079009601cc01e84330d2a007c000800f1e4a01ec04382a9013e22ec31a87d11081021e0078639029601f45a48b1d040e3e3a03ec65f147501ee03c804b00e600f42198695003e031c0cc809f0c72081c37a4079809601cc34a800f29420464154809f0b6e031a039c03d08661a5403f800f073e029c683883b0ab24d6c054853d002218e4075863528d606645a18325098a09ec283404b8096000403f8043073e20ec022839f00fe20ec0c183451fb20c745a68bf101d6217a025c01f0002003c02580730cd62da2039c04b003e000403f8079001e0e7c053883b26b601cc03d845d02e101ce0b0815500fa19ac039407d9fde51ac7c2407ba36a42ac32f8073840e23da025c07f00860e7c41d804587420c7407580e28087003c5c0403f803200ee0ce81a3146d007e000801f2376198c01d803f048a109c0758f42807f01fc00788f716d20e7c053883b26b62f548568325037a068c5b2403b8002007c8dd8663001e1a5401d8023066a0bcc817946b0a7900ee0a08115205d007e000803d010201fc007801f010e00ec219803f0086448482a815302aa05248b591f71f9e11741db801124c656b408c817503ba434c0f780208023029c41d80a90021010e01e843300fe108c021839f014e341c41d8559015218d45a1861c8087108c00781070fb100fe01e803b0866000400f8087001e51ac0a0853d0046389c45d80c707fe027c0a586391ebe448c90785c100e500ee000801f010e01fc007804328d6050409f80f9008a108c2128fcf1006012c7ae815f23ee1d1c45d916b2782215446c952b007e00ec3518954808b003cac0807b16860112025cfcf02be0c748b540438002))) (q (ReplayFast.packedGroup 6 0x15c37986c5081602540058001073e15542ac80a70006003c4188d03288e1c4436b87770e82002417b8342801702a40024001800a02a4002800d0cae0e7c2aa8559000601c4000866f0ce2002c03f883b063a0e8402b80eb098a0bc2005c003073e155403880ed07de0fac0ac845d00ae0ef43a385690ad6035c32a4001800600141cf855500e200f40058003007a03b4007808900b2102c002800d073e155403880010ab2029c33683df00ae1d1c32180d700d603fc9c1942100220bd401285ae80230c6c06c897920321124419900e801b0e7c2aa8003001e0b1426980a908724e0c01e874924da508403393ad06ea079a002c003001e001402182c50872202c9c1803d0e92019c0d283df03fe56fa005c0750cf90016002800f00064934005800710a9002e0058003001e2364036800100e254b411c84a88017000c92680e7001e215404188d900da00041ee85d307b654b48ec91cf03f608440aa910b008e4abc81e40058006003c073924b249a090438382a906ee008c13b924724ae00140758db5044625c43918083028200745a48021006d001600180e700464934923827705521c1c120800f000a1b1400584750e460e14258400b801e050400e8806800b000c92580e70e0e09dc92b8023249a491c1548241001e08e40a0801d0066006c0038b488007003c00c80ed0112000c074806f000a01d433b800b05e6002c00c80ed0112003c00180e900de00141f7807500ae2d0c33b80a908ce1d5a005c01901da0224007800301d201bc00283ef00ea015c22e8b430cee0a9c0d395790b6e29f400b81170562029c054959508ce29bc31e88c4800b0064076800f00060a9c04481a72af203a42db8005001a002c0698017047211749ef81170ab2260c71386c112f2007a005c011001a0e0c002801901da0224007800301d2013415381a72af216dc179839f0a7a15549ef83350aee1314013811b08ba561c368800b200d009e0078003001a0044179839f0aaa0cd40548757003203b404481a71c4e119c01d86c1025600da008c00d001e06941c1801901da022400180e900de000402681a72af2195c12284390bae09f40678011015249b438c85590a6e0dd44bc801f0846400c0bd8fee803f3fe4738900920ce07cc5af40118032003c00681a50872033c08082450cae03b4044800301d201bc000804d054e069cabc85b72b7e045c1ff84430f6619440298011002f03940a884708023108c32283091d21003602180110032001400b8cff06360b1c18e85e5048a03b4044800f000603a403782a7034e55e41cf89730aaa10bc3e0801f05be003401380291ff239c4804802f03de00d2014c15109263bca013c0252065003600c80ed0112003c00180e900de00040d39579084600948109003001a39a2012c1250691007e94786bd0c55005e0538042802300640768089001e000c074806f0002004405380ab11b1004600780030fce00640768089001e000c074806f0002005c46c8005034e16dc069801108ba306c01d9594802f00640768089001e000c074806f054e069c2db87230152087c3e08117172e016c0724011803203b4044800f0006069c3bb86351dd6054482e400d8062550a002c01901da0224007800301d201340d39579000a0e4c21c8433279e06946f4931719fe19fc23c8242800b00640768089001e000c0d38a7d0fce00640768089001e000c0d3957914fa00341988327000a566c074806f00020a9c2db82450702108c17a8a6504721174a068d1d057e029c08b400d803203b4044800f000603a40378001034e55e400680051c5229f4008824501b2108c0134011803203b4044800f0006069cabc800d000a38a406c802a801b00640768089001e000c0d3839308724fd41798a7c800b00640768089001e000c0d380e907422e44014845d1305000e001801106f6011411c800d003203b406b800f027e0a244758039119e001400b87470602215430795811af6007a00bc01106f600340018239003203b406b800f027e05fc1448233000a0e8402b845d008a0f642cf80250316005c122953c804b003c42a803b11fa19cc395400d800608e4022801106f6001400c80ed01ae10a40168a7d04b6000401c81e1001a091421180250742009e80881511d490096008837b008a0064076842904b6078400180d7047200b401c8005000200342f38783048a003c3a384c910aa183c00fccff002d0036007947500ae1d1c01f885480070114008837b000a006407680d7001e102c35d8027009e096c02581e10e8e215400f80cb099233fc1d2802525ea0034001806c801b179c24286b9005a0032012c019008a0092027c0450022006407680250851012e022800500320e84014402788160114008837b003203b4013842904b601742e78914808b001400c80ed01ae0c743a38042807f000c46c4039800a006407680d700ea015c3a3801e805b0dec9399275094a0ce4415401f801e19dc1104011803e0044002801901da035c007802d00560c5c3a3803916ba003c00f8005003203b406b8011005a00ac18b87472b0200fc3e08535098a05045b485df02521ad4368845d113224c4a4b403f800a16fa01cc00f16d2560400c80ed018214e40ce81a3144e048c1b8818f0eaa1e9401c87230aaa278c03685010e4900e60d1819d144e048c00c80ed0182) (q (ReplayFast.packedGroup 4 0x441b589970bc200542198463000e473424f8771083210d2003c0010026005c001800d04ce266c19f8007262e10d419691ce802b004c006801706ea49b2008c013001a13141af801706ea0e44000800313ae003c23191d1086a02cc00889a2801f000422283290002039c0098017001e00544d18001132e000413889d6802f000423a844515fa0022009c00108ea2742008c271132d003e713800c801300244bc800113a1002636081412086000c00089d70cd6198c334905920ce48fc00440038002000c00585f70872003c009838d023215740088639175d004e001800b08720ddc437401180064fe4005400f8202002a006c001088a203a005c0010016203a001c00100060274222800d0c52189c28c870d08720e4c1bc844b1c46043c205886f0bda004c08c8639001e09fc4d189c7135a15744ba842b1329003e1f28f2509be14b2006c0030017000404e84bc800b00043c84003800610e41c980050c920d7c2ac839106ea152c4bc8048800b00041944003901e000600180050002002c006874700fe03b406b80e68017002c00087f50005003600280010006039c006849b00460c62006c057001600040018005073e1554038800d07de145c26b400d80060004002805724960284005839f0aaa01c400683bd0e860f9a006c07f000a) (ReplayFast.packedGroup 3 0xe1254000800b001210cc4ec8005000602d4713829f12e9000e00080030016002421989d9000a271c4eb8605139e1a4c286881d0e4e132c4d78943132d0026000800b001a27641b0954f000e0004005800d13b21c3400482390aa500360008003000a271c4eb86050fca273c349850d103e1e9c3c489ca800b000c000800d13ae001405982731345003600089bf0e46001c000800d0c762762006c00113a2003c4e7800d12ea14f405980ff0532268a007c0070929002600081d7001100361ac8246800f000422283290002004c00684c50006275c007853d0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39939 : (runProg 6 (evenMask 217) (s39939,get4 s39939 0) p39939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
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
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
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
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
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
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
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
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u6 := (R u70 Z247 70)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,Z7321,(R u1 Z3 1)⟩,⟨Z999,(R Z5084 u84 84),Z7825,Z999⟩,⟨Z1925,Z5739,Z1925,Z1925⟩,⟨Z2734,Z6638,Z2734,Z2734⟩⟩,⟨⟨(R u100 Z180 100),(R Z4190 u84 84),Z7499,(R u100 Z180 100)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2185,Z6002,Z2185,Z2185⟩,⟨(R u49 Z2895 49),Z6799,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z471 12),Z4446,Z7601,(R u12 Z471 12)⟩,⟨(R u60 Z1420 60),(R Z5347 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z6242,Z2329,Z2329⟩,⟨Z3196,Z7057,Z3196,Z3196⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4777 u8 8),(R Z7731 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1604 u127 127),(R (R Z5502 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2518 113),Z6500,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,Z7202,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,Z7353,(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5122,(R Z7850 u64 64),(R u93 Z1077 93)⟩,⟨Z1980,(R (R Z5813 u63 63) u127 127),Z1980,Z1980⟩,⟨Z2774,Z6676,Z2774,Z2774⟩⟩,⟨⟨(R u70 Z284 70),Z4240,Z7527,(R u70 Z284 70)⟩,⟨Z1335,Z5254,Z1335,Z1335⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨Z2989,(R Z6817 u64 64),Z2989,Z2989⟩⟩,⟨⟨Z512,(R (R Z4551 u63 63) u127 127),Z7619,Z512⟩,⟨(R u29 Z1473 29),(R Z5385 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),Z6287,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z7092,Z3319,Z3319⟩⟩,⟨⟨(R u16 Z781 16),(R Z4811 u8 8),Z7763,(R u16 Z781 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2550 113),(R Z6538 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3649,Z7241,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4023 u8 8),(R Z7374 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1148,(R Z5166 u103 103),Z1148,Z1148⟩,⟨(R (R Z2055 u8 8) u36 36),(R (R Z5846 u63 63) u127 127),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2810,(R Z6708 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z300,(R Z4288 u84 84),(R Z7544 u104 104),Z300⟩,⟨Z1357,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1357,Z1357⟩,⟨(R u60 Z2248 60),Z6154,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6847 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4644 u103 103),Z7698,(R Z561 u76 76)⟩,⟨(R u93 Z1497 93),(R Z5408 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6382,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3388,Z7138,Z3388,Z3388⟩⟩,⟨⟨Z906,(R (R Z4868 u8 8) u103 103),Z7788,Z906⟩,⟨Z1782,Z5623,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R Z6566 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3715,(R Z7270 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4146,Z7390,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),(R Z5193 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,Z5960,Z2156,Z2156⟩,⟨(R u24 Z2847 24),(R Z6763 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z348 u103 103),Z4342,Z7564,(R Z348 u103 103)⟩,⟨Z1394,(R Z5318 u84 84),Z1394,Z1394⟩,⟨(R u45 Z2312 45),Z6200,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6867,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4714,Z7714,(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1530 93),Z5457,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2494 49),Z6422,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3496,(R Z7162 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z980,Z5062,(R (R Z7807 u64 64) u104 104),Z980⟩,⟨(R u100 Z1859 100),(R Z5681 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u60 Z2646 60),(R Z6603 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3762,(R Z7289 u64 64),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3859,Z7328,(R u1 Z8 1)⟩,⟨Z1003,Z5093,Z7834,Z1003⟩,⟨(R Z1946 u6 6),Z5748,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2750,(R Z6650 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4210,(R Z7514 u104 104),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u93 Z1292 93),Z5224,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6803,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R (R Z4466 u63 63) u127 127),(R Z7606 u104 104),Z491⟩,⟨(R u60 Z1428 60),(R Z5354 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2333 45),Z6260,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3208,Z7064,Z3208,Z3208⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4784 u8 8) u84 84),Z7739,(R Z720 u80 80)⟩,⟨Z1645,(R Z5524 u103 103),Z1645,Z1645⟩,⟨Z2522,Z6510,Z2522,Z2522⟩,⟨Z3595,Z7208,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3946,(R Z7361 u64 64),(R u65 Z34 65)⟩,⟨Z1091,(R (R Z5137 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1993,(R (R (R Z5822 u63 63) u103 103) u127 127),Z1993,Z1993⟩,⟨Z2778,Z6682,Z2778,Z2778⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4251 u63 63) u127 127),(R Z7531 u104 104),(R u70 Z288 70)⟩,⟨Z1343,Z5262,Z1343,Z1343⟩,⟨Z2233,Z6128,Z2233,Z2233⟩,⟨(R Z2994 u124 124),Z6832,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u12 Z522 12),Z4596,Z7625,(R u12 Z522 12)⟩,⟨(R u93 Z1485 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),Z6352,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,(R Z7099 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z7772 u104 104),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1712,Z5573,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z6543,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3677,Z7246,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4046 u8 8) u63 63) u127 127),Z7378,(R u65 Z70 65)⟩,⟨Z1167,Z5173,Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z5856 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2820,Z6746,Z2820,Z2820⟩⟩,⟨⟨(R Z322 u8 8),(R Z4298 u84 84),Z7548,(R Z322 u8 8)⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u12 Z2255 12),Z6162,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3054 60),Z6854,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4666,Z7702,(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1502 29),(R (R (R Z5414 u63 63) u84 84) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z6390,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3433,(R Z7145 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4879 u8 8) u103 103),(R Z7795 u64 64),(R Z930 u84 84)⟩,⟨(R Z1789 u36 36),(R (R Z5637 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2602 113),Z6576,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3722,Z7275,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4160 u103 103),(R Z7394 u64 64),(R u65 Z118 65)⟩,⟨(R u24 Z1206 24),(R (R Z5200 u84 84) u103 103),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2160,Z5974,Z2160,Z2160⟩,⟨(R u24 Z2856 24),Z6770,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z352 u103 103),Z4362,(R Z7580 u104 104),(R Z352 u103 103)⟩,⟨Z1402,(R (R (R Z5326 u63 63) u84 84) u127 127),Z1402,Z1402⟩,⟨(R u109 Z2316 109),Z6208,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6873 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z4732 u63 63) u127 127),Z7718,(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1534 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6430,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,Z7167,Z3505,Z3505⟩⟩,⟨⟨(R Z985 u84 84),Z5068,(R (R Z7811 u64 64) u104 104),(R Z985 u84 84)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R Z5701 u63 63) u127 127),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6610 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3767,Z7307,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,Z7344,(R u65 Z21 65)⟩,⟨(R u24 Z1007 24),Z5100,Z7838,(R u24 Z1007 24)⟩,⟨(R u70 Z1957 70),(R (R (R Z5795 u63 63) u103 103) u127 127),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2763,Z6658,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z233 65),(R Z4223 u103 103),Z7518,(R u65 Z233 65)⟩,⟨Z1307,(R Z5239 u103 103),Z1307,Z1307⟩,⟨Z2205,Z6018,Z2205,Z2205⟩,⟨(R u60 Z2947 60),Z6809,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z503,(R (R Z4512 u63 63) u127 127),(R Z7610 u104 104),Z503⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5364 u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2337 45),Z6270,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3306,Z7084,Z3306,Z3306⟩⟩,⟨⟨Z767,(R (R Z4793 u8 8) u84 84),(R Z7745 u104 104),Z767⟩,⟨(R (R Z1656 u80 80) u88 88),Z5537,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6518,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3633,(R Z7214 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u8 8),Z7365,(R u1 Z39 1)⟩,⟨(R u70 Z1127 70),Z5142,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2001,(R Z5828 u103 103),Z2001,Z2001⟩,⟨Z2782,Z6690,Z2782,Z2782⟩⟩,⟨⟨(R u70 Z292 70),(R Z4258 u84 84),Z7536,(R u70 Z292 70)⟩,⟨Z1347,Z5281,Z1347,Z1347⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨Z2999,Z6836,Z2999,Z2999⟩⟩,⟨⟨Z551,Z4616,(R Z7631 u64 64),Z551⟩,⟨(R u93 Z1489 93),(R Z5397 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6368,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3352,Z7119,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4838 u8 8),Z7776,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u100 Z1749 100),(R (R Z5580 u63 63) u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2558 113),Z6550,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3688,(R Z7257 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4126 u84 84),(R Z7382 u64 64),(R u1 Z90 1)⟩,⟨Z1191,Z5179,Z1191,Z1191⟩,⟨(R u109 Z2128 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6753,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z328,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7552,Z328⟩,⟨Z1384,(R (R Z5302 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u100 Z2270 100),Z6178,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3061 60),(R Z6858 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4674,(R Z7706 u104 104),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1506 29),Z5434,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6400 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3458,Z7152,Z3458,Z3458⟩⟩,⟨⟨Z934,(R (R (R Z4893 u8 8) u63 63) u127 127),(R Z7799 u104 104),Z934⟩,⟨(R Z1817 u103 103),(R (R Z5646 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6584,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3737,Z7280,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,Z7491,(R u65 Z128 65)⟩,⟨(R u24 Z1214 24),(R Z5206 u84 84),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2166,Z5986,Z2166,Z2166⟩,⟨Z2871,Z6775,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z434 65),Z4378,Z7584,(R u65 Z434 65)⟩,⟨Z1408,(R Z5333 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2320 109),Z6216,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6877 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4761 u8 8),(R Z7722 u64 64),(R u12 Z589 12)⟩,⟨(R u29 Z1565 29),(R Z5484 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2510 113),Z6438,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩,⟨⟨Z991,(R Z5073 u84 84),(R (R Z7816 u64 64) u104 104),Z991⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5728 u103 103),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u49 Z2688 49),(R Z6620 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3795,(R Z7312 u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,Z7348,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),(R (R Z5114 u63 63) u127 127),Z7843,(R u29 Z1044 29)⟩,⟨(R u70 Z1969 70),(R (R Z5806 u63 63) u127 127),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨(R u70 Z277 70),Z4232,Z7522,(R u70 Z277 70)⟩,⟨Z1328,Z5245,Z1328,Z1328⟩,⟨Z2219,(R Z6026 u64 64),Z2219,Z2219⟩,⟨Z2965,Z6813,Z2965,Z2965⟩⟩,⟨⟨(R Z508 u76 76),Z4528,Z7615,(R Z508 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5371 u84 84),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z6278,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7088,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4799 u8 8),Z7755,(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5559 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6530 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3642,Z7220,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4006 u8 8),(R Z7370 u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1139,Z5158,Z1139,Z1139⟩,⟨Z2044,(R (R (R Z5837 u63 63) u103 103) u127 127),Z2044,Z2044⟩,⟨Z2786,(R Z6698 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u70 Z296 70),(R Z4278 u84 84),(R Z7540 u104 104),(R u70 Z296 70)⟩,⟨Z1353,(R Z5286 u103 103),Z1353,Z1353⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨Z3041,(R Z6840 u104 104),Z3041,Z3041⟩⟩,⟨⟨Z557,(R Z4627 u103 103),Z7691,Z557⟩,⟨(R u93 Z1493 93),(R (R (R Z5402 u63 63) u84 84) u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2397 45),(R Z6372 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3363,Z7124,Z3363,Z3363⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4852 u8 8),Z7782,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1753 100),Z5601,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2577 49),Z6558,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3696,(R Z7266 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4136,Z7386,(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R Z5923 u104 104),Z2150,Z2150⟩,⟨Z2841,Z6759,Z2841,Z2841⟩⟩,⟨⟨Z334,Z4318,(R Z7556 u64 64),Z334⟩,⟨Z1390,(R (R Z5309 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u45 Z2298 45),Z6192,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3068 60),(R (R Z6862 u64 64) u104 104),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4702,(R Z7710 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1510 29),Z5441,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6414,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3464,Z7156,Z3464,Z3464⟩⟩,⟨⟨Z959,(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z7803 u104 104),Z959⟩,⟨(R u100 Z1852 100),Z5657,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2616 113),Z6596,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,Z7285,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,Z4184,Z7495,Z141⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5211,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2178,Z5994,Z2178,Z2178⟩,⟨(R (R Z2890 u88 88) u104 104),Z6793,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4416,(R Z7589 u104 104),(R u65 Z447 65)⟩,⟨Z1412,(R (R (R Z5339 u63 63) u84 84) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z6224,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),Z7050,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4769 u8 8),Z7727,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1582 93),Z5495,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6448 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3570,Z7184,Z3570,Z3570⟩⟩,⟨⟨(R u24 Z995 24),(R Z5077 u84 84),Z7820,(R u24 Z995 24)⟩,⟨(R u109 Z1906 109),Z5734,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z6630,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3813,Z7316,Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7323,(R u1 Z4 1)⟩,⟨(R u24 Z1000 24),(R Z5086 u84 84),Z7828,(R u24 Z1000 24)⟩,⟨Z1930,(R (R Z5742 u63 63) u127 127),Z1930,Z1930⟩,⟨Z2742,Z6640,Z2742,Z2742⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4192 u84 84),(R Z7500 u64 64),(R (R Z188 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z5218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,Z6004,Z2186,Z2186⟩,⟨(R u113 Z2921 113),Z6800,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4450,Z7603,(R u12 Z472 12)⟩,⟨(R u60 Z1422 60),(R Z5350 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2330 45),Z6244,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3198,Z7059,Z3198,Z3198⟩⟩,⟨⟨Z671,(R Z4779 u8 8),(R Z7732 u64 64),Z671⟩,⟨Z1606,(R (R Z5505 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z6504 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,Z7204,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R Z7354 u104 104),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5125,(R Z7851 u64 64),(R u93 Z1082 93)⟩,⟨Z1983,(R (R Z5816 u63 63) u127 127),Z1983,Z1983⟩,⟨Z2775,Z6678,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z285 70),Z4246,Z7528,(R u70 Z285 70)⟩,⟨Z1336,(R (R Z5257 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2225,Z6116,Z2225,Z2225⟩,⟨Z2990,Z6829,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4552 u63 63) u127 127),Z7620,(R u12 Z518 12)⟩,⟨(R u29 Z1477 29),(R Z5386 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2362 109),Z6288,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,Z7093,Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z7769 u104 104),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5568,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2551 113),(R Z6540 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4034 u8 8),(R Z7375 u104 104),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z1154 24),(R Z5168 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2056 u8 8) u36 36),Z5848,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨(R Z2811 u63 63),(R Z6712 u64 64),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨Z316,(R Z4290 u84 84),(R (R Z7545 u64 64) u104 104),Z316⟩,⟨Z1358,Z5292,Z1358,Z1358⟩,⟨(R u12 Z2249 12),Z6156,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3049 u124 124),(R Z6848 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4647 u63 63) u103 103) u127 127),Z7699,(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5410 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6384,Z2435,Z2435⟩,⟨Z3390,Z7139,Z3390,Z3390⟩⟩,⟨⟨Z907,(R Z4872 u8 8),Z7789,Z907⟩,⟨(R Z1786 u36 36),(R (R Z5624 u63 63) u127 127),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2589 49),(R Z6568 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3716,(R (R Z7271 u64 64) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4147,(R Z7391 u64 64),(R u65 Z115 65)⟩,⟨(R u24 Z1202 24),(R Z5194 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2157,Z5962,Z2157,Z2157⟩,⟨(R u24 Z2850 24),Z6765,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z349 u103 103),Z4346,(R Z7565 u64 64),(R Z349 u103 103)⟩,⟨Z1395,(R Z5322 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2313 109),(R Z6202 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6868 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4719 u63 63) u127 127),Z7715,(R u12 Z579 12)⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2495 49),Z6424,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3498,Z7164,Z3498,Z3498⟩⟩,⟨⟨Z981,Z5064,(R Z7808 u104 104),Z981⟩,⟨(R u100 Z1860 100),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2651 u36 36),(R Z6604 u104 104),(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3763,Z7290,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7330,(R u1 Z18 1)⟩,⟨Z1004,Z5096,Z7835,Z1004⟩,⟨(R Z1948 u6 6),(R (R Z5749 u63 63) u127 127),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2754,(R Z6652 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4212,Z7515,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u93 Z1293 93),(R Z5227 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z6012,Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z6804,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,(R (R Z4468 u63 63) u127 127),(R Z7607 u104 104),Z492⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5357 u84 84),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2334 45),(R Z6262 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3209,Z7066,Z3209,Z3209⟩⟩,⟨⟨Z724,(R (R Z4785 u8 8) u84 84),(R Z7740 u64 64),Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5531 u63 63) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6512,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7209,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,(R Z3978 u8 8),(R Z7362 u104 104),Z35⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨Z1994,(R Z5823 u103 103),Z1994,Z1994⟩,⟨Z2779,Z6683,Z2779,Z2779⟩⟩,⟨⟨(R u70 Z289 70),(R (R Z4252 u63 63) u127 127),Z7532,(R u70 Z289 70)⟩,⟨Z1344,Z5264,Z1344,Z1344⟩,⟨Z2235,Z6130,Z2235,Z2235⟩,⟨(R Z2995 u124 124),Z6833,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z531,Z4604,Z7627,Z531⟩,⟨(R u93 Z1486 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2381,Z6358,Z2381,Z2381⟩,⟨Z3337,Z7100,Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),(R Z4831 u8 8),(R Z7773 u104 104),(R u16 (R u12 Z790 12) 16)⟩,⟨(R Z1733 u36 36),Z5575,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2555 113),Z6544,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R Z7247 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4047 u8 8) u63 63) u127 127),Z7379,(R u65 Z71 65)⟩,⟨Z1186,Z5174,Z1186,Z1186⟩,⟨(R u109 Z2116 109),(R (R Z5859 u63 63) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6748,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4300 u84 84),Z7549,(R Z323 u8 8)⟩,⟨Z1369,(R (R Z5297 u63 63) u127 127),Z1369,Z1369⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6164,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3055 60),(R Z6855 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4668,Z7703,(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),(R (R (R Z5417 u63 63) u84 84) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2467,Z6392,Z2467,Z2467⟩,⟨Z3434,(R Z7148 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R Z7796 u64 64),(R Z931 u84 84)⟩,⟨(R u100 Z1799 100),(R (R Z5642 u63 63) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,(R Z7277 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4162,Z7395,(R u65 Z125 65)⟩,⟨(R u24 Z1208 24),(R Z5202 u84 84),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2161,Z5976,Z2161,Z2161⟩,⟨(R u24 Z2859 24),(R Z6771 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4366 u63 63) u127 127),Z7581,(R u70 Z380 70)⟩,⟨Z1403,(R Z5328 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2317 109),Z6210,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6874,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4751 u8 8),Z7719,(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1535 93),Z5476,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),Z6432,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R Z7169 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z986 u84 84),Z5069,(R Z7812 u104 104),(R Z986 u84 84)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5704 u63 63) u127 127),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2681,(R Z6612 u104 104),Z2681,Z2681⟩,⟨Z3773,Z7309,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R Z7345 u104 104),(R u65 Z22 65)⟩,⟨(R u24 Z1008 24),(R (R Z5101 u63 63) u127 127),(R Z7839 u64 64),(R u24 Z1008 24)⟩,⟨(R u70 Z1960 70),Z5797,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨Z2764,Z6660,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),(R Z4224 u103 103),Z7519,(R u65 Z239 65)⟩,⟨Z1321,Z5240,Z1321,Z1321⟩,⟨Z2209,Z6020,Z2209,Z2209⟩,⟨(R u60 Z2958 60),(R Z6810 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z504,Z4519,(R (R Z7611 u64 64) u104 104),Z504⟩,⟨Z1440,(R Z5366 u84 84),Z1440,Z1440⟩,⟨(R u45 Z2338 45),Z6272,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3310,Z7085,Z3310,Z3310⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4795 u8 8) u84 84),(R Z7746 u104 104),(R Z771 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5541 u63 63) u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6520,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3635,Z7216,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3988 u8 8) u84 84),Z7366,(R u1 Z43 1)⟩,⟨Z1128,Z5144,Z1128,Z1128⟩,⟨Z2032,(R (R (R Z5831 u63 63) u103 103) u127 127),Z2032,Z2032⟩,⟨Z2783,Z6692,Z2783,Z2783⟩⟩,⟨⟨(R u70 Z293 70),(R Z4260 u84 84),Z7537,(R u70 Z293 70)⟩,⟨Z1348,Z5283,Z1348,Z1348⟩,⟨Z2239,(R Z6138 u104 104),Z2239,Z2239⟩,⟨(R u60 Z3007 60),Z6837,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z554,(R (R Z4619 u63 63) u127 127),(R Z7632 u64 64),Z554⟩,⟨(R u93 Z1490 93),(R Z5398 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z6369 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,(R Z7120 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4841 u8 8) u103 103),Z7777,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u100 Z1750 100),(R (R Z5583 u63 63) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2574,Z6552,Z2574,Z2574⟩,⟨Z3689,Z7262,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4128 u84 84),Z7383,(R u1 Z91 1)⟩,⟨Z1192,Z5181,Z1192,Z1192⟩,⟨Z2133,(R (R Z5868 u63 63) u127 127),Z2133,Z2133⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6756 u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z329,(R (R (R Z4312 u63 63) u84 84) u127 127),Z7553,Z329⟩,⟨Z1385,Z5303,Z1385,Z1385⟩,⟨(R u100 Z2273 100),Z6182,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u60 Z3062 60),(R Z6859 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4676,(R Z7707 u104 104),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1507 29),Z5436,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2484 u80 80),Z6408,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3460,Z7153,Z3460,Z3460⟩⟩,⟨⟨Z936,(R (R (R Z4897 u8 8) u63 63) u127 127),(R Z7800 u104 104),Z936⟩,⟨(R u100 Z1846 100),Z5648,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2613 113),Z6586,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3738,(R Z7282 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4174,Z7492,(R u65 Z129 65)⟩,⟨(R u24 Z1216 24),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2175,Z5988,Z2175,Z2175⟩,⟨Z2877,Z6776,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z440 65),Z4388,Z7585,(R u65 Z440 65)⟩,⟨Z1409,(R Z5335 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6218,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,Z6879,Z3158,Z3158⟩⟩,⟨⟨Z618,(R Z4763 u8 8),Z7723,Z618⟩,⟨(R u29 Z1567 29),(R (R (R Z5487 u63 63) u103 103) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3550,(R Z7180 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z992,(R Z5074 u84 84),(R (R Z7817 u64 64) u104 104),Z992⟩,⟨(R u45 Z1873 45),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),(R Z6622 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3799,Z7313,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,Z7349,(R u65 Z26 65)⟩,⟨(R u29 Z1056 29),Z5116,Z7844,(R u29 Z1056 29)⟩,⟨(R u70 Z1970 70),Z5807,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2771,Z6668,Z2771,Z2771⟩⟩,⟨⟨(R u70 Z281 70),Z4234,(R Z7523 u104 104),(R u70 Z281 70)⟩,⟨Z1329,(R (R Z5246 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2221,(R Z6028 u64 64),Z2221,Z2221⟩,⟨Z2978,Z6814,Z2978,Z2978⟩⟩,⟨⟨(R Z509 u76 76),Z4536,Z7616,(R Z509 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z5372 u63 63) u84 84) u127 127),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2358 109),Z6280,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7089,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z776,(R Z4802 u8 8),(R Z7758 u64 64),Z776⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5560 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6532 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3644,Z7224,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4007 u8 8),(R Z7371 u104 104),(R u65 Z63 65)⟩,⟨(R u70 Z1140 70),Z5161,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5839,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2787,(R Z6700 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u70 Z297 70),(R Z4280 u84 84),(R Z7541 u104 104),(R u70 Z297 70)⟩,⟨Z1354,(R Z5287 u103 103),Z1354,Z1354⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨Z3045,Z6843,Z3045,Z3045⟩⟩,⟨⟨Z558,(R Z4630 u103 103),Z7694,Z558⟩,⟨(R u93 Z1494 93),(R Z5403 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z6374,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3370,Z7125,Z3370,Z3370⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4854 u8 8),Z7783,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1754 100),Z5606,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2578 49),Z6560,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3707,(R Z7267 u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4138,(R Z7387 u64 64),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),Z5188,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,Z5939,Z2151,Z2151⟩,⟨Z2843,Z6760,Z2843,Z2843⟩⟩,⟨⟨Z340,Z4327,Z7559,Z340⟩,⟨Z1391,(R (R Z5312 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u45 Z2301 45),Z6194,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 Z3072 60),Z6863,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z575 12),Z4704,(R (R Z7711 u64 64) u104 104),(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z6416,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z7158,Z3488,Z3488⟩⟩,⟨⟨Z960,(R Z5057 u84 84),(R Z7804 u104 104),Z960⟩,⟨(R u100 Z1853 100),Z5658,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2617 113),(R Z6598 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3759,(R Z7286 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4186 u63 63) u127 127),Z7496,(R u12 Z149 12)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5213,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨Z2182,Z5996,Z2182,Z2182⟩,⟨(R (R Z2891 u88 88) u104 104),Z6795,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4418 u63 63) u127 127),Z7591,(R u65 Z452 65)⟩,⟨Z1413,(R Z5340 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2325 109),Z6228,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R Z7052 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4772 u8 8),Z7728,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),Z6494,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,Z7185,Z3572,Z3572⟩⟩,⟨⟨(R u24 Z996 24),(R Z5081 u84 84),Z7821,(R u24 Z996 24)⟩,⟨(R u109 Z1917 109),Z5736,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),Z6632,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3818,Z7317,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7324 u104 104),(R u1 Z6 1)⟩,⟨(R u24 Z1001 24),(R (R (R Z5087 u63 63) u84 84) u127 127),Z7830,(R u24 Z1001 24)⟩,⟨Z1935,Z5743,Z1935,Z1935⟩,⟨Z2748,Z6644,Z2748,Z2748⟩⟩,⟨⟨Z194,Z4194,Z7512,Z194⟩,⟨(R u93 Z1286 93),Z5220,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z6801,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z475 12),Z4454,(R Z7604 u64 64),(R u12 Z475 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R (R Z5351 u63 63) u84 84) u127 127),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2331 45),Z6254,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,Z7061,Z3199,Z3199⟩⟩,⟨⟨(R Z696 u6 6),(R Z4780 u8 8),(R Z7733 u104 104),(R Z696 u6 6)⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5508 u63 63) u127 127),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2520 113),Z6506,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3591,Z7206,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7355,(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,(R Z5817 u103 103),Z1984,Z1984⟩,⟨Z2776,Z6680,Z2776,Z2776⟩⟩,⟨⟨(R u70 Z286 70),Z4247,Z7529,(R u70 Z286 70)⟩,⟨Z1337,Z5259,Z1337,Z1337⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨Z2991,Z6830,Z2991,Z2991⟩⟩,⟨⟨(R u12 Z519 12),(R Z4592 u103 103),Z7621,(R u12 Z519 12)⟩,⟨(R u29 Z1483 29),(R Z5388 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z6292 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3328,(R Z7094 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z4815 u8 8),(R Z7770 u104 104),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5571 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2552 113),Z6541,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3672,Z7243,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4036 u8 8),(R (R Z7376 u64 64) u104 104),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1155 24),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2084 45),(R (R Z5849 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2812 u63 63),Z6737,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z320,(R Z4294 u84 84),Z7546,Z320⟩,⟨Z1359,Z5293,Z1359,Z1359⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6158,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6849,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4648 u63 63) u103 103) u127 127),Z7700,(R Z563 u76 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z5411 u63 63) u84 84) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u16 Z2448 16),Z6386,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3422,Z7143,Z3422,Z3422⟩⟩,⟨⟨Z908,(R Z4874 u8 8),Z7791,Z908⟩,⟨(R Z1787 u36 36),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2590 49),(R Z6570 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3718,Z7272,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4148,Z7392,(R u65 Z116 65)⟩,⟨(R u24 Z1203 24),(R Z5197 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2158,Z5966,Z2158,Z2158⟩,⟨Z2852,Z6766,Z2852,Z2852⟩⟩,⟨⟨(R Z350 u103 103),Z4350,(R Z7566 u64 64),(R Z350 u103 103)⟩,⟨Z1396,(R Z5323 u84 84),Z1396,Z1396⟩,⟨(R u109 Z2314 109),(R Z6204 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z6869,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4730 u63 63) u127 127),Z7716,(R u12 Z580 12)⟩,⟨(R u93 Z1532 93),Z5460,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),Z6426,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3500,Z7165,Z3500,Z3500⟩⟩,⟨⟨(R Z983 u84 84),(R Z5065 u103 103),(R Z7809 u104 104),(R Z983 u84 84)⟩,⟨(R u100 Z1864 100),(R (R Z5692 u63 63) u127 127),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2660 100),(R Z6606 u104 104),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3764,(R Z7291 u64 64),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7331 u64 64),(R u65 Z19 65)⟩,⟨Z1005,Z5097,(R Z7836 u64 64),Z1005⟩,⟨(R Z1949 u6 6),(R (R Z5752 u63 63) u127 127),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z2757,Z6654,Z2757,Z2757⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4219,Z7516,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u93 Z1299 93),Z5231,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,Z6014,Z2198,Z2198⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z495,Z4487,(R Z7608 u104 104),Z495⟩,⟨(R u60 Z1431 60),(R Z5358 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2335 45),(R Z6264 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3304,(R Z7067 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4788 u8 8) u84 84),(R Z7741 u104 104),(R u16 Z729 16)⟩,⟨(R Z1654 u88 88),(R Z5534 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2524 49),Z6514,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,Z7210,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3980 u8 8),Z7363,(R u1 Z37 1)⟩,⟨(R u24 Z1108 24),(R Z5140 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1996,(R Z5824 u103 103),Z1996,Z1996⟩,⟨Z2780,Z6684,Z2780,Z2780⟩⟩,⟨⟨(R u70 Z290 70),(R Z4254 u84 84),Z7533,(R u70 Z290 70)⟩,⟨Z1345,(R (R Z5267 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨(R Z2996 u124 124),Z6834,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z538,Z4608,Z7628,Z538⟩,⟨(R u93 Z1487 93),(R (R Z5393 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨Z3339,Z7103,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z793 16),(R Z4836 u8 8),(R Z7774 u104 104),(R u16 Z793 16)⟩,⟨(R Z1735 u36 36),(R (R Z5576 u63 63) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2556 113),Z6546,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3682,Z7254,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4048 u8 8) u63 63) u127 127),Z7380,Z88⟩,⟨Z1187,Z5176,Z1187,Z1187⟩,⟨(R u109 Z2121 109),(R (R Z5862 u63 63) u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),Z6750,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4306 u84 84),Z7550,(R Z324 u8 8)⟩,⟨Z1380,Z5299,Z1380,Z1380⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6168 u64 64),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3056 60),(R Z6856 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4671 u63 63) u127 127),(R Z7704 u64 64),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2473,Z6394,Z2473,Z2473⟩,⟨Z3439,(R Z7150 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z932 u84 84),(R Z4887 u8 8),(R Z7797 u104 104),(R Z932 u84 84)⟩,⟨(R u100 Z1800 100),Z5643,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2604 113),Z6580,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3733,Z7278,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4164,(R Z7397 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1210 24),(R Z5203 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2162,Z5978,Z2162,Z2162⟩,⟨Z2867,Z6772,Z2867,Z2867⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4367 u63 63) u127 127),Z7582,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1406,(R Z5329 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2318 109),Z6212,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6875,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4755 u8 8),Z7720,(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1536 93),(R (R Z5480 u63 63) u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),Z6434,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R Z7172 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z988,Z5071,(R Z7813 u104 104),Z988⟩,⟨(R u100 Z1868 100),(R (R Z5707 u63 63) u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2682 49),(R Z6614 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3793,Z7310,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,Z7346,(R u65 Z23 65)⟩,⟨Z1009,Z5104,Z7840,Z1009⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨Z2768,Z6662,Z2768,Z2768⟩⟩,⟨⟨(R u70 Z275 70),Z4227,Z7520,(R u70 Z275 70)⟩,⟨Z1322,Z5242,Z1322,Z1322⟩,⟨Z2211,Z6022,Z2211,Z2211⟩,⟨(R u60 Z2959 60),Z6811,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4522 u103 103),Z7612,(R Z506 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5368 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z7086,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4797 u8 8) u84 84),(R (R Z7747 u64 64) u104 104),(R Z772 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5555,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),Z6524,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3639,Z7217,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3994 u8 8),Z7368,(R u1 Z44 1)⟩,⟨(R u70 Z1131 70),Z5146,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2033,(R Z5833 u103 103),Z2033,Z2033⟩,⟨Z2784,Z6694,Z2784,Z2784⟩⟩,⟨⟨(R u70 Z294 70),(R Z4262 u84 84),(R Z7538 u64 64),(R u70 Z294 70)⟩,⟨Z1349,(R (R Z5284 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2240,(R Z6140 u104 104),Z2240,Z2240⟩,⟨(R u60 Z3009 60),(R Z6838 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z555,(R (R Z4620 u63 63) u127 127),Z7688,Z555⟩,⟨(R u93 Z1491 93),(R Z5399 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),(R Z6370 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3357,Z7121,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4848 u8 8) u63 63) u127 127),Z7778,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1751 100),(R (R Z5586 u63 63) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2575,Z6554,Z2575,Z2575⟩,⟨Z3690,(R Z7264 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,Z7384,(R u1 Z92 1)⟩,⟨Z1193,(R (R Z5182 u63 63) u127 127),Z1193,Z1193⟩,⟨Z2136,(R (R Z5871 u63 63) u127 127),Z2136,Z2136⟩,⟨(R (R Z2839 u103 103) u127 127),Z6757,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z331,Z4314,Z7554,Z331⟩,⟨Z1388,(R (R Z5306 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u100 Z2279 100),Z6184,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u60 Z3066 60),(R Z6860 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4691 u63 63) u127 127),(R Z7708 u104 104),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1508 29),Z5438,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6410,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3462,Z7154,Z3462,Z3462⟩⟩,⟨⟨Z941,(R Z4899 u8 8),(R Z7801 u104 104),Z941⟩,⟨(R u100 Z1847 100),(R (R Z5649 u63 63) u127 127),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2614 113),Z6588,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3739,Z7283,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4176,(R Z7493 u104 104),(R u65 Z130 65)⟩,⟨(R u24 Z1219 24),Z5208,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2176,Z5990,Z2176,Z2176⟩,⟨(R Z2888 u88 88),Z6777,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4392 u103 103),Z7586,(R u65 Z441 65)⟩,⟨Z1410,(R Z5336 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z6220,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3179 u64 64),(R Z6880 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4767 u8 8) u63 63) u127 127),Z7724,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z5489,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6442,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,Z7181,Z3564,Z3564⟩⟩,⟨⟨Z993,(R Z5075 u84 84),Z7818,Z993⟩,⟨(R u45 Z1886 45),Z5732,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2713 113),(R Z6624 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3800,Z7314,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,Z7351,(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5118,Z7846,(R u93 Z1070 93)⟩,⟨(R Z1971 u104 104),Z5809,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2772,(R Z6672 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u70 Z282 70),Z4235,Z7524,(R u70 Z282 70)⟩,⟨Z1330,Z5247,Z1330,Z1330⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨Z2979,Z6815,Z2979,Z2979⟩⟩,⟨⟨Z510,Z4547,(R Z7617 u64 64),Z510⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5383 u84 84),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6282,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3316 u124 124),Z7090,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z4804 u8 8),Z7761,(R u16 (R u12 Z778 12) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5561 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2532 49),Z6534,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3645,Z7238,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4018 u8 8) u103 103),(R Z7372 u104 104),(R u65 Z64 65)⟩,⟨(R u70 Z1141 70),Z5163,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R (R Z2053 u8 8) u36 36),(R (R Z5842 u63 63) u127 127),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2797,Z6704,Z2797,Z2797⟩⟩,⟨⟨(R u70 Z298 70),(R (R Z4282 u84 84) u103 103),(R Z7542 u104 104),(R u70 Z298 70)⟩,⟨Z1355,(R Z5288 u103 103),Z1355,Z1355⟩,⟨(R u60 Z2245 60),Z6150,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6845,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4633 u103 103),(R Z7696 u64 64),(R Z559 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5404 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6378,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,(R Z7127 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z894,(R Z4855 u8 8),Z7785,Z894⟩,⟨Z1763,Z5618,Z1763,Z1763⟩,⟨(R u49 Z2579 49),Z6562,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3708,(R Z7268 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,Z7388,(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),(R (R Z5189 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,Z5942,Z2152,Z2152⟩,⟨(R u24 Z2844 24),Z6761,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z343,Z4336,Z7561,Z343⟩,⟨Z1392,(R Z5313 u84 84),Z1392,Z1392⟩,⟨(R u45 Z2306 45),Z6196,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z6864,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z4707 u63 63) u127 127),Z7712,(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),(R Z6418 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3489,Z7159,Z3489,Z3489⟩⟩,⟨⟨Z962,Z5058,(R Z7805 u104 104),Z962⟩,⟨(R u100 Z1854 100),(R (R Z5662 u63 63) u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2626,(R Z6600 u64 64),Z2626,Z2626⟩,⟨Z3760,Z7287,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4187 u63 63) u127 127),Z7497,(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5214 u103 103),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2183,(R Z5998 u104 104),Z2183,Z2183⟩,⟨(R (R Z2892 u88 88) u104 104),Z6797,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z455,(R (R Z4419 u63 63) u127 127),(R Z7596 u64 64),Z455⟩,⟨(R u12 Z1416 12),(R Z5341 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2326 109),(R Z6230 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,Z7054,Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4773 u8 8),(R Z7729 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z5499,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6496,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,Z7186,Z3574,Z3574⟩⟩,⟨⟨Z997,(R Z5082 u84 84),Z7823,Z997⟩,⟨(R Z1920 u103 103),(R (R Z5737 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2726 113),Z6634,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3821,Z7318,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,Z7325,(R u1 Z7 1)⟩,⟨(R u24 Z1002 24),Z5088,Z7833,(R u24 Z1002 24)⟩,⟨Z1936,(R (R Z5746 u63 63) u127 127),Z1936,Z1936⟩,⟨Z2749,Z6648,Z2749,Z2749⟩⟩,⟨⟨(R Z218 u6 6),Z4195,Z7513,(R Z218 u6 6)⟩,⟨(R u93 Z1287 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,Z6008,Z2188,Z2188⟩,⟨(R u113 Z2928 113),Z6802,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,Z4462,(R Z7605 u104 104),Z478⟩,⟨(R u12 Z1427 12),(R Z5352 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2332 45),Z6258,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,Z7063,Z3207,Z3207⟩⟩,⟨⟨(R u70 Z714 70),(R (R (R Z4783 u8 8) u63 63) u127 127),Z7734,(R u70 Z714 70)⟩,⟨Z1639,(R (R Z5520 u63 63) u127 127),Z1639,Z1639⟩,⟨(R u113 Z2521 113),Z6508,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3593,(R Z7207 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3910 u84 84),Z7360,(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),Z5127,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1987,(R Z5819 u103 103),Z1987,Z1987⟩,⟨Z2777,Z6681,Z2777,Z2777⟩⟩,⟨⟨(R u70 Z287 70),(R (R Z4250 u63 63) u127 127),(R Z7530 u64 64),(R u70 Z287 70)⟩,⟨Z1342,(R Z5260 u103 103),Z1342,Z1342⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R Z2993 u124 124),(R Z6831 u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z521 12),Z4595,(R Z7622 u64 64),(R u12 Z521 12)⟩,⟨(R u93 Z1484 93),(R (R (R Z5389 u63 63) u84 84) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6350,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3333,Z7098,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4818 u8 8) u103 103),(R Z7771 u104 104),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5572,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2553 113),Z6542,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,Z7245,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4043 u8 8),Z7377,(R u65 Z69 65)⟩,⟨(R u24 Z1158 24),Z5172,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2110 109),(R (R Z5852 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2817,(R Z6740 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R Z321 u8 8),(R Z4296 u84 84),Z7547,(R Z321 u8 8)⟩,⟨Z1360,Z5294,Z1360,Z1360⟩,⟨(R u60 Z2254 60),Z6160,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3051 u127 127),Z6851,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z564,Z4656,Z7701,Z564⟩,⟨Z1500,(R Z5413 u84 84),Z1500,Z1500⟩,⟨(R u16 Z2453 16),Z6388,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3427,(R Z7144 u64 64),Z3427,Z3427⟩⟩,⟨⟨Z927,(R (R (R Z4875 u8 8) u63 63) u127 127),(R Z7793 u64 64),Z927⟩,⟨(R Z1788 u36 36),Z5633,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2591 49),(R Z6572 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3719,Z7273,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,Z7393,(R u65 Z117 65)⟩,⟨(R u24 Z1205 24),(R Z5199 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2159,Z5968,Z2159,Z2159⟩,⟨(R u24 Z2853 24),Z6768,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z351 u103 103),Z4356,Z7579,(R Z351 u103 103)⟩,⟨Z1400,(R Z5325 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z6206,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6871,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4731 u63 63) u127 127),(R Z7717 u64 64),(R u12 Z581 12)⟩,⟨(R u93 Z1533 93),Z5462,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),Z6428,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R Z7166 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z984 u84 84),Z5067,(R Z7810 u104 104),(R Z984 u84 84)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z5697 u63 63) u127 127),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2666 100),(R Z6608 u104 104),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3765,(R Z7292 u64 64),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,Z7343,(R u65 Z20 65)⟩,⟨(R u24 Z1006 24),Z5098,Z7837,(R u24 Z1006 24)⟩,⟨Z1956,(R Z5792 u103 103),Z1956,Z1956⟩,⟨Z2762,Z6656,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),(R Z4222 u103 103),Z7517,(R u65 Z232 65)⟩,⟨Z1304,(R (R Z5234 u63 63) u127 127),Z1304,Z1304⟩,⟨Z2199,Z6016,Z2199,Z2199⟩,⟨Z2946,Z6807,Z2946,Z2946⟩⟩,⟨⟨Z502,(R (R Z4510 u63 63) u127 127),(R Z7609 u104 104),Z502⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2336 45),Z6266,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3305,Z7082,Z3305,Z3305⟩⟩,⟨⟨Z750,(R (R Z4792 u8 8) u84 84),(R Z7743 u104 104),Z750⟩,⟨(R Z1655 u80 80),Z5535,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2525 49),Z6516,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,Z7212,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3983 u8 8),Z7364,(R u1 Z38 1)⟩,⟨(R Z1120 u6 6),Z5141,(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1998,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1998,Z1998⟩,⟨Z2781,(R Z6688 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u70 Z291 70),(R Z4256 u84 84),Z7535,(R u70 Z291 70)⟩,⟨Z1346,Z5280,Z1346,Z1346⟩,⟨Z2237,Z6134,Z2237,Z2237⟩,⟨(R Z2998 u124 124),Z6835,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z550,Z4615,(R Z7629 u64 64),Z550⟩,⟨(R u93 Z1488 93),(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6366,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,(R Z7106 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R (R Z4837 u8 8) u63 63) u127 127),(R (R Z7775 u64 64) u104 104),(R u16 (R u12 Z796 12) 16)⟩,⟨(R Z1736 u36 36),Z5577,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2557 113),Z6548,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3684,(R Z7256 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4124,Z7381,(R u1 Z89 1)⟩,⟨Z1190,(R (R Z5177 u63 63) u127 127),Z1190,Z1190⟩,⟨(R u109 Z2122 109),Z5864,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6751,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4308 u84 84),(R Z7551 u64 64),(R Z325 u8 8)⟩,⟨Z1383,Z5301,Z1383,Z1383⟩,⟨Z2269,Z6170,Z2269,Z2269⟩,⟨(R u60 Z3060 60),(R Z6857 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4672 u63 63) u127 127),(R Z7705 u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2482 u104 104),(R Z6398 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3456,(R (R Z7151 u64 64) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4888 u8 8) u63 63) u127 127),(R Z7798 u104 104),(R Z933 u84 84)⟩,⟨(R u100 Z1801 100),Z5645,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2605 113),Z6582,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,Z7279,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4170,Z7490,(R u65 Z127 65)⟩,⟨(R u24 Z1212 24),(R Z5204 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨Z2868,Z6774,Z2868,Z2868⟩⟩,⟨⟨Z406,(R (R Z4368 u63 63) u127 127),Z7583,Z406⟩,⟨Z1407,(R (R Z5332 u84 84) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z6214,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6876,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4757 u8 8),Z7721,(R u12 Z585 12)⟩,⟨(R u29 Z1564 29),(R Z5483 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3545,Z7177,Z3545,Z3545⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5072 u63 63) u127 127),(R (R Z7814 u64 64) u104 104),(R u24 Z990 24)⟩,⟨(R (R u100 Z1869 100) u104 104),(R (R Z5724 u63 63) u127 127),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u49 Z2687 49),(R Z6616 u104 104),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3794,Z7311,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,Z7347,(R u65 Z24 65)⟩,⟨Z1042,Z5111,(R Z7842 u64 64),Z1042⟩,⟨(R u70 Z1968 70),(R (R Z5801 u63 63) u127 127),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨(R u70 Z276 70),Z4228,(R Z7521 u64 64),(R u70 Z276 70)⟩,⟨Z1327,Z5243,Z1327,Z1327⟩,⟨Z2212,Z6024,Z2212,Z2212⟩,⟨(R u60 Z2962 60),Z6812,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4524 u103 103),Z7614,(R Z507 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5369 u84 84),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2356 109),Z6276,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7087 u104 104),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),Z7752,(R Z773 u80 80)⟩,⟨Z1659,(R (R Z5558 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2529 49),Z6528,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3641,(R Z7219 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3996 u8 8),(R Z7369 u64 64),(R u1 Z45 1)⟩,⟨(R u70 Z1138 70),(R (R Z5147 u63 63) u127 127),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2038,(R (R (R Z5834 u63 63) u103 103) u127 127),Z2038,Z2038⟩,⟨Z2785,Z6696,Z2785,Z2785⟩⟩,⟨⟨(R u70 Z295 70),(R Z4272 u84 84),(R Z7539 u104 104),(R u70 Z295 70)⟩,⟨Z1352,(R Z5285 u103 103),Z1352,Z1352⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨Z3015,Z6839,Z3015,Z3015⟩⟩,⟨⟨Z556,(R Z4623 u103 103),Z7690,Z556⟩,⟨(R u93 Z1492 93),(R Z5401 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),(R Z6371 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3359,Z7123,Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4851 u8 8) u103 103),Z7780,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1752 100),Z5587,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2576 49),Z6556,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,(R Z7265 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4132,Z7385,(R u1 Z99 1)⟩,⟨Z1194,Z5183,Z1194,Z1194⟩,⟨Z2145,Z5899,Z2145,Z2145⟩,⟨Z2840,Z6758,Z2840,Z2840⟩⟩,⟨⟨Z332,Z4316,Z7555,Z332⟩,⟨Z1389,Z5308,Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u124 124),Z6190,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3067 60),(R Z6861 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4692 u63 63) u127 127),(R Z7709 u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1509 29),Z5439,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6412,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3463,Z7155,Z3463,Z3463⟩⟩,⟨⟨Z958,(R (R (R Z4900 u8 8) u63 63) u127 127),(R (R Z7802 u64 64) u104 104),Z958⟩,⟨(R u100 Z1848 100),(R (R Z5652 u63 63) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2615 113),Z6592,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3756,Z7284,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z139,Z4182,Z7494,Z139⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5209,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2177,Z5992,Z2177,Z2177⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6778 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4402,(R Z7587 u64 64),(R u65 Z446 65)⟩,⟨Z1411,(R Z5338 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z6222,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),Z7039,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4768 u8 8) u84 84),Z7725,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),(R (R Z5493 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6444,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,Z7183,Z3566,Z3566⟩⟩,⟨⟨(R u24 Z994 24),(R Z5076 u84 84),Z7819,(R u24 Z994 24)⟩,⟨(R u109 Z1905 109),Z5733,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2714 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3811,Z7315,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7352 u64 64),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5120,(R Z7848 u64 64),(R u93 Z1076 93)⟩,⟨Z1978,(R (R Z5810 u63 63) u127 127),Z1978,Z1978⟩,⟨Z2773,Z6674,Z2773,Z2773⟩⟩,⟨⟨(R u70 Z283 70),Z4236,Z7525,(R u70 Z283 70)⟩,⟨Z1333,(R Z5250 u103 103),Z1333,Z1333⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨Z2982,Z6816,Z2982,Z2982⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4550 u63 63) u127 127),Z7618,(R Z511 u76 76)⟩,⟨(R u29 Z1471 29),(R Z5384 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2360 109),Z6284,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7091,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z780 16),(R Z4809 u8 8),(R Z7762 u64 64),(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5562 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3647,(R Z7240 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4020 u8 8) u103 103),(R Z7373 u104 104),(R u65 Z65 65)⟩,⟨(R Z1143 u88 88),(R (R Z5164 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2054 u8 8),Z5845,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2803,(R Z6706 u64 64),Z2803,Z2803⟩⟩,⟨⟨(R u70 Z299 70),(R (R Z4284 u84 84) u103 103),(R Z7543 u104 104),(R u70 Z299 70)⟩,⟨Z1356,(R Z5290 u103 103),Z1356,Z1356⟩,⟨(R u12 Z2246 12),Z6152,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6846,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4636 u103 103),(R Z7697 u104 104),(R Z560 u76 76)⟩,⟨(R u93 Z1496 93),(R (R (R Z5407 u63 63) u84 84) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6380,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3385,(R Z7136 u64 64),Z3385,Z3385⟩⟩,⟨⟨Z900,(R (R (R Z4858 u8 8) u63 63) u127 127),(R Z7786 u64 64),Z900⟩,⟨Z1765,Z5621,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6564,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3710,(R Z7269 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4144,Z7389,(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),(R (R Z5192 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨Z2846,Z6762,Z2846,Z2846⟩⟩,⟨⟨Z347,(R Z4340 u103 103),Z7562,Z347⟩,⟨Z1393,(R Z5316 u84 84),Z1393,Z1393⟩,⟨(R u45 Z2307 45),Z6198,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6865,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4708 u63 63) u127 127),Z7713,(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1529 93),Z5455,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2493 49),(R Z6420 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3495,Z7160,Z3495,Z3495⟩⟩,⟨⟨Z979,Z5061,(R Z7806 u104 104),Z979⟩,⟨(R u100 Z1858 100),(R (R Z5679 u63 63) u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2628,(R Z6601 u104 104),Z2628,Z2628⟩,⟨Z3761,Z7288,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4188 u63 63) u127 127),Z7498,(R u100 Z174 100)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨Z2184,(R Z6000 u104 104),Z2184,Z2184⟩,⟨Z2893,(R Z6798 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z459,Z4442,(R Z7597 u104 104),Z459⟩,⟨(R u60 Z1417 60),(R Z5345 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3195,Z7055,Z3195,Z3195⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4776 u8 8) u103 103),Z7730,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1593 93),Z5501,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6498,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7187 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z998,(R Z5083 u84 84),Z7824,Z998⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨Z2731,Z6636,Z2731,Z2731⟩,⟨Z3823,(R Z7319 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39939 ok39939)
