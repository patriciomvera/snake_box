import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s29245 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 112155823800350) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 8560117987306438590472) (lf 1679563) (lf 1679563)) (node (lf 140203907735787) (lf 1071965570347958342) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13356032135) (lf 819750794189783086) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864357) (lf 8855337975369133785142) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 8560027921910960783380) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 99516071190675) (lf 95669054717996) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 1130533258775068692) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 1044925280483147812) (lf 15101321431) (lf 15101321431)) (lf 3195157)) (node (node (lf 14765490324) (lf 139653010145376) (lf 14765490324) (lf 14765490324)) (node (lf 140750441922744) (lf 1130538758749208632) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047274567) (lf 9076897053841562697766) (lf 7047274567) (lf 7047274567)) (lf 3391821))) (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 7527091331768779194412) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947084) (lf 1098953083654373384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856946257) (lf 1099005860212703312) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 13490135177) (lf 918841539252813888) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759956) (lf 1008918473160163404) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 7305649325995941199894) (lf 135804116066455) (lf 135804116066455)) (lf 206715971502136)) (node (node (lf 84023517546408279848181778) (lf 11677630510) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1548459) (lf 1130538756467507222) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 8560172045895129923620) (lf 140752589652184) (lf 140752589652184)) (lf 3326245)) (node (node (lf 1466531) (lf 6715425574329711493144) (lf 1466531) (lf 1466531)) (node (lf 125907840344261) (lf 1130537660177088582) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 140753461166128) (lf 16577781927) (lf 16577781927)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 16107044931) (lf 4630683653) (lf 4630683653)) (node (lf 105015105872015) (lf 7379508373079091216430) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040648847) (lf 9076861010750892507148) (lf 16040648847) (lf 16040648847)) (node (lf 1990771) (lf 1153056760912593012) (lf 1990771) (lf 1990771))) (node (node (lf 13758472331) (lf 117653516222531) (lf 13758472331) (lf 13758472331)) (node (lf 101717107859607) (lf 1130534357481406472) (lf 101717107859607) (lf 101717107859607)) (node (lf 778323) (lf 882787995705966614) (lf 778323) (lf 778323)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 112162400469046) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 1130504672680280102) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 1098968476817162276) (lf 1892515) (lf 1892515)) (lf 3391797)) (node (node (lf 10847144912193109418018) (lf 1008889885857841176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15503909063) (lf 1130533264412213352) (lf 15503909063) (lf 15503909063)) (node (lf 9224444023324234301610) (lf 1107986671322398776) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 117653516083230) (lf 4764803079) (lf 4764803079)) (node (lf 1369155863667154988) (lf 864790090139303988) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1513271053890756680) (lf 747675608838094862) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 134706416615604)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 1130504671069667342) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 1153055655092715542) (lf 1810525) (lf 1810525)) (lf 3547567)) (node (node (lf 119307280507017) (lf 123158724870216) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341855) (lf 138004279394352) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 1098969576328527910) (lf 7852564517) (lf 7852564517)) (lf 3522881)) (node (node (lf 15637733513) (lf 963869282075574302) (lf 15637733513) (lf 15637733513)) (node (lf 119310502125765) (lf 140754334695542) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 118760409792580) (lf 130307497500845) (lf 130307497500845)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 10939990040) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 131948912214046) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 972885280778911752) (lf 1663115) (lf 1663115)) (node (lf 132507192058031) (lf 1044953874094161990) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1188963496369373188) (lf 819754099167117364) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93091568025198314593337364) (lf 9371846814931498893376) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 972878684514353172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1112522164304265398)) (node (node (lf 99516071190661) (lf 109962706092076) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953526425) (lf 1130493676490096662) (lf 12953526425) (lf 12953526425)) (node (lf 17114587351) (lf 1107975676205858852) (lf 17114587351) (lf 17114587351)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 918817891967811608) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 138003206406212) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 118760409694256) (lf 7449927719) (lf 7449927719)) (lf 3178833))) (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (node (lf 61026184060971) (lf 7527172396562072010796) (lf 61026184060971) (lf 61026184060971)) (node (lf 112713566560397) (lf 9003056017858387312648) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 1108016358136594512) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2885804043) (lf 1008911876090257472) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 1130480481410842632) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 8781388851895389683734) (lf 123709622509769) (lf 123709622509769)) (lf 208914994790492)) (node (node (lf 118207768879251) (lf 139649654702126) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056383) (lf 1130504672546062372) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 1153029267752779812) (lf 827427) (lf 827427)) (lf 3260711)) (node (node (lf 10773348927598900822020) (lf 7379517368183718068248) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8412634141899923931268) (lf 138004279394384) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161865) (lf 972885284000137272) (lf 7584161865) (lf 7584161865)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 17047249022) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 7896026214343152943150) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130855441318030) (lf 6125057700878335901710) (lf 130855441318030) (lf 130855441318030)) (lf 16443662515)) (node (node (lf 13758734477) (lf 1080987063388209219) (lf 13758734477) (lf 13758734477)) (node (lf 135801968418983) (lf 1130493675819008012) (lf 135801968418983) (lf 135801968418983)) (node (lf 614427) (lf 1062931982679932950) (lf 614427) (lf 614427)) (lf 141303419248833)) (node (node (lf 1677910025) (lf 131953610063926) (lf 1677910025) (lf 1677910025)) (node (lf 1548469) (lf 138003206160422) (lf 1548469) (lf 1548469)) (node (lf 1990851) (lf 1062968270321975332) (lf 1990851) (lf 1990851)) (lf 3408183)) (node (node (lf 11745419399) (lf 9372026936926361485336) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 140754334580840) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 140751985377336) (lf 7315742797) (lf 7315742797)) (lf 3244397))) (node (node (node (lf 2617434119) (lf 810742501865848876) (lf 2617434119) (lf 2617434119)) (node (lf 12148170899) (lf 7896107282434980642868) (lf 12148170899) (lf 12148170899)) (node (lf 16309215443) (lf 891790796914212878) (lf 16309215443) (lf 16309215443)) (lf 16443539636)) (node (node (lf 12013723795) (lf 11543085086) (lf 12013723795) (lf 12013723795)) (node (lf 4362543159) (lf 138003205963790) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 7231871364596804927524) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 119309428007061) (lf 117661435084876) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 134148203610139) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 882796791798988838) (lf 15638241477) (lf 15638241477)) (lf 3227973)) (node (node (lf 15637880969) (lf 900819985864507422) (lf 15637880969) (lf 15637880969)) (node (lf 119310502125705) (lf 6124994647185017716744) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080994218401956012) (lf 1098986069003206724) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 1597470) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1144037459110920222) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710789) (lf 891787498379329544) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 9003056051943247773766) (lf 17114718443) (lf 17114718443))) (node (node (lf 1188989885655097350) (lf 1080962877555081268) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103916265447589) (lf 9372026958916594040896) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 1098959680724140052) (lf 119311441748119) (lf 119311441748119)) (lf 7986913337)) (node (node (lf 30238650343447) (lf 123156845821996) (lf 30238650343447) (lf 30238650343447)) (node (lf 499739) (lf 1130511268676403222) (lf 499739) (lf 499739)) (node (lf 1585320401457348688) (lf 828752496758816804) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211553)) (node (node (lf 6510092313) (lf 7084324427007554584600) (lf 6510092313) (lf 6510092313)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 129749620490288) (lf 16040927463) (lf 16040927463)) (lf 3375445))) (node (node (node (lf 872488965) (lf 1335380) (lf 872488965) (lf 872488965)) (node (lf 61026184060943) (lf 918828887621337132) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 738667307924226060) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 1108019663248212084) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 918844288233209928) (lf 13624254603) (lf 13624254603)) (node (lf 65424633159703) (lf 137997836484616) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687688) (lf 9076545764274534137878) (lf 123159866687688) (lf 123159866687688)) (lf 1711431637323710524)) (node (node (lf 118209782145171) (lf 112162266251316) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004373065187498) (lf 138003206144036) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1892581) (lf 8781541981979301953572) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 12148056197) (lf 864774696976515096) (lf 12148056197) (lf 12148056197)) (node (lf 12027736550504451858498) (lf 138005219033168) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16175145189) (lf 891813886658396216) (lf 16175145189) (lf 16175145189)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 1143997876692082712) (lf 13221601413) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 900815588623450158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395977) (lf 7305649321597894688782) (lf 53331750395977) (lf 53331750395977)) (lf 9224480056519836713138)) (node (node (lf 1215988393071165446) (lf 94568200896536) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 135801968320663) (lf 137998105182220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 1098997066401480726) (lf 1810635) (lf 1810635)) (lf 141303352131776)) (node (node (lf 3825410069) (lf 12885590080) (lf 3825410069) (lf 3825410069)) (node (lf 4362592303) (lf 1130537658029604902) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 140751985213476) (lf 7315726437) (lf 7315726437)) (lf 3277113)) (node (node (lf 100617059360903) (lf 918828887084204062) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453641) (lf 1130538762238869612) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 9076861034940148318264) (lf 7315497005) (lf 7315497005)) (lf 3342703))) (node (node (node (lf 10134560903) (lf 900814488306475052) (lf 10134560903) (lf 10134560903)) (node (lf 16308920467) (lf 8855355988668131672116) (lf 16308920467) (lf 16308920467)) (node (lf 46734814781461) (lf 8707908115977032499214) (lf 46734814781461) (lf 46734814781461)) (lf 8523800663)) (node (node (lf 1220629) (lf 12885426206) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 140754333843470) (lf 3825639449) (lf 3825639449)) (node (lf 1843421) (lf 8560036937906308562980) (lf 1843421) (lf 1843421)) (lf 3522827)) (node (node (lf 972878684850667656) (lf 14362001492) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575921) (lf 1130511270958104632) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 9076689888258703278118) (lf 15906676901) (lf 15906676901)) (lf 3211591)) (node (node (lf 1044936279761125512) (lf 1008906378532012062) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128106595131529) (lf 738665108900970504) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574827) (lf 1071975471724216388) (lf 69826572574827) (lf 69826572574827)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 12080930868) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 7527082324569524437036) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 118756383260680) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718383) (lf 130856380121168) (lf 17114718383) (lf 17114718383))) (node (node (lf 13490004103) (lf 1080963977066709046) (lf 13490004103) (lf 13490004103)) (node (lf 134702591025301) (lf 1144024264971288648) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441649815) (lf 6125057705276382412822) (lf 119311441649815) (lf 119311441649815)) (lf 1693418338862825528)) (node (node (lf 47830836371463) (lf 100067235512366) (lf 47830836371463) (lf 47830836371463)) (node (lf 417835) (lf 1130531059885998102) (lf 417835) (lf 417835)) (node (lf 123709958095064) (lf 9076626836764408348708) (lf 123709958095064) (lf 123709958095064)) (lf 3195173)) (node (node (lf 319523) (lf 9371720692151699734552) (lf 319523) (lf 319523)) (node (lf 46734412128261) (lf 138003206422598) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 1099008059235991600) (lf 16577847527) (lf 16577847527)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 14362894422) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 1080958476085788716) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040681671) (lf 738667310071709708) (lf 16040681671) (lf 16040681671)) (node (lf 141303419363565) (lf 9076897092324469669996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 1144024267454660680) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 137997836746760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123159866572952) (lf 828744800177422358) (lf 123159866572952) (lf 123159866572952)) (lf 141304358953199)) (node (node (lf 963870386017198226) (lf 131953475846196) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 532541) (lf 1130537657895387172) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 118758262308900) (lf 1876131) (lf 1876131)) (lf 3211569)) (node (node (lf 125906229502117) (lf 8855337958876459368472) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 138004682965102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 118759604486200) (lf 1925227) (lf 1925227)) (lf 3195235))) (node (node (node (lf 1105927) (lf 105557613084702) (lf 1105927) (lf 1105927)) (node (lf 62126769446957) (lf 7379517383576880857140) (lf 62126769446957) (lf 62126769446957)) (node (lf 12396716473473078755400) (lf 8781388847497343172622) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 7852564565)) (node (node (lf 11745222795) (lf 105563317338136) (lf 11745222795) (lf 11745222795)) (node (lf 9076626847213796245654) (lf 1130537656284774412) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728715) (lf 9076843001849941131286) (lf 1728715) (lf 1728715)) (lf 3227907)) (node (node (lf 84122774184073) (lf 139650862661696) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 138001863180336) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 9076843009546522525732) (lf 7852630117) (lf 7852630117)) (lf 3522875)) (node (node (lf 11208532105) (lf 1144009971319816222) (lf 11208532105) (lf 11208532105)) (node (lf 57729259970569) (lf 140754334629998) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 891820483728162884) (lf 130307900154029) (lf 130307900154029)) (lf 3252619))) (node (node (node (lf 11208351879) (lf 1080958479508570156) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864371) (lf 8265006136212335362102) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879316) (lf 9076473705580984451092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310421719)) (node (node (lf 10182981044251920580612) (lf 14362001438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639157) (lf 1130504671472320532) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 882795691481890852) (lf 6510338079) (lf 6510338079)) (lf 3211535)) (node (node (lf 12684796045) (lf 123159664394326) (lf 12684796045) (lf 12684796045)) (node (lf 106115624304824) (lf 1130531062167699512) (lf 106115624304824) (lf 106115624304824)) (node (lf 9003074085041038983332) (lf 1098969576328790054) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342663)) (node (node (lf 11745468587) (lf 963875879145439262) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 74772159791112) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110621361578709332567834670) (lf 9003083072441500418116) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3359103))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 90117) (lf 90117)) (node (lf 1417261) (lf 963882476215304222) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 9002839845076273135624) (lf 15772262603) (lf 15772262603)) (node (lf 16175194347) (lf 1098987168514834502) (lf 16175194347) (lf 16175194347))) (node (node (lf 7305658333200028598407) (lf 864786796906020910) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864341) (lf 9371846809433940754486) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 747678907372978196) (lf 65426780905495) (lf 65426780905495)) (lf 1144050111280365782)) (node (node (lf 12147925139) (lf 98967589650476) (lf 12147925139) (lf 12147925139)) (node (lf 12953526453) (lf 1130534358286712852) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 1062939679261065252) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 14765490316) (lf 139654083887216) (lf 14765490316) (lf 14765490316)) (node (lf 140750441906360) (lf 140754334187576) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274535) (lf 101160438923312) (lf 7047274535) (lf 7047274535)) (lf 3440973))) (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 1062952877763674252) (lf 819749695819005996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939107644646129676) (lf 1107960283043332104) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946225) (lf 1108013059601662032) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 900803497552822404) (lf 105564055699520) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9002839869819446395028) (lf 1080976068271833164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571270) (lf 738672807629848598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089211)) (node (node (lf 84023517546404981246148614) (lf 117659421818926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 140754333909014) (lf 2056381) (lf 2056381)) (node (lf 843877) (lf 8781532974780047196196) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 1351717) (lf 7084360455804573614104) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 1130538759688732742) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 1108019656671526960) (lf 15503777959) (lf 15503777959)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 16107724912) (lf 4630814725) (lf 4630814725)) (node (lf 131404458746023) (lf 7527082325669036064814) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040845455) (lf 6051207674188580175886) (lf 16040845455) (lf 16040845455)) (lf 7986913395)) (node (node (lf 11610988677) (lf 123151745450051) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669479) (lf 1130537656016338952) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 9076680872263355498518) (lf 778315) (lf 778315)) (lf 141304358904033)) (node (node (lf 1677910037) (lf 12214501430) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 1130511269750145062) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1107975676206120996) (lf 1990891) (lf 1990891)) (lf 3424565)) (node (node (lf 10847144907794593103878) (lf 1080947480969510936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430036103) (lf 1130534363923857512) (lf 14430036103) (lf 14430036103)) (node (lf 1941613) (lf 1062968271664152632) (lf 1941613) (lf 1941613)) (lf 3228009))) (node (node (node (lf 1543626759) (lf 123151745310750) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 1153012773601722382) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16443654324)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 1130511268139532302) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321749) (lf 1153056754604359702) (lf 6510321749) (lf 6510321749)) (lf 3383707)) (node (node (lf 119309428007063) (lf 131954818023496) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575607) (lf 129749620228123) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 140748628820006) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 12416491657) (lf 1080962874132037662) (lf 12416491657) (lf 12416491657)) (node (lf 128106595147973) (lf 639585919246123016) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080994218402152652) (lf 1044942872669454404) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 13087473688) (lf 286739) (lf 286739)) (node (lf 59926672416805) (lf 139646433132574) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 8560172030501967134728) (lf 1679437) (lf 1679437)) (node (lf 17114734831) (lf 1062968272603676742) (lf 17114734831) (lf 17114734831))) (node (node (lf 9740205143286557491204) (lf 864790095440904244) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93091568025198314593222676) (lf 918839882737614912) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248573974) (lf 882786896194338836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1144050110474928310)) (node (node (lf 12147925125) (lf 112161729380396) (lf 12147925125) (lf 12147925125)) (node (lf 864792845495992472) (lf 1130494776001740822) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2089183) (lf 140748494602276) (lf 2089183) (lf 2089183)) (lf 3359007)) (node (node (lf 4362330137) (lf 83568521101336) (lf 4362330137) (lf 4362330137)) (node (lf 680003) (lf 1130531062973005892) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 108857020432432) (lf 7986798663) (lf 7986798663)) (lf 3211601))) (node (node (node (lf 1597587) (lf 13691543628) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 900814489111822380) (lf 26941189316623) (lf 26941189316623)) (node (lf 130305886871693) (lf 9076842994153359736840) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722695761) (lf 140753863868496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80396297311661228071944203) (lf 1144019869408149568) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772698647) (lf 1130485978969063432) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 9076536757075279380502) (lf 123709622509721) (lf 123709622509721)) (lf 208914994790460)) (node (node (lf 100615582834823) (lf 100067638165556) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 1130511269615927332) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 891802891542118436) (lf 876647) (lf 876647)) (lf 3309863)) (node (node (lf 12148121765) (lf 9371765728147973521432) (lf 12148121765) (lf 12148121765)) (node (lf 1026930679425286276) (lf 138004547862608) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282160193960349040712) (lf 8560172056890246201400) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490139))) (node (node (node (lf 13221568645) (lf 864774695835664408) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 8855256906177794457646) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130856783528078) (lf 738668407435853838) (lf 130856783528078) (lf 130856783528078)) (lf 16577880275)) (node (node (lf 918828891447050372) (lf 1144037459110920259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968418967) (lf 137998104920076) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765570287955020955674) (lf 1098960780235767830) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141304291786976)) (node (node (lf 3825410071) (lf 139650191573046) (lf 3825410071) (lf 3825410071)) (node (lf 1548461) (lf 1130531060959739942) (lf 1548461) (lf 1548461)) (node (lf 1990819) (lf 1071975469576732708) (lf 1990819) (lf 1990819)) (lf 3424567)) (node (node (lf 15503581351) (lf 810742494416699422) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 1130534364192292972) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194637) (lf 9003056044246666379320) (lf 7584194637) (lf 7584194637)) (lf 3162479))) (node (node (node (lf 4764917767) (lf 819749701120606252) (lf 4764917767) (lf 4764917767)) (node (lf 16308936883) (lf 8265042163909842763828) (lf 16308936883) (lf 16308936883)) (node (lf 14430134419) (lf 118756785913870) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 14161207443) (lf 11677319198) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1130531059349127182) (lf 3825655833) (lf 3825655833)) (node (lf 761941) (lf 7305658340891777351716) (lf 761941) (lf 761941)) (lf 3260681)) (node (node (lf 119309428007049) (lf 123158993305676) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114325175) (lf 138005084799024) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 972885282792177702) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 101166211170440) (lf 918834384642424862) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595147913) (lf 7305586267904576503816) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 1107993268392165444) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 11544059948) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 7379481350381815316524) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 972886380290555912) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 9076861042636729712710) (lf 16040943791) (lf 16040943791))) (node (node (lf 1188989885655097348) (lf 864791194952532022) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 103916265447573) (lf 8855355999663247949896) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1107966880113098772) (lf 122610110881991) (lf 122610110881991)) (lf 7986815033)) (node (node (lf 47830836387863) (lf 131952938975276) (lf 47830836387863) (lf 47830836387863)) (node (lf 516147) (lf 1130512368188047382) (lf 516147) (lf 516147)) (node (lf 141302345490649) (lf 972878685588095012) (lf 141302345490649) (lf 141302345490649)) (lf 3244321)) (node (node (lf 158333969612824) (lf 774702704428941336) (lf 158333969612824) (lf 158333969612824)) (node (lf 1728707) (lf 1130538759554515012) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 130849266335792) (lf 16577798375) (lf 16577798375)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 688195) (lf 1409359877) (lf 1409359877)) (node (lf 25841409253391) (lf 8265060173910305767468) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062970472097464516) (lf 6789140486433576091660) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13577312605488510992432) (lf 140753864687732) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 109964249694280) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 1130504670667014152) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123159866687640) (lf 82468741185558) (lf 123159866687640) (lf 123159866687640)) (lf 2089087)) (node (node (lf 118209782145159) (lf 12080283700) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548349) (lf 1130531060825522212) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 9002902910864219226148) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 15369412773) (lf 7896071238244798824472) (lf 15369412773) (lf 15369412773)) (node (lf 12027664485213765386246) (lf 17181925456) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241481) (lf 972886383511781432) (lf 15638241481) (lf 15638241481)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 98966985670686) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 8265042160611307880494) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843418185) (lf 738668409583337486) (lf 62127843418185) (lf 62127843418185)) (lf 2007157)) (node (node (lf 1215997189164187654) (lf 95667712540696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 1108004265656238102) (lf 2056413) (lf 2056413)) (lf 3187075)) (node (node (lf 31337759285257) (lf 117660629778496) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592287) (lf 1130538757541249062) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 8707908128071660404772) (lf 7852597349) (lf 7852597349)) (lf 3309881)) (node (node (lf 127005875364007) (lf 1080958476085461022) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 140754334613612) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016382146554406048989228) (lf 9003083065844430651448) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408241))) (node (node (node (lf 11208302727) (lf 918828892922937388) (lf 11208302727) (lf 11208302727)) (node (lf 8929043885775664726162) (lf 1008905279020630068) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 9076861011850404134926) (lf 64327135043605) (lf 64327135043605)) (lf 8523800631)) (node (node (lf 46732801155093) (lf 13422362654) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543129) (lf 1130485979774369812) (lf 4362543129) (lf 4362543129)) (node (lf 1810637) (lf 8781397866791225835556) (lf 1810637) (lf 1810637)) (lf 3178765)) (node (node (lf 972878684850651272) (lf 15033172052) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543153) (lf 1130512370469748792) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 118758396526630) (lf 16443547845) (lf 16443547845)) (lf 3227975)) (node (node (lf 127555698213000) (lf 1144014369366392862) (lf 127555698213000) (lf 127555698213000)) (node (lf 128107668906121) (lf 738665111048454152) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574823) (lf 140751985475652) (lf 69826572574823) (lf 69826572574823)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 13087703092) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 810742496564248620) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1044909887320621064) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9372026984762366017710) (lf 135254426697808) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10268778629) (lf 1144021519950659638) (lf 10268778629) (lf 10268778629)) (node (lf 134702322458773) (lf 8855446071655795523656) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 738672805482364950) (lf 135804250415255) (lf 135804250415255)) (lf 206716105818168)) (node (node (lf 47832447049751) (lf 105564793733166) (lf 47832447049751) (lf 47832447049751)) (node (lf 11584834534455200006170) (lf 1130533258909286422) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1153045214564942040) (lf 7305793448880598712356) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227941)) (node (node (lf 1351843) (lf 7084333434206809341976) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 1130531063107223622) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 1108015258624950320) (lf 16040911047) (lf 16040911047)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 15033720928) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 1144008871808499756) (lf 96218744414351) (lf 96218744414351)) (node (lf 13624729743) (lf 972867688861040652) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363561) (lf 1153055660864077932) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1207006482449645572) (lf 1144024269602144328) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 101717107957927) (lf 138003205914632) (lf 101717107957927) (lf 101717107957927)) (node (lf 778333) (lf 972878684648570902) (lf 778333) (lf 778333)) (lf 9445881521099734106334)) (node (node (lf 7896026202252887867526) (lf 139650057355316) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 1130538757407031332) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1044925280483409956) (lf 1925351) (lf 1925351)) (lf 3244337)) (node (node (lf 8412526040113556504708) (lf 9371846792941266337816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 138005085618292) (lf 14430052551) (lf 14430052551)) (node (lf 7449976939) (lf 1044936275599687736) (lf 7449976939) (lf 7449976939)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 107215269134366) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474381430828) (lf 8264961099116549947444) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1513262256791060552) (lf 9002749776382260445198) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 7852433461)) (node (node (lf 11745222791) (lf 109961363914776) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651826838) (lf 1130538755796418572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056403) (lf 9076861016248450646038) (lf 2056403) (lf 2056403)) (lf 3350935)) (node (node (lf 101715094462613) (lf 112163608428616) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523341879) (lf 138001997414448) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 1153049058962374692) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 15637733541) (lf 864790088797028382) (lf 15637733541) (lf 15637733541)) (node (lf 57729796874249) (lf 1130538762775740532) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823949) (lf 972886384317087812) (lf 132507057823949) (lf 132507057823949)) (lf 3375481))) (node (node (node (lf 13355835527) (lf 1144008874291871788) (lf 13355835527) (lf 13355835527)) (node (lf 29140480991253) (lf 9371810780636921724982) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308434414017740820) (lf 738671705970737172) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204310421687)) (node (node (lf 83418980840614172431630340) (lf 15033171998) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107974297) (lf 1130511268542185492) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604055) (lf 891802890870849572) (lf 8523604055) (lf 8523604055)) (lf 3244303)) (node (node (lf 14832279693) (lf 131955757547606) (lf 14832279693) (lf 14832279693)) (node (lf 1153027620231151800) (lf 1130533261190987832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1108004266729979942) (lf 1892455) (lf 1892455)) (lf 3424585)) (node (node (lf 15772000427) (lf 1080969471201902622) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 7231952413996934955016) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 13503521126143666995246) (lf 118760544010310) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 26941055131685) (lf 1144026463994478622) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 7305793433487435923464) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 1107994367903793222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1122313) (lf 1080959579020197934) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8855401025763917086774) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672326) (lf 81369229557780) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1144050111280365750)) (node (node (lf 10268876933) (lf 100067101294636) (lf 10268876933) (lf 10268876933)) (node (lf 106115288703129) (lf 1130537656821645332) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114603743) (lf 1071946878650023972) (lf 17114603743) (lf 17114603743)) (lf 3162391)) (node (node (lf 120958896734348) (lf 819738698689265688) (lf 120958896734348) (lf 120958896734348)) (node (lf 565315) (lf 1130512371275055172) (lf 565315) (lf 565315)) (node (lf 7986864231) (lf 1098979471933243440) (lf 7986864231) (lf 7986864231)) (lf 3457357))) (node (node (node (lf 1335435) (lf 13423108168) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 864785692092792876) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827939109294114897932) (lf 140746615816200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856913489) (lf 1099008059235991632) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1138699) (lf 105558753960000) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 8855446073854818779212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 972867689532129302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056435)) (node (node (lf 84023517546408279848181766) (lf 123156980039726) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564851) (lf 1130494776941264932) (lf 1564851) (lf 1564851)) (node (lf 876645) (lf 9002893903664964468772) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 10773348927599370608674) (lf 7379508360984463310872) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1026932878649893058) (lf 140754334302278) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1908841) (lf 140753863868464) (lf 1908841) (lf 1908841)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 17046986878) (lf 9463472261) (lf 9463472261)) (node (lf 131403384938639) (lf 7084369475098456277038) (lf 131403384938639) (lf 131403384938639)) (node (lf 130856783528134) (lf 675618014800035854) (lf 130856783528134) (lf 130856783528134)) (lf 16577896691)) (node (node (lf 13758472325) (lf 139646433132611) (lf 13758472325) (lf 13758472325)) (node (lf 135802102669463) (lf 1130538755527983112) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 891795194960723990) (lf 680011) (lf 680011)) (lf 141304358904001)) (node (node (lf 13745439023113) (lf 117659958689846) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581245) (lf 1130512369261789222) (lf 1581245) (lf 1581245)) (node (lf 1925315) (lf 140748494864420) (lf 1925315) (lf 1925315)) (lf 3522869)) (node (node (lf 10847144912192639614982) (lf 1143997876692221976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466154191170060422) (lf 1130537662458789992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 1098997068683182136) (lf 62129722712141) (lf 62129722712141)) (lf 3309929))) (node (node (node (lf 2617368583) (lf 139646432993310) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 9371810779537410097204) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 78070694674446) (lf 1728595) (lf 1728595)) (lf 134706416615604)) (node (node (lf 12013707411) (lf 131951596797976) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1130512367651176462) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 747687701318516772) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 101715094446217) (lf 139651399532616) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 138004547862576) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 828753596270444582) (lf 15906709733) (lf 15906709733)) (lf 3178821)) (node (node (lf 15637880997) (lf 1144013269854748702) (lf 15637880997) (lf 15637880997)) (node (lf 110514274869385) (lf 666607517010395144) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080994218402152620) (lf 1062957271447371844) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3539321)))) (node (node (node (node (lf 548883) (lf 1335326) (lf 548883) (lf 548883)) (node (lf 59926672416781) (lf 1080981565829988382) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921925) (lf 9002893888271801679880) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 1071975471858434118) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1188989884648439812) (lf 900827139937992756) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101716973740197) (lf 1080969471202066496) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 891794095449096212) (lf 119311441748167) (lf 119311441748167)) (lf 9372058511608756486326)) (node (node (lf 810731505810817156) (lf 11543412780) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516157) (lf 137998776008726) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 7231952429390097743908) (lf 1843297) (lf 1843297)) (lf 3490079)) (node (node (lf 6509813785) (lf 1080947480969068568) (lf 6509813785) (lf 6509813785)) (node (lf 1614019) (lf 1130533261996294212) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 118760543928368) (lf 7986798631) (lf 7986798631)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 13690830915) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 8855337969871575646252) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 9076861008551869251592) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722695729) (lf 1099008065946943596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9597722763) (lf 1144021520621748288) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 1130493675550572552) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441666201) (lf 7305658333195195957270) (lf 119311441666201) (lf 119311441666201)) (lf 208914994659388)) (node (node (lf 118207768879239) (lf 105565196386356) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056371) (lf 1130512369127571492) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 972886382169604132) (lf 843843) (lf 843843)) (lf 3326247)) (node (node (lf 11611185285) (lf 7379562404179991855128) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 138004682096720) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175145191) (lf 9002893914660080746552) (lf 16175145191) (lf 16175145191)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 83568521404440) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 9371765740242601426990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130856783495310) (lf 6789140487533087719438) (lf 130856783495310) (lf 130856783495310)) (lf 16577880243)) (node (node (lf 1171471) (lf 1144046257687216240) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 1130511268005314572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 1107967979624726550) (lf 1827037) (lf 1827037)) (lf 141304291786944)) (node (node (lf 31337759301641) (lf 109964048269376) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 1130533259983028262) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 1098997067341004836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522871)) (node (node (lf 12282290311) (lf 819749693805658142) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 1130537662727225452) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194605) (lf 1153049060304551992) (lf 7584194605) (lf 7584194605)) (lf 3244399))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 8855337974269622157364) (lf 12282388627) (lf 12282388627)) (node (lf 16309182611) (lf 1062927584633421838) (lf 16309182611) (lf 16309182611)) (lf 8523800691)) (node (node (lf 14161436819) (lf 12080021534) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 1130534357884059662) (lf 35737953542169) (lf 35737953542169)) (node (lf 761933) (lf 747687703466000420) (lf 761933) (lf 761933)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 131955086458956) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 138005219033136) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 891803991053746214) (lf 16443613413) (lf 16443613413)) (lf 3342661)) (node (node (lf 127555698213028) (lf 100061195714590) (lf 127555698213028) (lf 127555698213028)) (node (lf 128107668906181) (lf 675614716265152520) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080994217999302828) (lf 1044953873959944260) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 11678277678) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 7084360466799689891884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 8560181037701221892104) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 127557845188688) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268778631) (lf 900827140072210486) (lf 10268778631) (lf 10268778631)) (node (lf 101716973625493) (lf 963880277192114248) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610110881943) (lf 140751985082388) (lf 122610110881943) (lf 122610110881943)) (lf 7852597305)) (node (node (lf 47832447000599) (lf 139649520484396) (lf 47832447000599) (lf 47832447000599)) (node (lf 516139) (lf 137998776270870) (lf 516139) (lf 516139)) (node (lf 141302345474265) (lf 8560118002699601379364) (lf 141302345474265) (lf 141302345474265)) (lf 3277089)) (node (node (lf 158336117096472) (lf 8264916047727113371672) (lf 158336117096472) (lf 158336117096472)) (node (lf 1613893) (lf 140754334285892) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 134148203872304) (lf 15638257863) (lf 15638257863)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 1597524) (lf 2483101701) (lf 2483101701)) (node (lf 34637770711055) (lf 8855355984270085161004) (lf 34637770711055) (lf 34637770711055)) (node (lf 990904631520952460) (lf 7231862344203410636812) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577312604388730732592) (lf 9076861061328427384936) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 13624270987) (lf 963880284506996808) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 1130511267736879112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311374549144) (lf 1098960780235505686) (lf 119311374549144) (lf 119311374549144)) (lf 1720444884563509310)) (node (node (lf 819738705199775878) (lf 117659824472116) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575925) (lf 1130533259848810532) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 9076689887159191650340) (lf 1990885) (lf 1990885)) (lf 3457327)) (node (node (lf 15369281669) (lf 8855301930079440338968) (lf 15369281669) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 138004280311912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145161) (lf 9002902921859335503928) (lf 16175145161) (lf 16175145161)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 100066497314846) (lf 13221666949) (lf 13221666949)) (node (lf 62125695688749) (lf 9371846805035894243374) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 972867688995258382) (lf 62128917192781) (lf 62128917192781)) (lf 958549)) (node (node (lf 1215997190170861578) (lf 98966247473176) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9076653869361651925158) (lf 1130533258238197772) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 140751985098774) (lf 1827019) (lf 1827019)) (lf 3195139)) (node (node (lf 3825410057) (lf 123158187999296) (lf 3825410057) (lf 3825410057)) (node (lf 8523358271) (lf 140754334040102) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 8781695104366632828964) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 8486322024707295297670) (lf 819750793317302302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 1130537662861443182) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873101) (lf 9076897063737167347768) (lf 132507057873101) (lf 132507057873101)) (lf 3457393))) (node (node (node (lf 13355786375) (lf 1008900885470511148) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 7379562420672666271798) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1153052356020912142) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 7986667575)) (node (node (lf 46732801122309) (lf 13690830878) (lf 46732801122309) (lf 46732801122309)) (node (lf 11511056563710617616408) (lf 1130493676355878932) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510338135) (lf 9076545771971115532324) (lf 6510338135) (lf 6510338135)) (lf 3195149)) (node (node (lf 253979) (lf 16107044948) (lf 253979) (lf 253979)) (node (lf 11806208975238779568176) (lf 138001057972280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 1062940778772955174) (lf 16443547813) (lf 16443547813)) (lf 3260743)) (node (node (lf 127555698196616) (lf 918839882200645662) (lf 127555698196616) (lf 127555698196616)) (node (lf 1044953874296258756) (lf 7305658325498614562824) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826572574767) (lf 9076843027138708570180) (lf 69826572574767) (lf 69826572574767)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 8855247897879028072492) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344237589254090412032012) (lf 1062924286098538504) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1974385) (lf 17181638736) (lf 1974385) (lf 1974385))) (node (node (lf 110511187370117) (lf 900827140743299136) (lf 110511187370117) (lf 110511187370117)) (node (lf 6936804533563976614036) (lf 9371954905720602493000) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 6789140491931134230550) (lf 135804116164807) (lf 135804116164807)) (lf 1693418338862825528)) (node (node (lf 84022336846697872777953286) (lf 109962840309806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564861) (lf 1130534358420930582) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 882795692287361060) (lf 140752589668572) (lf 140752589668572)) (lf 3260709)) (node (node (lf 1368227) (lf 7379481339386699038744) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 1130533262130511942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 140753326932016) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 8855446056262632734764) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040681615) (lf 8560027917512914272268) (lf 16040681615) (lf 16040681615)) (node (lf 141303419347177) (lf 1153056760375722092) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1207006484530044932) (lf 1008918473160097859) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 105015777091751) (lf 1130531058946473992) (lf 105015777091751) (lf 105015777091751)) (node (lf 761939) (lf 9002839852772854530070) (lf 761939) (lf 761939)) (lf 9445881521099733975230)) (node (node (lf 963870386017198214) (lf 105565330604086) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 499765) (lf 140754334023716) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 1062939679261327396) (lf 1990887) (lf 1990887)) (lf 3309873)) (node (node (lf 1368103) (lf 918817892505059352) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 138005219836022) (lf 15503794375) (lf 15503794375)) (node (lf 16040960235) (lf 1062950674377605176) (lf 16040960235) (lf 16040960235)) (lf 3342691))) (node (node (node (lf 1543577607) (lf 109955994902558) (lf 1543577607) (lf 1543577607)) (node (lf 1369155862660497452) (lf 7379562419573154644020) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1513271052884082760) (lf 9076536752677232869390) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 7852433461)) (node (node (lf 95667109314694) (lf 112160387203096) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653868811560468630) (lf 1130485979371716622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 9076870023447705403414) (lf 2056395) (lf 2056395)) (lf 3449251)) (node (node (lf 119307280507029) (lf 13422461000) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228243487) (lf 16844980272) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 9076861023945032040484) (lf 7315693605) (lf 7315693605)) (lf 3408193)) (node (node (lf 12416508041) (lf 918833285130780702) (lf 12416508041) (lf 12416508041)) (node (lf 12101532530700077023300) (lf 140753863868443) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507057823917) (lf 8560181070686570725444) (lf 132507057823917) (lf 132507057823917)) (lf 3408249))) (node (node (node (lf 11208417415) (lf 810743601377476654) (lf 11208417415) (lf 11208417415)) (node (lf 33538930286629) (lf 7896107283534492270646) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 7231862348601457147924) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 140204310323415)) (node (node (lf 10182981059645083369476) (lf 16107044894) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 1130512368053829652) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 90165322580004) (lf 6376054815) (lf 6376054815)) (lf 3260687)) (node (node (lf 12617678988) (lf 139652339056726) (lf 12617678988) (lf 12617678988)) (node (lf 1153027620231151800) (lf 1130534360702631992) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 9076861025044543668262) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 11745452171) (lf 1144019866924613662) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296242312) (lf 828737103596027912) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503584177088541573166) (lf 1044943972181082182) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3408255))))) (node (node (node (node (node (lf 155655) (lf 10200834072) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 117653516222494) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925323) (lf 882780299124572168) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 140750776565830) (lf 16175194343) (lf 16175194343))) (node (node (lf 40133852209159) (lf 1144009973803499566) (lf 40133852209159) (lf 40133852209159)) (node (lf 93091568025198314593337380) (lf 9371909859828724056118) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12617996332616565440534) (lf 828743700665794580) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1144050111280234678)) (node (node (lf 12147957909) (lf 105564659515436) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 1130538756333289492) (lf 12416622745) (lf 12416622745)) (node (lf 1827031) (lf 1098968476816900132) (lf 1827031) (lf 1827031)) (lf 3277079)) (node (node (lf 2080563215) (lf 900803493189894168) (lf 2080563215) (lf 2080563215)) (node (lf 581699) (lf 138001863278660) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 107757508788272) (lf 7449927751) (lf 7449927751)) (lf 3490125))) (node (node (node (lf 1597579) (lf 13422362691) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9371810775139363586092) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 140751984984072) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913457) (lf 1108015258624950352) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1006739467) (lf 963875879145463872) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 9372026965513663807564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 8560027923010472411158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2056427)) (node (node (lf 100615582834835) (lf 131953073193006) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564843) (lf 137999715532836) (lf 1564843) (lf 1564843)) (node (lf 827459) (lf 9076680879959936892964) (lf 827459) (lf 827459)) (lf 3227943)) (node (node (lf 10773348923200854310916) (lf 7084369463003828371480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 918844288368394372) (lf 16846094416) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274569) (lf 882806687403638840) (lf 7047274569) (lf 7047274569)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 17046683715) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 7379517380278345973806) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122059348295822) (lf 9076473702282449567758) (lf 122059348295822) (lf 122059348295822)) (lf 16443662547)) (node (node (lf 112711552835717) (lf 1144031961552699459) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 140754333794312) (lf 100617327796375) (lf 100617327796375)) (node (lf 679963) (lf 9076689879462610255894) (lf 679963) (lf 679963)) (lf 141304358772929)) (node (node (lf 31337759301653) (lf 123157516910646) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 137999850012710) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 1044953871812460580) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 12282355879) (lf 8265105198911463276568) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1130538761970434152) (lf 1646665) (lf 1646665)) (node (lf 62129722712109) (lf 1108004267937939512) (lf 62129722712109) (lf 62129722712109)) (lf 3342697))) (node (node (node (lf 4764852231) (lf 783720904101576748) (lf 4764852231) (lf 4764852231)) (node (lf 12282405043) (lf 900818887158333492) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 140747018207246) (lf 5839167571) (lf 5839167571)) (lf 134706416615604)) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 137998239399950) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 6789149506826970382372) (lf 794717) (lf 794717)) (lf 3211529)) (node (node (lf 119307280490633) (lf 13690896460) (lf 119307280490633) (lf 119307280490633)) (node (lf 17114341567) (lf 138004682096688) (lf 17114341567) (lf 17114341567)) (node (lf 16443580645) (lf 972878685722312742) (lf 16443580645) (lf 16443580645)) (lf 3195205)) (node (node (lf 15637717129) (lf 864791188308672542) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906183) (lf 972858892499451912) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855504637150434525356) (lf 1071964470836330564) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 548894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 1144031961552699422) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162635) (lf 9076680864566774104072) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194287) (lf 140751985492038) (lf 16175194287) (lf 16175194287))) (node (node (lf 9740205143286557491204) (lf 98966985932852) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716973740181) (lf 1144019866924777536) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 1062930883168305172) (lf 135804250415315) (lf 135804250415315)) (lf 7986913385)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 1130504671606538262) (lf 499763) (lf 499763)) (node (lf 6510338129) (lf 7305739405685070168100) (lf 6510338129) (lf 6510338129)) (lf 3178785)) (node (node (lf 6510092319) (lf 6641602569237720039448) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 1130534361507938372) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 14496170032) (lf 6912794663) (lf 6912794663)) (lf 3342673))) (node (node (node (lf 1089541) (lf 13691805772) (lf 1089541) (lf 1089541)) (node (lf 61027123601455) (lf 9371846803936382615596) (lf 61027123601455) (lf 61027123601455)) (node (lf 121509793800333) (lf 9076473701182937939980) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722499121) (lf 1108015265201700972) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 918844286085726280) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 1130494775062216712) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622395033) (lf 747680006884605974) (lf 123709622395033) (lf 123709622395033)) (lf 208914457788476)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056363) (lf 137999715794980) (lf 2056363) (lf 2056363)) (node (lf 106994141370981130044981282) (lf 8560181053094384680996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 15369347237) (lf 7527136356769936703512) (lf 15369347237) (lf 15369347237)) (node (lf 1630279) (lf 138005084799056) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 1153029269094957112) (lf 15638257865) (lf 15638257865)) (lf 3375457))) (node (node (node (lf 11074117765) (lf 963853888912908312) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 7379562416274619760686) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770662473870) (lf 7231862345302922264590) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16309182643)) (node (node (lf 25840603750411) (lf 10200793112) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802505322663) (lf 1130512367516958732) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 140747555340310) (lf 1810643) (lf 1810643)) (lf 141304291655872)) (node (node (lf 1677893641) (lf 112163071557696) (lf 1677893641) (lf 1677893641)) (node (lf 4362592311) (lf 1130534359494672422) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 1108004266595762212) (lf 1876069) (lf 1876069)) (lf 3178809)) (node (node (lf 15503515783) (lf 864785690750451742) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874311) (lf 1108015258624950299) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129722466349) (lf 9003074058645175894072) (lf 62129722466349) (lf 62129722466349)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 900814494413422636) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 9371846808334429126708) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771729391762) (lf 1071934784022380558) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8523800679)) (node (node (lf 945853788350218387) (lf 12214255646) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543157) (lf 1130538755930636302) (lf 4362543157) (lf 4362543157)) (node (lf 15101305037) (lf 972868789983297572) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 972878684850667668) (lf 139651667968076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 17181925424) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 972886382303821862) (lf 15906676933) (lf 15906676933)) (lf 3162439)) (node (node (lf 127554490237064) (lf 963870381587218462) (lf 127554490237064) (lf 127554490237064)) (node (lf 119310502109321) (lf 9076473698983914684424) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 1062968272469459012) (lf 1957999) (lf 1957999)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 13087653934) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 7379508371979579588652) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 9002902895471056437256) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 129756868477008) (lf 16040911023) (lf 16040911023))) (node (node (lf 110511187370119) (lf 963877534855512118) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702591025317) (lf 1008916274136907848) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415303) (lf 9076861015148939018260) (lf 135804250415303) (lf 135804250415303)) (lf 206716105818216)) (node (node (lf 47832446984211) (lf 98967723868206) (lf 47832446984211) (lf 47832446984211)) (node (lf 516123) (lf 138003206029334) (lf 516123) (lf 516123)) (node (lf 1153045214564942040) (lf 9002839860469435924516) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178789)) (node (node (lf 303139) (lf 8855211858086892765208) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 138001997496390) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 135247849717808) (lf 15638257831) (lf 15638257831)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 14362001475) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 9371864818334892130348) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 7305649320498383061004) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192107241) (lf 9076870070726705397868) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 909820592747806859) (lf 1080973874818842696) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93696104703966975552176150) (lf 1130512367248523272) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1008925627905540248) (lf 1107967979624464406) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1720444884026638398)) (node (node (lf 963853893275631750) (lf 123157382692916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575917) (lf 1130534359360454692) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 1153030367264423972) (lf 1876163) (lf 1876163)) (lf 3178801)) (node (node (lf 99517413499013) (lf 9371810764144247308312) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 138004548747372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461640) (lf 1153030368606601272) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 105564055535646) (lf 13221798021) (lf 13221798021)) (node (lf 62126769446959) (lf 7084369478396991160372) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 8560027918612425900046) (lf 62128917192777) (lf 62128917192777)) (lf 958517)) (node (node (lf 1215997190170861574) (lf 100065759117336) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9076653869361651925142) (lf 1130534357749841932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 8707908120375079010326) (lf 2056415) (lf 2056415)) (lf 3219847)) (node (node (lf 10330428896601853558792) (lf 131954281152576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309039) (lf 138001057775664) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 9003056033251550101540) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 12416508069) (lf 963865983540641822) (lf 12416508069) (lf 12416508069)) (node (lf 44535120437257) (lf 1130538762373087342) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1153055657374416952) (lf 132507057873069) (lf 132507057873069)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 1008900880973979692) (lf 10134610055) (lf 10134610055)) (node (lf 31339638579237) (lf 864791189650931766) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544200348022960848916) (lf 675621313334919188) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 69826975031351)) (node (node (lf 10182836929063844724740) (lf 688158) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719541) (lf 1130494775867523092) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 828752495148138532) (lf 8523620447) (lf 8523620447)) (lf 3162383)) (node (node (lf 221203) (lf 17046683732) (lf 221203) (lf 221203)) (node (lf 141300197744825) (lf 138003206307896) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369543845) (lf 1071947978161913894) (lf 15369543845) (lf 15369543845)) (lf 3293511)) (node (node (lf 3154485291) (lf 105558753935390) (lf 3154485291) (lf 3154485291)) (node (lf 972888033719779464) (lf 747672310303211528) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503584177088541573222) (lf 9076861041537218084932) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674276) (lf 7379517379178834346028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100344827885064449117683724) (lf 1071931485487497224) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856946281) (lf 1062977062656868432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490004101) (lf 918839888039215168) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424759972) (lf 9372026963314640552008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 7231862349700968775702) (lf 135804116164759) (lf 135804116164759)) (lf 206716105719864)) (node (node (lf 84023517438318590189256710) (lf 112161863598126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1548467) (lf 1130537656955863062) (lf 1548467) (lf 1548467)) (node (lf 140752589668568) (lf 972885282657959972) (lf 140752589668568) (lf 140752589668568)) (lf 3309861)) (node (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 1130534361642156102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1108016358136594480) (lf 16577781959) (lf 16577781959)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 16107462768) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971407) (lf 9372026947921477763116) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 9076536751577721241612) (lf 14966907023) (lf 14966907023)) (node (lf 132507124990184) (lf 9076897093423981297774) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11610988683) (lf 1080976071694614604) (lf 11610988683) (lf 11610988683)) (node (lf 105015777091735) (lf 1130533257969762312) (lf 105015777091735) (lf 105015777091735)) (node (lf 761931) (lf 9076626829067826954262) (lf 761931) (lf 761931)) (lf 9445881521099197104318)) (node (node (lf 963870385950048390) (lf 109963377180726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499757) (lf 137999849750566) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 1071946878650286116) (lf 1892547) (lf 1892547)) (lf 3375413)) (node (node (lf 10846928735012479320070) (lf 9371864807339775852568) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 17181925592) (lf 13490512007) (lf 13490512007)) (node (lf 16040943787) (lf 1098979471933440056) (lf 16040943787) (lf 16040943787)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 5637693470) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667154990) (lf 7527136372163099492404) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1513271053890756684) (lf 1153011674090078222) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 16443654372)) (node (node (lf 1204243) (lf 10201235480) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1130494775464869902) (lf 1515577) (lf 1515577)) (node (lf 1126021967398977738) (lf 9076897045045469675542) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3482023)) (node (node (lf 101715094462601) (lf 117661166649416) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 16846094384) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 91264834207782) (lf 7852564549) (lf 7852564549)) (lf 3440961)) (node (node (lf 15637880999) (lf 98961684070430) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077006856) (lf 140754334679156) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132507057627309) (lf 9002902928456405270596) (lf 132507057627309) (lf 132507057627309)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 819750800632234030) (lf 13355901063) (lf 13355901063)) (node (lf 31339638464533) (lf 8265042165009354391606) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509764628) (lf 738671708118220820) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 140204310323383)) (node (node (lf 10268876947) (lf 17046683678) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719513) (lf 1130531059751780372) (lf 106115288719513) (lf 106115288719513)) (node (lf 8523603999) (lf 118758262046756) (lf 8523603999) (lf 8523603999)) (lf 3326223)) (node (node (lf 14765162636) (lf 131956428636256) (lf 14765162636) (lf 14765162636)) (node (lf 140750441922748) (lf 1130537659237564472) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986815079) (lf 1153052357631524902) (lf 7986815079) (lf 7986815079)) (lf 3375437)) (node (node (lf 15772016811) (lf 963880277192015902) (lf 15772016811) (lf 15772016811)) (node (lf 5167996939) (lf 972878683709046792) (lf 5167996939) (lf 5167996939)) (node (lf 13503584177088541540398) (lf 1062958370958999622) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p29245 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4424d81d50d0e089c3598cfd1a8a1ae469f85bb0c46161c2fc4fd1811a3f3e01780371a3a0e342b48fcd87da0eaa7e5c1df19d93f2631d8d449f8f08ac0e14fc5870e1a247a784811a7e161c1db4fc38eee3ed40e14fc18dde3efe3ad87791e6d3ef67d38fb09cb700440108e5a9f773af46a04fa79f4e1cb27dcc011003a3ede14c810c9f0306640a582ab023a3e040e24fb58f5a1caa7d9c19907960e142d5861d0c3e34fc6a28fb10e4a1cb43f4875b0f721d9c3bc839b076e3e5c2e284811a8614bc2cc86b90c821a0a7d8c199038a3e6c0e182a91a86089c2cc86b91e9e12562a1861a8923125424884de9f5f3bd43df4fad845a070a7d5c5430cbd3ea61f68d389f4f1d6c3bc8e309e130e3c1f28f089f4b19142b9854c8eeb0e1403583cb09063e5c3ba81229f4712e41dd84b29f4315cc7854f9f871a396a7cec149011d3e6e1588f849f3300d40188c388eeb0a9c3ba4f978b16120c1db4f958f8a023c7c9c7ad0dd90b6e2cf807507890b6616c832505b53e460228f62823f018c0c3811e9f1f01d42cd849307893e160cc8f849f1b1c9c7c5c7d90df53e2624c83c49f0f06640e18f2d011d3e162c1806903893e0e0cc80e1028e0aac0e281231f031ca4153c7cf0e0d0a8e153831f05453dfe28383bb09453df628085189ef7140c28e46bb8a16182c35d4ea986da3aa209ec339067e285209cc13d003a04e2334c401088d198e33485350cc517b601180c11cbd17a62f685330bd13de63f987338fae1cca05ac44d088a02d406e4f778aee06ea7bac2d1058a07b27b9c02d01820eb27b8c36905a53dbe07181368e6b14c4299861a84731cd411c4f6d8eb61f1a7b5c6d30f7d3da6071810c9ecf02b406e4f658a0e137a7b1c0ad01951a2e35186ce8d0f1a1c29e868a9ec306747afc5a103a93d762778ee29eb70774124442586ca10927acc4cd09a21112290c38d09de0eb228fc521099a147a7abc4f11dc53d56402875986361d8c3ac4f53856a1ffc3a5c7e10e953d4633a867113553d3e2cc86b90d093d36342868305a212927a5c3650c353d2621e84de9e8f38c478c80909e37018478d4f45855a07127a1c22b12353d061b283789e7f018401a8f1a9e7b1b94369c6d31e771dbc7184f39803e153279bc58f1c630e1c1da4dc79c621a546e34f35870e01b41db4f3384ce0cc2798c19d0b3a1532797c19902920ac404481c51e5b395c37247f987a21fe2795c44309bd3ca632b865512653c9e04687198e323c963f486e68e771f6439d4f238b56070c790ce570f7d3c7e3f387368ff33c143fc808c9e3b3bd43c44f1b870e0ed40468f198ede1fe63f386e48f231fe43fd87909e2f1a3c5d84f1587b60f3c55b4b0596fe09fc5824f1380de111a788c4751e1f1fc43cac7e10f293c3630c80dd088d3c2e1c683ef1e13012c1d54f078a9a1a9432584de9e0b0e1c0cc87230ede071433a83b69e070fb42db4f018c92197a77fc2eb05e629d277ec35106e91f7e3f8869b0dbb1b743ef4efb86721aaa77cc4e70d513bde1c2839a87630e1c1d84ef58fce1dba0d3c197034d3bce03880a29de315b431c85e31c8e1792777c06f00ea111a776c8e111ae046c4674eeb867a1aaa774c18b11f9191e35286469dcf0e142aa83d507353b962b6865e9dc7140c28c46478c8e137a770c1f90166037276fc6a30a121a0435e44bf867e1744357442583f2093220fc41f097e109276ec4e30a210e0e1b386be87030e0c18e83809db701541d346d7801e1b5c36a4ed99c9e1eba384c7e10e113b5e1b686c0874b15a41d24ed58aae069a769c49707893b461688ebc9d9f09bc1984d7b8d2635ea766c26705a93b2e02a810c9d93038c09d46c18d461b023a8c7cf0ea13b1e1c6819b00ae00b2216c56f085a0e92762c7e90e013b0e3df87cb8fce1f2a760c57700ae0ea23b5c7ad0ed53afe3f487189d7b19143444ebb81ca0cc2390c0e300a60a6c08646db8db61c8275cc4ef1d6f100421a4eb5833a0752759c0e902693ac607181349d5f13c47224ead8a861982755c3091d0d3aa6351850b0c321afa753c19d0b460752381c7cf0e051f263ec87c88e8b191432f46e18dc21d12752c7e90ecd1e763fd879c8e631fbc3984ea38fda1ec2750c79d0ff61faa3d1c7b70f453a7e36e87a09d3b13cc74dc34503053a663b587ad0e3d391e2798e469d2f1d9c3f487c09d2b195c19e86ac9d2716f42f24e918e861f843f84e8f83f20922746c5930b6d17860fc85e1035e087a745c5310d091f562cc86848dbf1b7c3ea4e899c9e1faa743c34306f13a1618483789c970c14725425186560942741c0c503053a060cf81a1066139fe0fc82229ccf399c4b146e38dc61d1c15a4e7d869e397273dc75d06e939e60d5834704391d063f787409cef0e441c984de9ceb20a4412802c9ce709941444e7188ce11e2737c467091139b62e682129cd7099c734c1f9068e0cc2733c25912113996177865706ea1aac3aec7ed0eb9398e1a48e61820e060272fc18302fe0d240864e5d84ca0ad272dc5730755396638b8e578fce1c8a3b0c6e10ec11cd639a86b69003025409581708e6b20043eb87349cab0db41b286cc9ca7038c0164e518fa61fb63f787ec8e171fec385470d8f6e1c32727c7fb0ff139361818e4b86820de2724c347043d391e0648e458696060a721c0a102e5) (ReplayFast.packedGroup 6 0x1f9c39e870507561d4c0288c39133a0aa40ea82270bf2401c12e499d994631fc0708d1117e6053400583c7024612040b684b4801734ec005899d00f6314c03a8bf3010233b402c8d3919fa0f9c0cc859504563f4437687ad0e563f1c0df858d0b120aa46a18d3f092e1a1c344860b0a6a16da7f5c5951fd53f060cc822b01223cb40df499d801634ec4ce81e91f813f661b386c506fd3f167858d1c9f8334ec0058bf31f8233b4695858f1fb233f403b8c5300b23f147e350319a7e40be2dd8d3c9f8f06647e34fd997e6328c0a48fd91a7140b628185169fb32fcc7e78059011e1bbc3ad87791fb1409632286829fb301646958fc11fb1402e6a18d3f1faa1a1a7e0c1df133b3f0469c809500e601bc0388ca31a220fcc0a58ced1a22328c1558c53135233f4115900b13393f066958bf31a72344402c902500fa33b47e781551f8140967e78d1100b2328c812902d19d940960a69024a05b3444651814d1f9e016403c8c53030e022c37487d90e26064c1b98cfca0573504141847301f540a62918e3087670e1c1d95027830e0dcc0c95025811e3cb4811c2ab1f5140860c388f29f07078467680690b1a3e0a80fc167203b011c0514fed86ce39327dfc06d1f7e3ea2005c00b17e634ec7f68ff903d2344465183eb03c233b4155893f05b23b4c69c4fbf9f7e1cb24d2cc7f1a223504151828313493fb60058bf31a7607a47f6501b828631fa803c20d1a79400e1c683aa9fdb34ac80181e119da401c688806d0282052c651815118fe34e4071901b1f52024c1548fed1a85406e2c7806d070e1cb43ad877920330edc80bc4810969405626c84d50945404e3488d40a0232534807c34502f940361a28378a0173dc41b4832b048d401677a83b68bcf1d9c3f4806d0bcd400e0f09003200a328a804c1c304be3c7e78f8722a00b4014803c3f31a71401646d81611a71400e69c83f319da3444155810f19fa0dcc4a6893f06c60b4c18f83789f933f2469f50018fce1c127ffc2ab03893fbe1c680511fdd0a4e24d82c502710a3e149828f06613f067e0808e9ffb100422540938332024a7fdc14d19463fe67c48d388ba716ec2e94ff789021a1a7fac0e102453e262ca838f1f113f861c78fe09f130f9c7c44ff3871e15a402883e307553fc61c382b11f2e3ea47dacfb50eed3fbe21883a89fd715a47f54fed893604ea769c38f0b260f9c7694fdb9a7e0b3e2c38e30801734ec167800a9f9b17e469e4f199e3202422acc0611c610b3e2a785591fb63f3469c42c985920b3c1984fcd8b2a0f9c7e64fdb9a5634e42918fda8ab3153c69e85590ab6350468e838d1fda16541f183c51a7212041f1838d0ea6126424b83ab074a31fc6518d4300a2100402e8fd1028a038421b86e509de1f9c33184b90e0a0c1c09182af1a213fb66958d3d0ab634742a785270a4634e4030838d1f9e0fb43a9808d07560e9437780510eb61de41db8481096213bc0bf4fe5829e31fa2f3c7711e6d002e69d800b1fca179a7a2c19900be024e2c68f448123024400080929fcb3f9469c4feb87c616da7f4c7451a813f9e1c2803707393f962ca83e70aca3f320adc15b1d91179e69d85e700153f362fc85b68ea70e347e645e79a56179c68881df19da1d4c7f1c58f1e353f1639187e70dca02343a9cfcf1a71179e0308d391f9e0234377875b0ef23f640308d391f9e023437687ad0e7a1d4c377875b0ef21b9c3f48767070e15940ce85971fc60aa417481d5044e33f412d825f040618747818d1d0736102c2f385430b7a34fc2c383b71a8a19d47e28d429fc7165c7e783870aca17e47818d1d0736102c7f18d430d2235047d5cfab0bc53f8e2cb85f919fa3f3c1c38fe51fc605040a68153194631fc24d8ec89fc70e1c2b28f031a3a3f8c1ce4fe59f9e15942cb8f031a3a0e7467e82d1194605347f1c7451a82196c17a45f98c7a3512005cd3b1a7a17e40058d389fc300bc01b8d1d07c615a41d54fdf83fe0cc2792cf250ecd3f763228fcb8ace197a2c2c6230bed002e2ca838f07ce0f1424c84971946350c02e8fd10dce1bbc37686e50fd21d6c3d687e70f721f443958705001633b4006c1990b1a0ac40e2400b8b2a0e3c1f383c5092e350c24c8ca300160abc006400b8b2a0e3c1f383c5092e350c24c8ca30902002c006c1df1a21002e02e814d0d22048c6a08d45001a002c2b385b70c3a18ec69f85bb0b0a17dc336852e8bf334f46958d391a7601847e7808d0dda1eb439585f905523ea467685970dde1d6c3bc83871f96328c7cb8d431fba161c69f8d450d7218ec0e383870c36150c1d984810d053f7669d8fdb9f9e3c6a17ac37305e93f3602a8fcc9f9701847e7808d0dda1eb439585f905523ea467686ef0eb61f447e98d430b163c6a7d4c1990b1e07122fcc0611f9e0234377875b0fa21de41c38fa919463e5c6a185f91fb13ea637687ad0e7a1bbc3ad87d10dce1fa43b387b90dca1f9c7d48d111f823f2a7eccf3719d93ea61c38fd91a86162c782869119da35042b38cfd06e6165c0ce8cfd03aa089c12f825b0c3a173c2db8fa9073634727ecc3870b263f4c24d8ced0d0e1a240cc858f0c8214bc2dd8fd79a7e3f5635c8d448bf3165c0ce838703aa089c67e8d450bf2161c69f86b90d0e12041d945f9870e0edc24086870d661ae469f85bb0c4617e27e9c597033a)) (q (ReplayFast.packedGroup 6 0x242c0838701f20edc240838d165e05a402a84b3075a141429084df0852109c7cc8d3d011e18b41d5c6ef1eda16aa005cbf3001216940fa81ef00160aa426a8d2b071e02042d18ea7078a141c1138497091a350c37d83ab18fe00cc070870107b210b468e47378d1e3502382cf6d0ddd10b600484971a8615fc24684810a0e0e3c02e8b2f01121bbc372875b0fce1f44382811f18a610ec22084df1a7e10b4313902f0bf51c063398964875700245978169075619cc4dd46fb8c323b5a26ac05d00120e1c2c083d301f23e5c1db8d430902168475e86871a82154c26a86eb98fe00cc04786ef0eb635143e386b90b56189c69f44d582d212d207cc00907a63c6205ec62d0b55002e02e80bd18fe00cc070800b1a560e3c04085a3078a120409187070f9e1bac044400b817a31fc070803300ba00241c3858107a6002c047830706021b9c3778a590fd21d6c38087791f2e0edc6a184810b423af407c865b1a8102f60b4800b1a5602042d1838f02d2002459783c50a0e125c2468d43017a0eae1ec8d1d1db612e4277844c817b05a400489a905f21a3c3318d4080170174004838707a626a41618d431e323e5a004c0091a7640d469d80bd0016328c03f8ff883ab3cb4044400b83aa0eac1588d431a72075415483ab00be066469d80bd0b2a002c1e38ed3092e01ec344868718a614d42db861d0c1633f426a8d3f045616240e141d5817a34ec69c81d519461bb603f8f8883ab34ec67e81d50ad2347401b83ab00be066405e86ed00f6314c11581bf0e461f9c372814901111bb669d8d390756017c0cc80bd1da6350c2c686fb038907560ea8d38887f10fc26f41d58756066402f81d51a8616340e287230fce1b9439287e90f72002c1e38d3b017a16542db80091f9e1cdc03f8ca3011205040a28c7f1f7217e46a08d1d0c86157c1c286ec8e6f0eac0cc805f03aa350c2c681c51a7602f47c48ca30df7052469d8fcf0e461f9c37283ab00be02220eac00b078e34ec05e85950b6e187469c83ab00be066405e8d3b1da6135403d81d5037d1bde1c7807f09420f1226ac7270fb21bec39187e70e6e1b941d5805f1a7602f47698fcf00f6314c115825f0112062c06b43ab9a7633b40ef80099a7234ec05e800900ea3e246518ed31a86165400583c7071e0f142408d111f063f4a0eac22b18a500260f58d3b03c22fcc69c8cfd1a7602f40408d111da6350c61c800b078e34ec05e85950b6e34440408f89194601747698d43055e3f847fd838f078a12040ea8c5301121b943f386f70e0a048c00480d304623f220eac00b078e34ec05e85951a2202047c48ed31a860e3c1e2848d0a0e2cbc21d844109be404c0ce8b2f07560754120823b1dae351428a86631e021b3c1a083308757351428a8f0105ae0d8c1b586ce817b34ec1d58bf303d234ac05e83ab17e601cc676858f00e2328c02c83871a763444811872d0eb61de469c84d50b263f3226ac0bd07562fcc0388ca31a2233f469d84d51a3a02547d085f91a8231fc1518283028e235226ac0bd07562fcc0398ced00e2328c6888d2b0b1e01641c390230e5a1d6c3bc8fcd017a016469583ab17e601c4651807319da408c396875b0fa21de40378c530456163c69d84d50aca34f48188d3f1faa14d41c390330d0540c62dd86230bf5135605e83ab17e601646958071194601cc67690230e5a1d6c3e887250fd21ee40378c530456163c0cc801f00420e1c00583c71a7616dc26a86410c8a35042af86ed8a5e351431d863d2061135630e854d0b7217ec7e443ab817a002c69583cd1a3a34ec1e38569004200441d5444d8802137a224c44909aa113205ecd2b017a1bb469c503583d22fca815c0d320131f9c37b47cd8fb21f32376cd3b03d233f40058d3b17e601841e68fcf1a3a17e463f86ed0af6165c2c88ced1a7e066411681c30e461f9c372814f01111bb667e8bf31a76002c1e383cd1a3a15a40ef8ced0b1e06642db85f918fe3f3c030814f0dd93c7e78f825c8527058c14946ed81121bb43d6872b2012070a05ec0bd1a711d3e2c7806d033208b43a75009845a3f223a9c199201102f605e8d2a8e9f16ec0e185fb0e5a1d6c3e845f98ad21d4a05ec0bd0bf22fcc3a7816119da3444036800b078e40ac6a180930e5a1d6c3bc80a3002a163c0368387026e40ce24083b8a057058424d84b4a00f1b0c7eec5050a393f4e80f8c7e9fa3061c06b474f817a33b40368d111946408c396875b0ef2163c1c3874f1f9b350c24183b8933b0dcc12f474f80160f1c05e8ced00da344467e8ca320461c8c3f3874f055617e45f9901f18fe051c4ce8d1d1f42350414182f4933b02f42fc8bf300160f1c80f8d3b017a33b40368d111946408c39287e90e0231fc0a3804101c23f7481545f9810a07aa05ecd3b1a7202f4030899c817b33f469d8d110bf23f346a180bd1873159c80940bd9a76344400581e117e60f3468e80bd02a61d4c63f40bd871a34ec00583c70b2e07845f98fcf0b6e0eac1d28051081630e404486e70fd21bd46a2863d1a7a083405e47558ff61d5418d4fcd9a76165c00583c709360b44344853503c216dc5f98fcf1f9a02240a084b49f9b1bbc3ad87d11fa63f324cec1e117e517e667e8d3b03c2328c69d8597033a344400583c717e60f347e7814d1a3a0e342b48f030c3a022437686e50f5a) (ReplayFast.packedGroup 6 0x2c469c439d814a328c80d8cfd0016011c05281411a560024597839d078e0f2c69c8d1d071a3e846a0848f074d0e76651839d19da171408f8d388b8b34ac00480a50b020e1c75e875b0e5a3ea408a83b70eee1eb43e28f191a890e76005876f001234ac2c08d390b8a3ebc08f80090d2a1a4c05e8d41073a350a2e2cd2b0b8a3b6e79d8d109cd7133426884468eeb15bc7f7472386d239aa0e2c2750219029669c80a51a56002c0048b2f02ce07141e383cb1a3a0e347d08edb1a82123e25a84b909de1a3c2808d43091e11320e2c0a5023e34ac3918ced038a34440ad8ca31a8a1dd43f387bf19fa3c6600485810ece16ac69f861d1f79314e3ad872c8c3f1ae4343415b8016059c023800900e2038c7db8d410d1e350c162849b02b5071608f80090b020e1c34a86931a82350c6a286451e3234f40e28ca31f861cb43ad87790f8e0edc2d584810c3e1dc469f41c5823e002c0b380090b0201c4071849b038a1dc43f38d3f0f7e3f3a391c00b0e461dbe0ee8d108e47047c0048d2b0b021a543498d411a8617143bb87ad0f8a3c6469e80bd19f9171600486931a861a546a086451a8a16041c383b709021dc47ed41c583320e1c391876f038a0edc154848102750aee15d8330823f002c004854f0aaa3f12052cf6d19da029469580091a7217141e383cb1a3a16a467e800900163e846a08d450d1e350c0b58c7f0526328c070811f05523e1439487cf0e0e405c091411f801216041c38f230e5a1ca43ad87cf0ef21f44383811f045a34fc35c90330d0d047e63f80e10016012c0b580090b020e1c051806f18a6047c69f83b90bfe12047c4411f8d721a1c240811e9e47002c0cc81c3045a34fc7a785351e151ee620084368dab141c33445c5814a34e47b68ced18fe34ac2e286d519451dc62cc8f988dab00242c083871fe233f46a186d51a82154c3b38d451a7e1ae475e875b0e5a3e147d882a90c3a1a1c2d58481200a1efa36ac00b1f42347402086d48ecf06643b346d5801215547f88d430b023eec36a45c598fe34e40cc80090b0233f42e28d410aa61a3c6a182c509361a1c7ea8d3f0ecf08b43138f228c833c842d545c5801633f469c8199001216041c38fa11a3a15540208fb3076e1dc43bb87e90f5a1ee43b387c50b5618b469e85c50ada190432f4fb399fa0664004858109023ecc7d481c3055219d4116900a9f771e840044fb380123dd62c08fa69edb029479dc1dd00151e862c08f6a814b029469c47758012160479d40a59a220024695800b014a0f2c68e8fa10f41029668880091a5616040528ca30eea33b40cc86931a863e9c0e282a900121a546a0864509363db47afc5310cbd1dd60528ca31a220024058c3b50012169424d8f750b423db2052cd1118fe34ac005877519da01cc69580b1014a314c4d2c187119d02960058c7f1a221dd46768cfd033a03840048581070e26941f780a493733ebc2d54775801216040058ff11f861a546a1872d1a821d6c7d087c71a3a155402086d59f660e7678c8d3c814b34742aa8041014a1b546a185a11ebe091469f86270b561f043df87e90fce1d9c3b7839d076e11cc2408fba8dab0abc3ba40a5801216041c381c701ba029471887710fd21b54403800e934b00242d281ed033a33f4688800b165e028c4d280131fca26a41578d430b4219147af86850d12091412082e90a1234fc35f89ad0c4e1b144dc4fe5838e0372058c00b0142043c68880091a5616041c385a519fa07b41b990111fd23f947b38481048a0edc69f87770c4e1eb43e28507088a02c47fcc4d9094d3fa68108c529fcb002c0508fe51ece072c7b68d43055e120c53e4fe5838e3d9a7f0c401088917b627985ec9fa7126425a47938fde1e4a7e7c61f0b550a6614c86628b8b00241c28555073614bc2d5840b0b7218742e28d3d0ada178a7e6c38507393f260cc81c49f8706642c18ffe9f73066416782371f85002e0058cfc9f5b160479e4f998d721a0a7c4c6b30d0d3e0e03e819d05a23d7a7b6c0090d2a3eea796c5730cbd3c662b687449d7b1de40048d3b8b0238c261cc5250b552fce06c802c937706647d647a18d2a3502380c485085b132c3d087e10f51109e2c18fc6876b1a4c6a140f98aaa15f431385aa8017002c69c40b1801216ac34a854f1fd1002e00485a503ea07bc0058ca302c60b040588499027102c600485a503ea002c65181ef00fa06745f98b2f1a560e1c2c083d300c2109c1fc838d01f20ed424083b70ede1f9c372814f18fe038c02a802d011a3e640bd80b109210ed607c82c102c601f421640f980c200241e98581070e03e41da442780c200241e98581070e0b040b1807d033a109c3808481076e1dbc3f386e5029e31fc071808d005e00dc68e838d074e00b425c84ef0bd91c060b1842d8276038c7f2442780c200241e98581070e058c07c901880172fcc0a48bf300ba00242d281f503de002c1e3842701020f8468e83850aaa00dc04786e70dde1fa43ad87670f8e1f441cd840b0e02350c24b842c8e0300241f08d1d0aaa0f1c2bf85ab0d1e187431686271a8234f469f86eb8ada13562de85e2885b067400482c31ebe1a1c11386190d6634fc2be86270bfd109e00583c717e6017400485a503ea07bc69583f9070e160407c8f97076e350c24085a105861a2475e86870a6a192c6a085530dd6))) (q (q (ReplayFast.packedGroup 6 0xb6c3f787f905b2003c6218c4d1f2e3122007c2d91f1e018c0ca84b713fe27a408b800f186630f2007c385014e00f400744b79e5e3e5c79b400f81a2217400741958fae33a201cc0391daa3ddc78c4039896e320403186f3079230d463e80a70072061c06886f90dfa1bd438a80bb08a20652379c0631a3630dc01e8415014e061c05d86f320120342640cca10792327a25bc0750fde1fe425b8ec1014e06640328fa50fae0e141ea803d19023cec07080d1001f3e2c00747d780ca31f46908d0d01c2061c3eb4fa5994e0f5464f4f9998aa00247c08f8d057e3e2261fc7370ed130ce6198693187d3e5e155893e9f1f329c64e869319553e3667e80750fde347c1ea8d469f1323cc0c38ca49f033e040258e6b20060e9c7c3c56f0f713e06025899f80ea267a7bbc0750fdd3db60258f4d8ad2400a202c405016d3cee0c38ca69a33317462b8693189933d616c88f911de23fc33b8d191e4633d279bc18719313cbe0c38c9c9e470aac1568caa9e43105477b47e9a0523bda15fc0710fd21fbc15f4f1998a20f2462747e98fd20afe15f8045008e3c16735817e8fd30afc00a8071026e01c43fc839b0012057c0b087e91a253c0e74b8ede9af73c8476f47fb9af634bc1ea8d1a896f30f41ea8c34857f01c415f87ef0ff600240f081e919ce313467b8d0f00ca34e41e48d131a1a05842b483a90cd2140c25b442780ca109a778c58303853b7e2aa85aa9db7166c1e242bf9a8a0afa76acc5707aa313a760ccf107aa33a24cfc3c50a62400a15fc7fb057e267a75ecf1d08c1267e696899f1a3b0774689499f801234f46b342bf8ff601c400483c50ff215ec2cd8d1d1a26057c67f8e8719de3154032822b1d4e1d4c0c5818f0272267c15f824e9d4f019411581c31f1a035a743c6310c523552741cfb50ded39f67c681be9cdb10547734d7b879e0f246904d67814a315467f8d3919dd354e0338d389a5734ac35f4ced8b0218c46764d498c6218bc6a94d4582c212d26a1c4090059350636483809a7f13c40bf4d3d9a5a0f3c6a34d398d7e163c1158d2b8ef2314c0e14d1d9dc6140c2474d119a02315c6788d5506e608ac03286290ea533f669683c91a3d1fee03887fb014533b671887730e6e328e230850d096d31fe67d86311a5d30ee2818668965f0aa409c47e998aa351c6778d4f00ca1fa404947fb85be01c4004816118aa33fc1b987fb03c21fe46a384491a5a18c41e780670b02258c718894d1dea0e043df8639017a35223fdccff03da33bc3f7822b00ca34b42c78753038618bc393872b1a923e2c3bb80d31c62029c1e48c3b0eea347a3f4c58300ca1cac3bb87e91a5a0f3c71847f98b460f123f7c5950789033e06786d68fd30e6c3498d4e8fcf16343fc47e18b423d323ecc05d1e5d1f5e2c18f808fa3017c7c347678b061d9a05ec55101791f3e2c38fb88f7b16f477847bb9af6359a3dbc33f1cd91ed602d84268f5b017c7e347ab871a3e923d4c06d1fe11e9e1c38f968f4b01b48114799832e3b523c6c5691e051e1e2798e82834b065c0d241a9832e06a21cfc385073d1d8e1708e7c831305d40c441bf833206fa1dbc387076d070e0cc81c2838306640e043b9870e0ee2055c76301551d363b1874c8de31edc37847858f6e1ed23c0c7b70f311d6e3db87868dff1d6c37f46ef8eb61bba3bbc7ad0eed1df63eb87848ef71f5c3be476f8fc21dea3a1c7e10e851b663f786d886371fbc18d47578fde1e02383c7fb0e0d1d1e3fd87468e2b1f3c38a47378fb21e32389c7d90e251bd63f486f48a5f1ef4297472d8f7614ba265c7a909951c1e3d284ca8de31eac26546d98f4e132a18dc757063502ae37880aa801f1b6400746fb8a861792167c067059d1bde0368fa885b70e3c16d46eb83363dda35dc6a30d751afe0368f368d7b0d9474343838d460e0a1d2c38d0749194635286508403067c10045c58d461af22e0c6a30d7d06ee0cd81ba874f0e341d343ad871a0eb2237c6a70b810f161c783c484e706841394393872611ba1d4c38d07510ed628586fa8737167c37b429386d63b7a112c0811d4d02c61c68ec0814b019c0368c4880170cac19382d48013089469580a500da33b4004800b03ba02c46884225801600241128d3902c23f4a112c00b07d234e2004c39b1a22002c6518009076a01ac1498d2a844308841908224891f134422543b5814a002c1cd8d1100120a4e1498d38873b183c31f439b801607746518ced073634e40058069014a002408f8d43073a1a3c6a08143053231fa1cec00b00d2029408f8d43056205ac0048cfd1f0a1cb4394875b0f9e1f44383839d0246037c0708c7f008e3edc39b439d8012002c08f8d4307d201d41c7858309020f142cd8d3f0c4e08b433885fe873734e46518ced1a22002403480a500160a4e08f83b482b70fa403a838f0b363e3c1e2848d0872137c28a8fa2823f0fa41c7849705b5029600580091a560e7405283cb1a7234747d08d410d2a1a3c68882931a85029669c8cfd073a0294688815b18fe047c0048d2b0b020e1c005848f1a861a3c6a08fa11a3a01042e28ced0ece3c1469f87e70eca1efc1cd80bd0b56102c69e861d0dd517160528eda891f047c0528d11073a002469585810016077424d82c519da1a1c3b38fd6814b0e7405280091a56160417580b119da3e9c7d440b18012) (ReplayFast.packedGroup 6 0x310e083834909e606024d2c0430aae16ac3e08ea51d7e3bdc0d3840b04063e424c2c4411c6d071602181c503511fa62c189848faf0f1c1f08df71c4e189476f42db85820b6c11247cf878e0f6c3f78e348f9b163c036822d1a551ef62c083cf1c621dcc77a87370f7e1f5a1f2c2450b3a3ad216dc1c70271051e781803c823b03840a3811c814b1684768400f87ca029400780090f7a31443e68c4300d60f1c0f08c57189616043188f6b05b51f361f287bd18a2029400783c7001207840ee8c57189a312c2c0863106e60b6c3e1873b04be089c7c1869318b91f1e17f83788f7b0f943e7800e8f1311743c587891d4a3bd43f441ff8c62189468240d784ce0a7206ac1ff0a99001606b800501a916e6077802c87cb02940ee83e4857f0afc71843e580120f9403380a5001e0f1c0f080a10b720fbc3e387cd1a2a269463e8d590b161a447188d570ee61cdc627846118fe356c3de8d488f9b019c2c086311c621dcc77a87cd0f7e3b7c2d58d291a1a14942a986931932349469389ff1a451f1e6808cf919ee160434986951c621f1c77a8c5a8b73019c00483af033a0f1c1fa8d131a8e33fc34986950b0218c46a78d4d1aa238c42d087ab13fe1dcc2dc8d4b0f9a326611885fa98ff35547438ebd059d26964d28ca698fb0b4409c43e5814a003c1e3800918fa0f9463f8555193a07743188d0f0d261a5469a8d331a6e168432289ff0d0632646984ca18b7e327e0578200993b00243188555014a003c1e383e90b46347434986951a9e35346a8864513fe1a0c6a58c998d6615f411885ff1d8616aa640c0631fa131fe63f8d2f07e634b263fc3e907d6351a63ec00f19f60fa467f4c5f807a10545974c59881a1c1a62ac4f30ff5313e28684b2987f104c7734b2f987e11721f2c3e507d22cba1f2cd2d07ca347a624c6bf1e3a116a61ec36b066130e621783ac986701a47e140a5801e0f1c05283f307d633bc62a80651a5a34e467f40a5801e0f1c0528c5719e234046a98d2f07d2351a38ac64b0ee1029600783c70012029438a8c49189601a42c186310f9e31443d48c5d18aa0fbc62785551dbe1d9c3df8c591cae3e14154861f18bd1f3e1f48c548e2b002400780a5078e018c38a87cf19ca33ac3188c7c8f9f003c1e380090b061f3c21386310e56395c3bb87bf0d7e3b7c6968b2f87de346a3e7c063078e33ec3d487cf1f7e30f468282a90c3e342a38ac3c707d20f946198cee814b003c1e3800918721c546248c4b18a2160c31880a518aa0fbc6278f6b1dbd1c56004800f18720f1c38a8b2f19ca33ac318806718fb16047188ef50f7e3b7c67483ef1acd316e3df8ede965f00240508065165e160c1e38fc91f7e395c63f8d2d0f7e0fbc76f8d1a987b019469a8d391a1130e61e383e907ca33bc62a8c338b0633fc68f8985884e18c46bd47c78c4a18c46828d091a0e27fc68546ff9c6218944dc46f99dea1afa25bc4ef0865003e007898485b716ac76f8553189e316c7d08c54801f0b6c0f0800e857f3c7422e400f80120afc00784b705b61be403987f903ba30e4004806318661f1c37f814b19da3452619cc3319ed30e66198d0e807b00f473649ff8c8a1dc237ccca700e61fe4650858100ce38c43b98737194a326c3188ca285b71be416d8f7718a2312415f8c43096e07a44ff46f985b612dc00782bf0df1261e2af8fcc8dfb052c67b46f983d230e437e86f903d2339c79b89868df3019c69c86f919ed30e60f48f771a1e3284619c187130f052c4c342db85b626124cfcfc91f6a0eda4c2c2bf096e003c63e8c428f8f061c4c342db85b612dc00782bf0f8d1f5e22e85ab08161f5a3e3cc7d0e291bfe0a58d1285b7002415f84b700ea3b6c1e2857b1872018c16d899f130a33c46798f3719d23394312823101ae3b7c37f87c6930b26140318d091a0a0ac411b81871879267e61982bf133d31f646d895f022623ca61ccca7193232a403282370c4a070c3938e570f9a1efc61c85fa896f003c25a84b6987b39f406b4c378ad23c2a4d2c14b134930d62788e5e986701d41e285311e1512de0048c33096e3152619c0730ff2078469e44b7896e002415f899f03d234f24cfc075078a3294677857b19fe26160c38ea6896f0afc0078d13194a061c652814b119d06560c38984801f06540b5899f189a12dc15f800f001230cc0f08c5718960dcc318894d0d26258c1c086c518ba168434186950c8a316a619cc43189231440b589ff8df231324cfc195096e003c15f899f03c2408437e90211941267e0b581672042002464e8ca7193639ac1b9863111e625344b1885d1a82258242ec18f129a1fee1a281808dfb019c37e8c988faf153c1d447159932019465086fd9a72326a37cc2ab1f7d12de00782bf00ea0b6c3f787f9032a05ac68c88f305b23cbc79b8f23127d065615f800f1f123152007c009057e003c7c6816702d606543fd81e10012003c15f8f8d02ce05ac0ca80090ff611242c88e6b19023c640c384b719ea1a0c25885030a3a14d4379c63b0b6d12de224850b0c1619a447e845311e9065603a87ef0ff23b6c1e28ed51f4a15ec0ca83d51a22345201cc5932049003e25b8039001e01141d386690a0612c225bc039001e01140048f4d1a7900e60078045133d003e0a082bf00123e047cc816702d600e40078f04822f13cc0bf400f80ea)) (q (ReplayFast.packedGroup 6 0x8bc6cd86270b561f147c98090845f001471a80ab1aba155c71b857d07fe08bc7c987c50a1f1bfc2d543ff828217fc709815b185a017402f8cdb1afa05547178dd109320b6a117cc3701bf056c0468c2c815730dc0ad8c2d015631cc02d808d015631cc71b80051c6a15f43728f930f961f146cd86270b56149464c40ab809e17fc709838f033601ec056802d019a14ac64b8c37017238dc0028e350afa056c6168bd11c4e366c312814f01223e4c3e28edf0b5637dc2a780ab00ba336c07589b8815738dc0028e350c4a15f40ad8c2d192e053c0488f930f8a16ac29485270a4a1ba439b86e50f961b9c06f8bcf0dae17ec22e84610bee08bc11483ff0a1e1ad405588048a57013c2ff8e13071e066c61c8c7300f602b401680e70bfe14ac7094c39809e30dc6cd815b185a016c71b80051c6a15f43138231011a1ba47c9873b0f8a097476f85ab040637dc2a986eb053638e261bc5ff1c26056c61680371bee38dc0028e351c4e189431f89bb8f9e258a4dccc39087d269605887cf87c238ba2ffc15b185a018471b80051c6a15f42ff80511bee15544dc80051c6a38dc37fc6271b3517fe713815b185a018471b80051c6a15f431283a91c62153c2aa87731bee1cdc22e840b07590ea62be86fe800b001470989a51c6e00147098d9b07521f346be43a99c6e0014709858702b630b40ed8f3f1ab90e9602a8f9e824700dc78d400582b630b4002805d194500166cd8e37000a389c314807b0b2a056c61683a9192e00cc67680890dca1ba472b90010e7609f46be83a5078e1f3c1eb84811c5e37dc376856919b6038409182a920063ad40288057044e31046ae820904b90e9671b8d9b02b630b41d48c97006633b404486e51cae09f46be86e71d7e389c31483a51bee17fc4cec1db1ab917fe2b18ca90bfb077c6e843a58dd21cdc71383e308ba102c1d243a99c4e056c61685fd075200bc01a80371aba37dc2b583e3200517f60ad8c2d07ae17f21d4cd9b1c6e389c314815b185a023437386e50dd23a9472b8737075217fc62043a98752014c02a8d5d19ea37da1d4c45d081610546fb8569075117fe71b8d9b04fa35f40ce800500f60e3c056804d005a039c295cbd102f610fe21d843e84fb16244dd40059b3638dc0ad8c2d18e600146e8852b1cae09f40ef8d7c8be71cdc374452b800a3744295815b185a016c372808d0be602222fec2cf1bed17ce4d28e1302b630b471786ed186d14ae0ad8c2d006a07946ae400582b630b40028037006637dc18dcc97059f17e4717400582b630b46cd8e370462016c68886e70dca3afc72b8ef50f9609f46be8597059e384c2fe80050a5618740ed8d5d0152034c71c42cf934a0b3a13ec5890f59034e1408d0c8153159c2db40059b3638dc5e7823102b630b463e805b1a221b9c37286e90e76402400280d30152267472b8ebf188213fc1b085f30d6a3f1c3fe8d7d03b635747f98df70ac606a413e8277063517f61f38e2e8a5717f429585fe98fb056c6168d9b1c6e08c402d8031014e31f4688c15b185a0234044814d02a638bc66d8c970dda17e470983cd1bed343e2b18ef69a1b15840d44cf58ac63c82679c58719e300c478d4403880611ba626c26705ad03ee62680fa99df01447a64ced82b630b40a28ca398b6336a63ed02b0dc9316e3768e2e986f052466d43a987c60ea24d2c15b185a1fa61e88e2682b738bc3f489a51c2601d4022815b1ba205ac1f480a2934b056c6e889a50b0231f24d2c15b1ba231f46cd8ca3134a01cc0378d7d18e6109c72b87bf186d26963f480451c5e056c6e8816b0146328c7178d9b078e0fbc7138df7130a269462d87be986f389c4c2c631079e16aa3f4cc4102b637446cd81e303d207746ae8e351afa155c104858300761c5c38d8ebf1cae1cec3e0842718e6389c31885ab04ba0f3c4c2415b9c5e366c3f483f31c4e056c62081e7186e35741108cdb04121bb467589091c26012c1e48df6986f043c6cd815b18821fa416f81e703c235741108d7d05b20824155890482b738bc3f483f3008a33ac66d815b186e37da675c1611de5056e3f481e71aba010c2b18e2f03c235f40ad82df021e0aac65282d90e4a3afc65481a9192e0bc40b388d699d30d8c72647e99c6a1fa471349b9937238c2640cef71d2e16aa3f4ce2f0d2a38e47d08df71b36056c31883d51dbe1efc3f483e91c26269462dc6f91af926961ea8d9b0c62051c6208edf0f7e3bd47188067134a31ca3f4cc5b1aba1fa40ec8d7c8fd3366c71786951c723e846fb815b07aa18c40a38c41008a3b7c3df8e570fd232946398cdb00de05840514c5b82b6366c71786951c723e846fb83d50c623b7c3e08ebf1946010c2d3c1a904ea198a0adce2f17a2316c71a85a70afa160471e8e371c26056c1f4844102c231cc8108cda98b738bc6cd8c5b03c235f42c785891c2638dc376844119b631cc03482ab045606fa62dc7271f16316c7178d9b0b1e16247098e370dda110466d8c730456320201dc03b0412069a673c6f31c7932a6020827f0351329e24083b8994b01a41558fc8994738bc2aa85531bee3e8471c49a5934a07646ae4c9d825203ba63fcebf0f8216aa63ec1e91c693176036858f13751bce2c886f2930b08b44c28e1298b707846be4c578c62389a628c34306f20c9c1114c4f8a0e3ff2626c7030e39) (ReplayFast.packedGroup 6 0xaac7e18e131c6a061c0b883e713d10476067815d1c5d034606780e3014e056c6168c7300b6000c6fb8037011a1b9477a80a91afa04d409c807f0902384c2c783b6814f056c61680031bee0f5c7134003819e02a46be815b185a31cc02d8bcf014e38bc2fc8e350006357401a822f0aae00d42c1805b0dce1b9475f8e570f3206a43da8ef11f92099419d8233046a02ee3aa872f0425000e0548d7d019e015471785f91c6a160c0ad8c2d18e6016c2bb86d7057e400c2058e13078e389c35f87730ef23c6c6248f8b0dde000c068818d0121029e08e8e35019e0154091815b185a31cc053803100b60e9c20580bb0dce08ba05dc15b185a00c437a80ba82470f1c0548d7d02b630b4639811d1c6a160c37f86e51cae1eb46cd411d859e033e64b815b185a048c6e88153015235f40198c7300b602243728e57047a31cc0ad8c2d00b602a46be8c970066048c6e881530112033c66d858f0b06384c62d8e34819f1b948008e570dce066465282ab01c214b40df80cf023908f67e38d9a8247325c0918e351b3602a46be815b185a00cc639805b084e1cac7c9822f845e0232091c15b185a00cc0548d7d18e6016c0918ced1c26163c6cd8fc70e563e4c3f4808c8247056c616803318e6016c04480a91afa056c61681e51aba00cc639805b0dca395c6cd8fc702f2163c71c8e130ace38bc00283e719cd02a60918e35015217f20bcc561050a022438c81a88153048c71a815b185a31cc6cd805b02f2357401a8d110dd21c4c0548cdb029a409a054c15b185a055403e81231c6a056c6168d9b02f2357401a8c7300b634443738ebf01a638e42b380a9092600142ce819d058e09fc64b80e3047a3104110820911a108f6166804d1bee07162b181c482f3048c0ed8e348153048c71a849318e600142ce8141015237dc0ef8dd1133a0b1c13f831a8153048c71a815b185a31cc02d80a91c7217f40ad8c2d006e34443738ebf01a62672054c15b185a00dc639805b028200142ce8493024638d40bc808b0dd21c4c05441798ace0f1c2db40a99b36048c71a80a919b60504639818703260dcc2fe40a98282048c71a849302b630b46398d9b000a167402d8bd100fa077c6e880a91d6a076c1138243047a357401a80890dce1ba475f873b01a638e4163827504fe325c071837304b6082462081790662192413942cd809a0e347b942c782b630b401a805b01121b9c75f80d31c72159c3728ef50352148c2b18df70b6e056c616805b058d02a60918e350282124c63980050b3a02a44ce815b185a016c01a80890dce1b9475f8ef50352148c2a785631bee16dc163c3e3078e17da054c2c7059a056c6168d9b024638d40ef8dd10282124c63980050b3a016c5e88405066208f40ed8d5d006a0a040448e390dce1b940548ebf1dea0f1c29285230ac638c46fb83e31c2514960ad8c2d006a00142df81a70076080c64f8c40880b0c8409381231c6a077c6e8807d02b630b46398d9b033a016c2928df7071a15a40ed8d5d04fe325c02a8179005a10141d6452582b630b40ef8dd1028200dc04486e71d7e076c6ae827f0ac6325c01d81791881048e0918e130a4a056c6168c7300b6366c3e78df7006e023471386310aaa1b9c7528ef7081a3f3427486e90e6e124c5e78461134a258c1dd897a934b13d423387008f9f048c70985250926366c62b89ba8bf701441d342bf87c2400a091cd9b18e6048c6fb8c57057d048e2c0815b185a0f4c091449382b630b4639805b0c3a17ec24987cf1c260afe0ad8c2d00b614a46ae858107a61b5c20582bf1c4d1f3e24989a5188201443e78e2f07c20e9a3e7c9a51882124c214842f0f9e02045e887f907fe38ba4d2c525092618746cd815b185a00c404689a50dd2102c39b845d1c4d26960ad8c2d006202343738ebf0fae26946ae47d78aae00ea36bc57700ae0eb2249c61d02b630b46fb83d9006e155404686e70dd23e4c7528ebf0e6e1f147e68edf0b02384c0028e3d1c4e37dc2aa815b185a0f642498d5d03ae374434a8e2f1c721874307860b08c208942868fa30cc61b3c1b18e4a8927056c6168df7006e06a413a865b092517ee0028e350c7638f2294c58107a600d42ab83aa8a1f00dc04744938cc638e2055c0e70725001671b80051c6a124c2fd8d5d0156155c2be850e815714a466d84930156310471b80051c6a15f40ad8c2d0f8a3e4c37f8c7300ee1b5c0ad8c2d0156310424987c51f2614aa37fc03100b602322fdce37000a38d437f85fa8bff038c14a810c8bf738bc2ff8f930f8a124c0558c411c6e001471a857d02b630b476f85ab1bee153c02b8cf10bf6384a2ffc52919b6124c0558c411c6e001471a857d02b630b42ff80590daf017c0308d7d1c26389c31281471bee38bc24c83e10ff117fe249815b185a02ac620852b80620232294c49302b630b40558c41006201747ce852b1aba056c616805d092602ac6208e37000a38d42be86e71f263a943e28e2719e214a401e8e130a9e37dc02b8e2f0bf71f5c80145f79c62384a295c15b185a017424980ab188238dc0028e350aae389c294c0310afa18941d5c3ab0119149e2bb8057200514960ad822f1859124e0ad8c2d000a08bc71a43ff8926123426f40ab800a38d40ad8c2d015608be1ed8e2681f703ec0d440ab9c6e001471a857d02b630b40558d5d0aae)))) (q (q (q (ReplayFast.packedGroup 6 0x25840c688da856702e41594d578eaa1cbc1084d5589de3dea6a9c4f11ef5354627790068d3310842618510856703c40be428784ca0d6c32b82e50ce60a1c34c82b3034616940de81ec9a9f0c8418e831f038e092435c82d49a9b099417282869a970d141be42c789ee0b1a6a3c1f704aa084a69ec4ed097d34e620084329a6f1d0c3f885be86331e1423f84130a21081618c8205050d34d619b82590f6e0c547324d3386ea0c4c1444d31860e05ca697c6710d6a1ff43f685be9a53195434d4d278f2a11e2692c1d11ee1175e2ee85d70a99348e27d8c569a4319c468fc3550d691f1e1b187c69a3b195c64b45f78bee23ca68dc3631a330bf41bc4d0d84ca0b94624471389ee0b322fbc7130bee2532651c4670ce211e43c886b4986f13bc28c480183560a723cdc5f50d6d1cfe3838795081b103423a46e18ade400a34ec6f10fe917de2fb834b1c8e344c27886f5104a20a44ad81811a1a328c078895d066a13a432d869d127e09941708c370512043c096873f12be1d1c33a87628d3b17dc68986f51a1a0d2c278818112ba196c723895b09d220944148ca3066a03c409588010956059c4af846705de11e43cd87930dc21f7414581a3039a0b640f8866b0b4a1a72400c8010de9345673d86ac986f30dc19a84ab12be119c32d82ef08f20a24370879a9a27063c4b04c99839a0b4a2fbcc99031e17dc4b04ce784ca197462445f799321bd42fb8ce704ca3432688c4ff059908f6275869b047a1ab2686c34b09e20604083892e99cf0c1c6734cf589e23982678c5cb19db0dd43ae86ae99cf0b7c497895d0cb624bc1a58e4709e206044ad895d01e213a46244cdb89e2328a656c4fd023619d47374ca39d5e060402680bf01fe00b264cc7131299325e1328c49867a312263ec18102d23b8a639c4f1030130b633986b509261a622fbc7130bee31cc61689ac98e71bd4180893e98b7183c1244c578ce21ad2616c30114e9267e0ba84e7067a1d543f58e948e27267c3898c2c98930a243a18c418fe21ab261cc12d061230de04a8170985b0d0c4b283671d092fd67518ef897d7041c1504a9783560a7a4dcc34307d51c4e389899f152e0bfc18284ff127e25744dc892e97d3196c34d4a9797d213fc1a1837906c62a5c3f58e4f059a24fa54bcbeb152e1ed45354beb89ce3a544974be986860de41b1893f09fe0b343fe87ed12ba0d0c1bc83270caa13ac35485c317a306ac10f4bcf81e20602528c4ab1dc51c4e4cf871314830c2435e49e980f200b24ddca4114a2291c4dcc42f0f691c4e4dc8e470d9213fc1b0896312b624742fa87129373267c278834303020e040b4902c934b195432b8a66933f17dc46d499d89e21bfa4c3c7f50f0a14423f4c2cd0caa1ff43f68ef88f9f0bac33982cd0caa14923dac4eb1d2917de0c689611d5e02fc0a0834b09e20604026818b129a17dc4b286ff12c61ed42f785f5123a10940fc836501b639d405180e301ca040c19886631e522b0c0a48b1e8f6b17dc4b284ff06c2391c4ad87138d6e1ff427685cb0fda1aa432a895c8dff1b247bd46f591e6062c46d4665885e3a52324ce910511191e3fe87ed1d2917f61bc8327043d17de1b386c706fd16fe27586550d5914b674486ac8a4b1a6c249c6dd0ffd10be74482cc880b1e5423a43eb86ca0dfa1f2c0f107c713c43fd431b8cee1ad2167c11505690b361ad82c78ce61ad213fc2650ea9096e1848380847b1b743f842358f46200a119c7f10dba1a82117c1c7048d07162788e9a82f713c40c1415b86c60bfc1be40df81be056c036806b17d1056e06f8bf500d22faa06fc05d00be018465640d182b23dba067c3eb1eed00ee0bd84de800b01dc729400381be03440ad8c2d000600bc01a80371aba37dc2b59002800700ec00280030882384c0ad8c2d1c4e0f44067808c8077001400184411c26056c6168e2707a210f422180cf01a22f4437386e51d7e3bd435f8e311afa148c0ce807903b6077c6cd8d5d1ba200ec01a81a9188209fc0568c97009a05ec73b84df01ce00b206fc0d101be0fb4717419980ee038c76341238b1e070a06fc15b185a37dc01b80d10b660f1c0678003000a110c220843d1c4e384c0468f1b0dce148c2c78ea51d7e3bdc6be841503b6077c6208d5d1ba206a40698ca904ea38e464b866502f6191a067c0050006056c0678c2c81a3000c002815b185a0344067c061019d03460018005019e056c61680df005e00dc6fb8033192e00c462080d11aba15dc0918295032a1b5a091c0d11aba000c002815b17a207cc03c8122832b03240dd4123815a0e340cd802d01ce1b5c21784291e55037e0ad8c2d1c6a0f4c2c08f3d01bd047603c83e481a3056c6168e3501a2384c1e985811e7d034600184410009033e2208e12815311cc4c340a789020aa44cf400381a2033c00181691c5d000e053815b185a31cc02d80031bee00dc04686e51cae02a46be823d01a2029c0ad8c2d18e6016c0018df7006e02343738ebf1d4a033c0548d7d0a46160c77b8e35081607946ae81a70406366c01d8c41009a071401180ca81a337440ad8c2d18e602a46be811d02aa048c0688cdb05560652068c11d01a2048e0ad8c2d1ba205540538c7300b602a46be82a91f82366a08ecdd1014e056c6168c7300b6000c6fb8037011a1b9472b80a91afa047466d82d90f4a) (ReplayFast.packedGroup 6 0x3c6a091c06d024502a602080a881a301c406840a58936029202ac055057d1e9e03587a69ccb0ce47324fa59cf63baa6e3cdc70d1e1a4c6e242b98ae20ae27aac5731ea91fe604087f88dd7015c3754f9f81621dd410e4f9d839a01bc0f74f9986c21ad27cbc1c71ee10c6e27d831a9f1f14141b585c49f1b167c24e83c49f0f3e1c21a4cdb8696336a754c6d11d51145e27785169f170c9c18e821e9f13095c77e4f838d921472117c369045d3e06195831f17a127a6124824d015a27a27bec3390b7d3d8603c8f609ee73dcc2254f7780aa1b827b9cf6700f61112189c1ab03e90ae6027821b03750ade15c8313056d3bc602f8ef09eab01541d64f3f80e2038c0ac813a9e7b125c3434f3b8ada3eaa79cc2850351190603683a8838719040e14f238ac63c8a79bc3d5050d3cbe051816b03d934ae0368d2a9e47010c7914f2b8086158c0d34f2780423ce2791cef71d32069a695c58f1a5532a62b18ca89e4315bc028843107593c7e31885289e3b155477b4f1b8b7a1ae431c861a9e3301fc2514f05878e023207dc561050a03ea3ecc58d0fb13c0e1ec82869de739640d34edb879a38c276ac3cd050d3b462b180431d873c9c0d34ec1829a0242757c05f0119051e1ea81469d5b15442d54e9b8292075274bc73904b933ce1e88cf29d23188c742c22d1e3e09f273ec38f088d39d61c784449ccf0f2c1434e37860e07aa717c62908b9384e0aa80909bfb08742f441d580be075413e4de39bc637f4483825512ad37f612982571225378e480892704b2246a6bec5871e350a6e029829a9a6f150c2f5452980c214a23b3c06d0ecd34be03083b69a2716f47984cf587760a1a63fc2a90ded315e1e482868a7714ec2f546db8db614ba60dc77707712fa602e814501112cbe5978ef687570184316855107a616041d54a9f9dee3c9404647399d7e1ce254ec05f04f92a6e02e81451fe91b4e1e386d2953331fc3cc4a95838e0c040f94a818baa176c2a64a6b833e0674123429b853629aa37ac38d072210ca1d2c401086615cc1d29003018a0612227c5071ff2113a2fbcde318360f346fe4287850e17dc37a4287850e253253fc3ff088d17de14388f30bee344c4a64a6f820e0a8a4cfc33704a6267a536c56d1d5a17923c0c07b094d0c662728781063129ae2ba81ba94d307240f54a67860207340f54a598a0e0f0c227424f8c32092e1278327049529561a48d7c897f13944c384be933f07dc10945f7850e17dc4a6485d8d861c2e306899e8bef17dc479891d09e20d4c42e892f1212259419a90071cce1c2c4b14a538d0238da50fc2ef05d22962005c1c7001609224ddc12d02e1217642e8f5692bf13c4528485d90ba17dc479835309fe287c24986710956257a249c6b5092626ea42ec5f711e60d4c27f8a1f05de1acc7ab84ab10ba2a543ff86710dba195c34d4a1f923a299c48e8a17066e13c4771891d095634bc53449bb85de2fa24d2c6711cdd267e1b685c0923b13c4731485d9532315c54a4829817203c469f470b8b9a3992217c4ef1ef90a1e47985f70e1610bc14342c789ce3a52143c90906120a1c163882907021b141a287c710ba29ac5378a5909f20cfc27382cd134a14b242ec107030213cc4b2896112ba256c49f84f90ba21fa2414c2c7061229b41a0885d104b096c35986ca858f0c246a08cf514d90a1e0ba828704b61b243638a9f06c213fc19d8275068a37dc3e389bb104a2a02143c829068a0c24143885d058e0d341bc485d9c5e2a7a163cdf71fb21f1c52a82c715050a1e414834506121f1c14342c783ee09944cf428786c20cec49f82c70ffa1ffc3a0874b0dba0a1a414c30902ea2a6c1c086c5153a0d8427f8345067637dc3e38a5314fe20960fb8d9a885f1c2c47985f7085e0d144b08909104a20a44ae84e70b9a0cfc2df86550fe21fcc3fa87950e661e14709895b0f0e13cc74e885d0172030407880ff1a8e00b423c891d01b6119c4af8507078619a2217c70b1cda17dc479870b143e10bc1a284f10302041c5378a9901e21f1c541826506760b9432d8d37051110be3858e3d085d28ae0e382d8885f24fc2fb88f30e16287c2e6842f067e23cc27f870b059a1ff43f685bf0d56195c1a28181020e299a217c33f09fe138421786ae943f0d1427881811456041c50b8e6d145e13fc3da87eb1c9e0b343e38a1e9cdb1b1c12d4e5386820c141be4cf5868233d271ec3450f8d335e18483451e8131c666b818718e1349e69387f09c7317d471a4e37825e0b5a71ac36109fe1ada28dc5050a3538be1b383789c4f0d9c7254e1389f211542884df786123d0205bc409016d35f6083817c9ab30d94725470b8bee356438585cd12111c2e2fb88f31ab2236c0c68961038a0d142788181009a02e46be84ff06c224246fb80c1067e384c3f587f30e16393c39986b70d6a351c2f78671123a140c2008ee312be112c22280cd01b60ffc4ae8189014639d432a81490206198c5614e138b7e25726fbc909009a02e44ad8f63019602bc27f8361067e13b435787eb0fe6393c39986b7059a351c2f7893f123a0d8c12644958a7a12526e8c4ed0d5d02ee0fb80ba9b3719cc1328f550d6935f64b084f11ab625926bdc64b0725359e2788d5a8b9f173c22a84e5067e261c3574d5d8d36124c35a4d5991e6356427886ff12c5356e3638fdc9ab3)) (q (ReplayFast.packedGroup 6 0x5b424c84b08a7b14f47af4e69833634c60d08d309c6f0d2452a8e6114df134480842a5854a1b1485a8e370d4629ba71bc6c5054a42d452a8f6700de01e471b4a6f86da39a40dc81ab1e020c1c5374e37835638da698c54b0a723fc23abc1f70caa174482942a5854a0db43ab464591d2094c47542a58a16182c85b83490d463a0436087572012036c06c82a50a1a191425c84b1020e295424d80cb008a0c1c0b646458d8a42dc3ab900901b242d40838a550196011469842a586923f1c2688fd11cea09ac3228fe9054a3fd40be47578d8a0d24305875714aa42d27e8d02f1fa2111285bc36b0c16142c36090b90d8a42d685b90b4a173099c1a4810705f642ca85bc18d032223c285ac8cf031e2362009c011002542ce150864505393fbe17488d6853b0a747f750b185d624f283ac4fd0236062231ac4530c691cbe3978d4694230d541a98a108913122474a472fa0ea1cba857c79b1d123742856ce890d5d42ae2418c9aa15316a414350a78aea1982531c65714c5428e01290a30a994126037801301450ad68529048835b06b415a42cb818604140be40e9859603a2852c023003a0372100ce770402137a851cf27004e03721fac44107e942860f681eb014216da074c0e90c9a09ca84fc0db049542762678f7ea0e719740788c489fff06ac7ff417f89e604140bf4127824e41ca3aec75d1df93d4e08d8f529fb70d2c7ed50718676081c140827720e1412e2e6904a9ac708dc6b14289866a0a2284dc5cd1cc905fe062817e8d630ce435746498c921ac284cc46909bd03be23580ef065a137a783c59f1e0d425e0798e70a097195c3554fbb8bbe3eea088c26505c60442358c33d0d612a962988571209528f674985bd210928ce51e85cb146528f65528a3ca12b186484640c7835a031a849c21d0b7a15c42f14025804a007c06e4a798cea1a6a539c35704fd298e32a8a72818f031c10e4a5b94f2296c5314a7985de0b9453c509184de0b52847c4cd091d42360e383691d1d19462368650824b1a9413883308243197427580f31891001e09280070241422e1cb847ea1130cf46e85087833606740f650858a62186a841c1151ea5420613682d6a0ff1a041da507d86ca3462811c36b204541ee2ca854ca0f30c7c16b507788ce11da52dc2e914b541d6727879aa0e709b47cb4f5386b619dc7a9831aa0e31d643fb86aaa0df3a2469142218ad60882836c6471a2141ae2b38660a0d304fc0b65067866e0842832c6730a49418e2ab81a884270cdc109401b803600440655061878e343a24ec61909392a962e88aa4891312f424447e58ada17923a6c74d0fc9417e2d08688816f07f405b505d833e0674124505b9ef21aaa7efc6a71fbd184e30986170a993f0e3528fc28eaf142c3ab8f7320b313442048fc6a0af1914745865e859f19d41675019846a12127eec46b09bd042e1a4810b20313f5e1a484f318861e1c2f68fd71f650a7614e857505411d5e285860b1fb910763ab8793083a41562628474a0a70cfc1098f790d61414619f85bea09f13ac354504d88ea131420d504b83da07d40398eb4a09301dc09a503f86ce40fa823c3670d8a394a31ac5a90c6941162cf8684a0871684342504186ce1b141bd503f8d8a404a81ec4c10f2611e2692c06f00e6091a095c12b1a4940ee339869a836f0d1c0db82b4a07307b431e838088df175c237854ca06f0f2c608503584ce0b4a819c3470216030c0be50319e1e1aa2817c3bb205b141c222502b808a028a7e9c5071fa540a62c986848027004c06e4cd586be348a2eecdc919aa0534613413b80e204ea24ac599092a1a1215bc74b056d06e62ee81b8856b030c10e411182220ad2813c50706d61a04810502586721ab2811c6810d81408630586c09fa73f4c252501b87760fda80cc1b10539405e33583b4a027182c2e050118a16182c7b9500b87761122804c60d093940160d08fe497d70c945f54fff864a0a727fdc4e11cc53fe62e681f704213f6e0648fda9feb013c06545c18a1617025f9c0db17e508f632a823c9fe7068c14e4f639ece00447b14ff18cbe0a7a7f7c65f05413fa6081810b00591276285840109e612742224fb18b6a3ec20f8c5750cbd0356195832101a902660e4809903e128ce2e68a3288df101c2374fe584d200b27eec4011ee53f6e27981849faf040c0164fd588ca12227e9c4d908893f462cf8688893b1a8c76b84df0b3e192c24e86889f8f06047e3818281ab3a0406a833093e30d4c1a789f09f9f04542444fc7809a032a7e2c183030201347b14ee19dc23d9c73c4fc384d60cc27e0c5350a621a2273ac3911ce93ef61a38fbc8403192c2a640b3816608027dec21f051b0a34198440383f6100a7ddc34b0192088a7dcc733133d37462e58dd09f6f180c303854c9f670d240c04fb181420c4a7d7c507089506e61a381b90c1307e410f46058c0a18242a64195809a0652616c35b185934d62e68d3482f300fc0bc4641879e1902756c5831d593eae2718478840b0cec10247e989ee1fa21d4c3cf075126162c089848bdb004c2f6479b86be1e6a7c3c4011f0d3ce627a8e6e8ac3158479c4edb80c23b6a529c36b14a5299e04a8a6697d300cc5f44beb86922faa54bc347152d3ea60328fc69f3313fc7cc431b86b60c6a7d3c5031ff93c6e27787b89a1f010c68742bf8b32) (ReplayFast.packedGroup 6 0x1a4c5bb4c339cae30cc59f50e9893231fe0b0813898672d5c6198b0d0d461a4c5b68b5f023e126c5ad8c7f0d0d438e0f181e721c62d845ab869516d615d4349874516d918963128b5b0b362d9a871c7bf03c607640f38329065a0afc5bc8b4b21c62e6c03690e90cd61ea4156809305aa2ed458c872b02c21ddc79a84811e7e2bfc5bc832306520de4875c37302a2269a874c1e703b2078c3df82bf21c62e6c8748d2b169543a60f38bc721c62e6c0ec8b4b0d4a1a8c1168bc31f7e0aa43ea50e78d4e1a940cd838d0aee1532871c1e721c62f1c08f8bb4a1c7079c0ec81e3071e2de435386a506520cb40cd866b05aa291c2a685750d222f1286ac22b08822baa523cb4b055a0cbc194859b04922f0c1168a4707d22ed215fc6a709ba135c269819b057e0e3c87185771e0e4352871d0e316822dc42c18edf0c622dd2871c38f0d4e137435284d709a6066c8718f070a9a166c87386931725439e07c869317ad438e2b8857521be160c34a8b50a1bf02f4869c69517990afe86990df21c20afc11390e3168a2d0c872c555130a2d1a871cd2b170a3b7c3188b96857f438415f8b7316e215544c28b74a1c316042c18b44857f1a9c35180bd21c2166430d861d1dbe2e3415f8b94a1c31a4c5c98ba30aaa26145d850df8d4e1a940cd838d0aee15342cc90d4a1bb2d0486dc69316a5435686a8b7717023e8486cc68f16fd435634a90d521af1a4c5de50d59f421a4c5ed50d3a1a62dcc5cf80f90d2a2e145d08fa11731434e8698b7d0d2a2f5486a8b8f1f422ee286ac555130a2eb2869c5810c4e03e42d5855321a61f345a150d38f9a2d447d08b48a1a32e6c5c583cd1579433e2aa8553172139662c78fa91cb23caa0e1c06d0385431610581a6a187019411581c28e731ce413050c18b9a17444b6459d8b2216740f7508380d6120c1dc41c38b06070a17ac14b05e93e5601b85811f2a3b7a742c6291d0932566138153192941d67078df30792387282cc06f01453cd62c78f3495470a046f44a39947217445514fd192c611444b6495b88ae256a7d2c33504b217347d24faf89e206127aac26521053b863ef90249d6b1954276846709ea3b743d787b10f261fb423a86ad0d520c4420887068fc709641ba47a38f461f8a73ec3611a45349e3da865d1a4d06261b081889b3719c424546519fa211222b0c35920e9049e180812681b300fc2b040b781b202da138c2710ca1350e01a800893d341744f44a7f8a0e29fa651c4fb194532761ad8d9a8f130f243c447e780da1f9a249c35509252f4624c8eb48dab0e3c0ce90c28bab0cfc3564173872239f2080c1011939042627b84f909ea283a059c2a50a1a1b3c2ea81090c7605cc059850d17a23e8c36a84b297a30c0c286834906f23e8c25c8e6b07f23ecc36b8f5521991756152850d0d9e0424307863b01660c147318ce91dc239aa1d2c4f709f223fa084c10902e602cc2868fa308910426152850d02120c143674109854a1434367810903e602cc1a08379218a1122189cd3d120d04260b980b30a1a416437683e70baa0e940b68109020212c42dc83128bab0c1c1d2c173016641641f3850d09710c4e1c78faf0786350a0b9c5d5074a0c4c1d283470baa05cc1bc83270c7a2f420b9c5d502e642d2847c4d709ba112a82cc63b089111be28384a4874b0e9423781729d6b01fc1e243bd8b4615321d2d059077a181c307863b0c7211bc05982a50a1a3ad4367834106f2100427990b7074a149c8664eb58a1a07cc1a486cf19d2089475a8e6b0036060a82cc3bd0c1e18ec23783fb218233a477043bd88de02cc22483bd216a0d041bc90c503e53f467d783c4877b02cc84790b506823ecc0c1804d0b6a3f4420083bc9fa3423c0c1844920b2006c7d787ee88df0c0c7e841fb8a9a07ec2374d1f89ee347a866c325063a0a7a0b9c10702e5432e011801501953c060cd8f0081671754059863b218233a408e81f287430fe41c683a10a99432626b84dd0889431e1a08f409dc308940f940b39dc201e405990c10606431c31e81f2a18f0d1c1818379064e2f42770c0b321823b8418186bca1233fa40c04ee19dc202ca780c19f043d25964b7845112c932762358c9c8167143415286cf212202cc78050c38b462a02780c3051cc6041c7808f58a17f34f447450918baa02cc152850d212210043678e4d06ca004c74e84f31ece0ef403c81f2a12314343678ce9212142f62b3856b053d175628682a521790ef631e8f4d086502ce152850d0b6a02cc0d590be816716d428680b31eb20fe41fd90c1060607d436b8401205e398c259423b922a24a41298958816716d431f850d071e0ef48608341060616e40f990c30baa2a048628fc3047602ca862c36306ca0892861c30303ea07cc1a086d707fa3e8c6748df70449430628682a50d9d42fe0fa90bd86061b3a85dc6dd0d3d42e647f818d11cd34de29a8d36a16f13cc2195091a16e063447388df11a2237484888d6a16f23a447b88ef11fe23d4848c5d10fd116e60cd85b8a0a7205412988129feb14e42a385ea993b09a464e453b8a6214ea2dcc19d03d50a461b5867b2121057e0b2815f0b710a36148828c987b1a8c1338c3c9fe319144784fe580ee01e481a4e6189ce4092247c3491d023f9419842a58a16182c15283490d8a42d42478e609fa30c1c85a4f0182e6))) (q (q (ReplayFast.packedGroup 6 0x2de42b5907a948b01242d281f293370f5c5d44897878e149a287c3d90a1d1eee1e983d917091afe1e383d90a4e2e120f1c52721a1037e196832905a6012426b84db03e605640f1857b0b5a16442ca84a701be12845f040df81be0ca419682d30d7e1eec197832904921a8c5ad8b45173e0ab411687a88f770cbc19482490d461eec5858b4f055e120c3d48a870bea2a123ddc6a301260ab4395877721062c743d4822d16191ea6524867114991afe197832904920cb41698b5716822c3c5b98b7d0562120c35f42ab972a0f3456341e383360cb419482d3009207cc2b581590d4e1a94873854d03e6135c26d838f094e0cb419482d30556078c3dd87a9158a2e8c1e68b928f531a8c3d482ad05622c3a3ddcaaf168a0f345a142ab871e0cb419482d3078e16d415584a116aa135c26d838f094e1a8c5f082ad0f53226c338889689430c8c19486a307eb0de436642ab96822c3c5b987a91701078e26b84db071e129c196832905a61a8c44a88b5117619dc5c08b5305562c820e0cabb17320f345c441598d4a1a8c81440498d4a0ca4351832d03b2078c024815903820b4c1fa9045094112965c483d5174d1286250832d06520b4c26b86a309b6129434344a1878e047c29384a08ea31d445b944a1865a0ca416984a107962dc435286a30d2a1a147af8b9089430cb419482d30d4a1a8c5b986950d0a3d7c5d043f582b201240f184a104be1eec4cd83f50d262dca1fac3cb07e9266e5d183cb17251eee7d087bb17021a545ed47bb8d2643623a8c69517411afe1168a488943056402481e309420f541fa85771e1112865d8869316e90fd65c9869316e10afe5c1869317c1070602483c703c60764194832d03820e6c16a90e903c601241e381c10736097c0ac41c183b2078c0248159078e0704293807106460ca419682bf02c2126c16a83791d6212841e58b7316b62d145d183f515f91286191832906f20cb416a8b9316862dc45ac8afb07eb0ab487542f585ea0f3c1ea8b8485eb2e5c1e58b8684bf435c5bb41c18382097a15fcb9907962e2212fcb99079e2e9a0e0c3c71a8905660f181d903ce1a8c5bc8b4b16c205645cd806d0b1e070412f82a9055a2f1c15f8599178609f43958777194e1a1a15fc6a50d460bd4346425f96f21a9435182bf04be1f545e3869103e22f1212fcb6116960cbc1948249178608b412f42bf96962e6c2c7806d06520cb416a83f50b322f0c5b08b7906460ca41bc8373057d0fd635286a30d060bd624d8bb4857f1a8c11687530c3a1b345e441c183ce07645a581591736078c5bc8b190f4a0aac394875116c22de435282f504ea195c8538bc482b3079c5b081d91696078c0e0815916962de458c82ab065a0ca4169832f057e1104124825e857f2d2c5bc8b1905560cb419482d3065e0fd20e0c1e703b22d2c0f18b7900920f1c1978329065a0e6c5e382d5055a070415f83f5848e097e5b08b7906460ca412f42bf8382079c0ec8b4b03c62de402483c707362f1c156832d06520b545b0832f06461104124825f86f20dcc52241c183ce2d840ec8b4b02b308b40ac404983c607640f38329065a438c72b804916f22d2c5b081c116320afc5cd825f023e0fa45e382d5148e2f4215fc04903ce438c0ec86f91695097e0f380491769070603487a5055609f45cd81bf02b343545e14049a1c63bd472b81e303b230cc02481590b06070458b8ca516ed0706213858304be2c3c56e82bf16420ab437b81c1162608b42208b1c857f047c35f8b1284bf160c6528f9b1702047c35f8b7282b3076402490e31dea2c2c0ac90e1168a01ac718404983b2078c8718c33057e1f04752825f0af6160c02490e084bf07640f190e31866395c35286a304be0fd42138fc905521eec4cd859f09421a324cdcef51cae09f47e482a90d4a1a8c4cd868d0b321afc5cf499b8902126c1db8b988f77438c72b827d03c61eec5708b7d08821be45b947bba1c6395c13e8ef501262bbc5eb84410d7e2e8a1fac25f03b2438c77a81591c622d120acc1d903c62d041fa90da809307641c780490d4e1a940cd90e70a9a2d0c2ba81b316a202a457b81591ed10fd608f8b4884bf079c0ec81e321c630cc72b86a709ba1a9426b84d30d46066c3dd825f071e167c08f84a107363c1c873868d0ae206bc1548b49084e07041138ae906460ca41fa863f06f2378a12fc7bb000207640f190e318660afc3e08ea51cae097c0368ae5149e266c1168b9f0b32439c5c28f1d21ba102c61f803d173a2b3c10d8f90933701b4876832306520704154837906e6266c0a88b9915fa126c79f4a4f865e1a9419486a3044e09240e0859905521a341d8c49b1731097e0ec81e321da438c61982bf0f861cec77a83b1044e0dcc12f8631168d0ec65a28a4f00ce2b7c03890a5076204da527c0a1050d266e52780a113351eee0ec81e30f7643ca572c42700da2b92879d0ed21e6436a1d8c481076143ce03690f18d262e8a876cb7300da2d0286ecb4700da2e5a3ddc1d903c64374194832d05aa43a487687baa1df146434550eda1d243bc8768b80a1df43a41568bbca1bb07640f190e31866395c87790dd084e2bbc3498ae0a1df0cb419481d903c60b548718e5721e2070487750f183b2078c8718c3321e22d4c116844117ad43c6196832903b2078c16a90e921d943be8748b48a1db) (ReplayFast.packedGroup 6 0xf4c2c080611ed605ca06fc6a50d46037a0b9c5811dbe1a54071c61d149d037e2d0868280a7037c0b981e5167e0b145a1852b168a43943e08ea503ca05cc0248aaf058a2d0c1ec80df0a562d145a4837b16a202a457b805302d20a5408680e3161601843e28f930292143a295cb4906f62d44251868f16a5128e35286a30a550b160f280df02e60b145a284d7071a066c2bb84d30d4e13747838b5306f61a3c5a842c58092079455780df167e05cc5a3837b16a2154c1e9806121ce015c1d48985169e1efc3e285991dea3e4c5a987a7011a02445858033028217fc57b42b98d4a1a8c82241e585721efc72b804901be0794558817306f62b0c3478ac51576128c15482c51f0a2aaa251c6a50d463cf43ea8ab718ba2b0215cc04901be079455881730b061a9c26e84d709a6066c15c8ab5071a15dc251837b1586154c34785ab158a3c1c78a8ab8894718c455c42b98092037c0f28ab102e6160c15c8ac315761a94351868f158a2b1c25183cb156e14ae2cf84970d05128e35286a31dbe03e430e8ac10d9a0bf43ea42b986f6037a0f2c173057207941e9805f1ee9079615c8e570f7e1cac7c981730b06037c35284a30a5607948738577071a066c3128553177514ae1bd85ae89470ae472b87bf0e563e4c0b9858301be066c1bd8667071a15dc873862500be15442a984a317422f341ed852b07c21dd456c46258e0a0f6c2d586310c491c1635384dd09ae134c5cb8baf1e0e3c5a333c0df06f60ae472b87bf0e563e4c0b985afa19e16bc1ed83d9170d16be2c185ab0b5e2d643188b868573017c0b982b907b60f4c213cb5d084e09f42c4cbad172e110457344a38aa62eba15cc0df0d4a079406f81730572128c2c487c51f2616bc02f80df02e60ae425187bf04fa109c5c78ae308821be45c245af806e3aba2c4d0cf00be09f42c18fc9055216ac3188baf0d1e162401b8eaf0dce3a9432a8fe68b131a943518b930faa2e3a251c58300be3f2415486a50d460dec5b5868f16da2d7c3428f3d09462d6a1bdc6a503c90ae60b980df0d4e137435284d709a6066c1c6857705720dec7838b6d0d1e07945b5437ba1ce017c5ad84a306f62daa251c5530d1e2db42cc8b6707522d721bdc5770d4a0a5c33342b980be05cc2c180df04fa0dec5d6863105720a5c14a8bd51606154c01983b18b561c1475742b980be09f42138aed0aee0e342c18fc905521a9c26e84d709a61a8c0cd83b117ae3c1c5cf85890a56024456b82b917963ab43df8ef51e6a045458e8077094516263728ef51fee3cd21d8c05f04fa1a9434783b08947017c15c80ad17963b1c75680e30f8a2c0c7c9803301190dee0b9842721ce160c02f8fc901be1a942cc84a31f5a14ac2c485af06f61a3c39387530572429c56c47538d4a429c5e647278aee1a9c14b81ab179a2b6421885ea8b5f05cc06f805f0f42128a2c4c05f0a560aa45778bb115b618c404680910066050458382950572000c75687bf1dea3cd42408115164201dc76444a3a1ce16642cd86a517461a3c0f28ba08763429c5ea437b8c5a3ab20f2c297214d06662cd8b9a82e70dec06f81e500922af45a5805f16c21a943518ba902e60ec45e1844117363efc7f182a9006e00c401987d517162b4c57f8bc7015a0ac40cc8b1887631a8c2c4822d04fa18a43a9872706de1cdc230850d0d9e2f220b9c0df03ca2d845a58ba90d4e0cbc26e86a509ae0ca4269819b048e2bac847844702e608ac2cd90e70a9a2e2c2b8857503662f0469c8bc50826195c521437b81be07940248abd112e266c5c541f382823da206fc0df009207ca0f1c049011a07061e381e281bf291c06f80490646135c194832d09b6066c2b58ae1038216b42c985af05aa0ec444a84a309420dec3d487d10d4a0c8c196815d0539225619183290d4612841bd8895150629f444dc67117c1225635182e9151219cc5f047d19dfe26a417489ac8f53287c53a82e514b90ec60cd856b15c2149c25082ab174907060cd856b15c21ea452380df00921a9c35290e70a9a07045c2803707620f5c5cb43b18d4a1a8c3e883b10d051f465a2805f17463d1439587779f2602320e0c329065a070401b83cd148a0b543e8832d06520b543518777113616d445d86731129226e2508b548eef0ab444d86710eed1f465b68b530b1e1f442da8a490f9a2f5a3e8c5b7112a0bac3e88be1045a18ec5eb4a4583820f3435286a30d061a14240849b05522d243bbce831e69070635286a31686163c3bb8b930d061a14240849b0552070437b8fb51a5d1dde5a1858f06520cb43358f45055a0b5439587770d46226c0308671076e0f445c347a9948a291c06f804903362af42b58ae1156e1ea48738ae515691ea6557858f00da2ac419783290d460cb42c9859105aa2b141248ac101260ab4116872b0f521ddc6534ae5872a2b8455b8aaf0d4a1a8c5728ac5014e0704574c49b0d05029e2c7806d0d4a1a8c34180a70d092b9655b8aaf055a3efc55b83c915712b8635386a5071e41ea56fc69517752b7634a8bae950f15dc352865e950b1a54561453d8d1e14f45bf4a47948e2dc48738a4516f216b4527c4a11705291e02481f300922acc5238b73079a2d045ab8a4f0b222a12527cb571682293c542c7cd16f9293e524863b1705292635386a30c36089c6954a478d4e1a940cd838f148a)) (q (ReplayFast.packedGroup 6 0x22de50f8cd7104722dc41141e783ce3d5c41e838f071a0fdc0508a1e94870ce46e84a1f902226b60c6880a9353142c1c780210722009c786844492b73f4422a895a93370f4c60348b7831e2042458c2a52025226e4c38e94912f0bdc1be4667871e0e442858666912b0d8c1a28d188f7719cc001438186060e023d4cdd10b961fcc3be841e8f4f19543bbc3391a291dce19e8e7b0f691d3e7c08a968e43099c17b836305a51c16341889a8cbf3b6428843cd89e2197a13ece891ef9079e14383cd071e0e343dd877703c21ea40f38d6b04fa41d430e87770c7618f43b9874f1bdd09f63dd838d0e421dda0f3c38d0f761ddc1e3853f0a6e16dc3dd83c903ce385c1c68777071e18f483a41e78f760f341c6877703c20f246b9806d03d222540f387a70f520f1c29f85490faa1c5c72b827d0dee024c70c82a91c361c143058684912b36a41e48db88fab082c79547d1841639623ddc3cd071e0e346ed87d11ade07843dd47d1871e0e346ed83cd0fa236cc0f487ba8fa31f541c787d11b1a0b7c1c78d2d037a07b41c7838d1bb6158c0218e0f0c3a18ec31e8e0d1c1608b41058e9721891f561c7838d1bb60f1c29f85371bf60f542db8e088fa30e3c1c68ddb079a079c3ddce0907aa37ea3d4cd8f079236223d3c38f071a33f400447a186863f623bbc7771bc20f2c70a4777879e0f246f647739c320f246f843cd871e0e341e68c0918260f2460c43cd871e0e341e683d107ae376a1e6c38f071a37841e68dfa8ed3419416646f589de1bd23a9c5031ce91d4633880028e4f140c26f4721878e1c1629f85370b6d1afe1ec90368d5f14542898e768ccf182c222465f8d46141473b462588e60e7a15ec3db0aaa00dc77b8f2501190aee15e82ba811b016c1ed808c811f017404745ff80c200d476145af8aae16aa047c035029a023a2cfc55d1d7e069413a86608ae30d141f54559867e173427386ae8a7b1574862452b8aae2612287c5bd210a178a24cc0431f99118e2cf87aa882b135c26990ee87fb0afc5e443b18b0618c41d843bd89ba135c78943b395861a3c56284a31575088e2e1832f0646088c5668417041a28d21bdc68f1762128c5d3406780ce34ea162c65f172107ce35286a30b420b0c34241f197921a3c5ef41c19dea3b6a0dac5cb105d06ce0d983d1079a2e1a0d9cab907922ad20b9cab7173e2d6c5ce815d80be3a42071c7bb156e0f2c55a40a9a16a238c4aa818b11f5014e78a8ab907a62e5a024c04900a6076c05480e30b46439c0ae817313362af20b9c3d907aa2ae20aecab517160f6c5c340e38152038c02981db00922adc35f8b9a815302a40718b970336014c0f285750152075c0ed8ba915ba2dd20a9cadf16ed02a6071805303ae076c0cd80a90aea07945b98b9b02a62e1487385a121e1054e0cd8053015215d40f280e302a62e740ed8b9b16b618c40b980490d4e0e541fc815d081610542f5821b159d05762aa80371dee1da43b687370dde118c048850d028212e45cc415380a6076c071819b015215d40f28b9b16b618c402486a709ba1a9426985c302a610cc1fc8b85082622c45498f310c7d054e0b9805301c6066c054857503ca2d6c0ed8b9b03ae2dcc873857b017a1f147c98ec101222c4c0a081530e422bf2054c17300a6075c0ed80490336070405481b30b460794873854f02ba07c431585ab0f821f147528f93036a2dc47608b1083e32e2c58c80370826017454f415d810205740f1c32309a606020aec15d07fa0a1a0aec49902ba3dba0d9c0a90b8607040b980e300a6075c0ed8b7317362d6c0d990de836b00dc61f40a981c6014c0eb819b03c602a42bb81f083671f147c98e128153078c0e0817300a6075c1628571036a06cc5bd8b8d16ca2f3486f87c10f8a3a947c980a91d82024458081f316350b160f180e300a6075c0cd81f18ea2079635386a5071e0ef20f1c0e300a6076c35386a503362e6c5e0838f0b4607920e0c17301c6014c0eb81db0d4e1a940cd857b21ce07040f18b9b17820e3c0f2c5710a99078e02981db03ae038c0b9857b21ce01240cd81c103c61a9c352857d03ca15c42a6838f07f22e7c45b8639174907968698b7a83c7038c35384dd09ae134c0cd81e30c6215fc5ad8b6d16ca0e3c2b88f0683c7038c02981db0d4a2d845cd8bc10c520e3c2b88d13178507060e0862f0c562d820e0c1c116e22e2c34a8b908383148c01b8413165d05ce071805303ae076c02486a70d4a066c55e8ab3156e0e3c2d181730a99038e071804900a6076c55e81d715661a940e086950cbe2b0a0e0c05303b601240718abd03ae2acc0b9c5751509038e1d7805303b6012407181c100a6076c0718b610d4e1a940b9838d0aee3cc45e181e30ee61cdc5d486d7081638ba0f1c17321ce15ec2ac417380a6076c0718061075e2e2c01b817300a6076c0f1417380c21b9477a8173178e162c718417380c2037c24083b281c7014c07190e70b4205cc34a8693150e2f6a0b9c05301c6439c2d081d70a7a2e02071c3d30b02018402981d702e62dc40f280e31dbd079601b87770f8905ce0b9805303ae07940f88bbb058a053458f869317b6126c06f42c587a601847ca861d09422f7a0f8c6a503e107960b98b9103ca05040a9814d15f61c8458841e587a616040308f4682e7014c0eb81730d2a2dc20b9c05303ae) (ReplayFast.packedGroup 6 0x2060248b350ac6010c76f87c11d4a3afc24c865b035101560ef805480fb0834564405580721a9c19783290d4601f402a8595088218ec123861a80ab015426b84d30d4607a40408b5f177201245988b491576029c5db405580920cbc19484a30dda07a41248055167e2c9c5b68b0d02ba2ac202ac32d06521bb416e86a5017a05645a38b0b155e0a1c02e803502920f5c0448b430dce15a47f580551d7e18f457b8b4d01b2082c2cf8b5082b305cc0ac8bd7158a00d474d41738dda2c7458a8aab050e00d41eb81d51622053c2b4805515e505660cb81591582057601a87d882b3163403482b11f92314c351822d110221fc5268ae10cda153c2d8852f0be2292a05ec32d06520b740248b3700122c9459d8b09045a18a4158887f149616c457040a78416057203ec03903d201f426e84d7088a1bcc2b481b3050d020631e85190d9501f65a286a7172e07a455b8b5b00be01f42b2863d0de617945cf82031d0901f65cb8b5b00922cb41978323043e2e74317820b02e618ec489403980fa2e940538081179200e40f48ac707a22eca053c081179200e405e801900fa2e940408bc9014e1a9c35286a302b22f642c88b6f036a153445c84810d4a1a8c38241b580922cf42b48565172a06d45e9415980fa2e943e68b6e817b077c5aa40a781022f2403e8ba50072012459e81df03d22d545638f35006a1de43778eae81032efc03e8ba501020f3c5d94081807202040f98b5500922cf42ab807d174a029c2cc8bd90ece2dba040c07d174a0204563808f87a60a1a040cbe1050e01f45d285a50796023c5ca407d80321a9c352808100fa2f242ca85690a9a005c801407d81022efc03e8be10b4a0a1c5d983db158e023e7d081f081030a1c5ca808117920f545d94081972a020456383d7176502060f4803880fb128c5df403980722e0c03e815917c21a4441e8bde80fb2e0c3518bc90d2a0afc82b8bde807300e40408ba50ff201f45e482bf092e2efa03ec03901022e942d1807d06520cb45df8ed317a20b5a040c0190072067405e8b8300922cf4353832f0d4a0c8c19680811792165c2a685670ad2159485e8bdf05562f4c5b7821f0502082c50b40819706012459e80bd158e00d41e9855701022c8c04786e71d7e0ff40d4408180720b4415f403985522e0c0248b3d017a2b1c01a83290d460cb45aa82d505a60e6c5d286f70e4a3afc0698bdf177e0ff424d81a90072155c5e4407d9706012459e80bd158e00d419486a3065a0204154807d039e2d54169813300fe2e9437b87251d7e034c5ef803907fa418c5e441cf839a020203ec329065a0b5403e82d681032e0c05e8ac70d4e1a9426b84db0572020403e8ba51646164c5f084a7055e120c53e81cf05560f4c79385691791164e35286a320850ae62c98be10d1a0ae45d2468d96aa163c2c98be11706012459e80bd158e00d435286a3177e210c5ef80d30e2e395c0918ca5164601dc24d8af10d1a08dc2cc8bd890871a8c82b459396aa01645c18049167a02f45638035055a024c3928ebf01a62f7c421807f174a164c7df48439706012459e80bd158e00d45aa805901261cac7c98b231073053404445939cb60aaa05ecbbf017a20e40f086a506521a8c19682d505a6164c574483d8d4a3f2a41cc0bd0d4a3f2c0ac8be117061a445ef40bd970602f41fec049167a09d4140866317bd02f65e48bbf07fa047c5d2858100922cf42ab8b6f10723e845ca8043079606a438f8ebf0ed61f0477b85ab017a102c30e8f3b17a520e65e48b830d2a2f7a41ac31d0301208e20085030c323b5c24e8fa7088a19fc34080db0789206e20084371eee3ada40bc1f906d20cc2227c3c1089d200635186cc804f041c4004019804e0062408c6710925006641e80191045202e32a84eb19451f1e3668f7a8ea7195465146ff8d96096a1c7c363071d197e27b879a8a93319c6b18da08a8b0d94747453f9c7e36041168da28a6f197c389438f85ee3132015c7131db23b7200cc02b0032151429f8537071e15241a28df70dfd00ae013802a8dff428c22446f5a0f21f1a357ced518390f36024800904162d721c6c32f149103761e783db1809009e00c875280430f5c14340198032008441e84f10dfe008441e83cd01ba22b4278838d1cee01241978323003217bc0138639043e1bd442d886d114238d4333ce891a79037606e818b1021037606e880a871b0084281883c81c713ac23380f31a4d037606e8021107a24747ab84af09560f3444e88bb1166223445a867109f6124a06ec027004220f42788f5700320e3c1c6863b0d5e0c8c07181670301009e0108d531079008633384f7003217bc1c78021004e183c40b835f0d6e1ff43f6881101ba39ac4d68e631035199e00c8667109120be26684a69037206c3da8834872315540218c80847f42b471a41e7861240320dac6f90e2e1f5200cc9a9036a00642a2853707220e342f290b6836b291400c402b943e20f200cc53f0a8a186c0f38537071e0e442a485e3116e140c223823f003200ac2548683108621240da8751107100ae14388430a8a14dc2f1882f036a114c2d48e1e803314dc29f802b0032009c2db84af149e032c61a4a4f8a8a14dc2f184f1069639dc524c049043d22de29f85450c3622dc41e40e381c64342523c049065e0c8c10f4a4587220e3427980c90869))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c269830921dd00be04080a700aa00e402480d901f205640ae80091a922ccc59a8aad165a01841d5802f0f79057602486a302ba014c51781ef02be1f043df8ebf1dea1e6400080351a762ada0afc15f17562e5c31681738b0216ba0afc6310a5616bc33781f3174505765d48bc1157a2e6c2ae83d10bfd056605386a70ade179431c90c881f3029c02486a701f215bc3ba85e50c3a18e40ac8009155a2cb45648cf3166d05661048ad3155214a456740f9809205640af80f9166a2f0478f8b9c81f3057c03e80510092082c3178b33165a01843de40d98102015401c804901b203e40af815d1666082c5e0415f80922ab41058abe82bb00e402a808101b203e405e8159879a2eaa07cc3af009205640ae8009157200d407c879882bb056405380d90c620574220863f122505760ac80a702be05cc00c908f0d4e1a947988573076505660ac80d900922ccc5d48bc1157a18bc2ae8035034e1c6c39d873704c20dbc2fd840b08be1434345415981b2029c26e84d3086e01f40ac8ba917822b4c20b890a82b3036403e84d309ba10dc053804902b2057c55f8aa9082e0574439857303ca07ba0afc3db1211057603e890907b60eca03ec04902ba01f459a415d8416082456a4159875e01240048ab915a21f5c07cc7171cae03e45a3819d03ca15cc0cc40f980be109a06cc0a700921a9c352856f0bca17ac36a81ee814f01241978323043a1dd41c640818032015402486a50102029c5998ba91716158c06c820301f22af41eb8ed10bfe016c02f8b9b15d62d2c220819d0b462f0c2eb862912c503e61978323009208741018b330ac6010c0ee8b4b034e1c5c0ac8b9b01f205ac5da415987921be207cc04500ea028a06cc055014e2e2c5d4808100721a8c14383c907ae2e6c55e8bb502d6036407c9049211d03e631c8a3c81b30cbc19480d9049a29ac31c815902bd0366197832908823d6a053c0810072012435380a700122e1c021856301b22eb42be862702ba06cc07c83910f82102c75f85eb035215b432b8bae83670bd4352837b1dca2eba0aec627009200245c3804304061e6438d8ebf0e761f0407c83d9157207745a3822d04b903665c3804900121a9c351863901b22ae41ec81b3040617a451e87e50816089c5d78d0f0eca395c778815c83670f6431c80490012010c35386a31e461e6420587170a1e178c72b82270ada3bc40cccbaf02bb1a3c0ae40d982be1a9c19480d902b214e45358e930bc61104101840b05ea3c8a0afc049065e137419184d3086a37f20acc199065e0ca406c81590032011419684db015a057c051419980ea0ef2053c03900aa020479b80a682e701240f740a78c6201245958557014e082456681731686066455a83db006a0ec20cccb4300922cac2ab832309a601140cc90c315c601bc051816503010666022804905ea129403a8f2e82e702f40ee8ab4817b0f6c14340a780922cac31880a7156a0f6c01a87990e361c7c39d87371f260984048819108c1029e19783230092029c10e8b2b0aae18c402280bd171e07745a18641170a01d479784a5050d02f619783230092087431c80d903ba02f206cc6a709ae1a8c30d850f0b3619a40378f66817b2d0c0248b2b0aae0cbc1948227048e11045c282f50385029e31886a7065e0ca435180a7156a02f417a80d90b3618e4220861b02b3077412340d983ba2e3c1978329168609241168900817b0cbc1948a2d0c7207745c78b43049208b450940a780922cac1ed8035145a1e6431c8ebf171e1f042be85ae81030154024832f09ba0c8c26986a3043e10cc0408b8716562e2c5c68631032e157410580a7145e28a443885c9082e2b3405e81ef156a07cc01a8b930f3215fc33686da817b077405e40a7814e14c45c58049171a2e1c31884d309ba10cc1978323043e0f6c17a84a5156a128c5e88b93162215fc06c8ae308823e4431f822281b3061c75381dd1685029e5c586a501b2029c16240d980322e2c0248b2b171a082c2ae8b870c62134c26e8433065e0c8c10f86a70d4a28a4516886f082e18fc2a6859d159a3cc405ecf911686430c57140a785ea1294251868f1725020626984dd086601540248081017a15e406c815902e600245d780a706f60bd20b9c01902b218b402486a70d4a104c1ea8a93014e22bc31f8b390a9a16643478b3a82b30064024832f0646087c35386a516662ea410584130c5e28a451a8873079218fc0cc854c81b3006426984dd086601241978323043e1a9c352857b0a9a03645998ba90416104c43940d9833a15fc2c18159168e104c45740bd80aa020426984dd086601241978323043e036405e857f0b0605640ae84131452082c59d81f3164905765d881f3168d05661ea82f5094a128c5d840d98ca601241978323043e015416f86a316662ea410584130c5e28d451b863f0d4217bc3ed8e4f1c6a274205ec55b09a613742198049065e0c8c10f862d017a0f2c1ea83d900120f3455c80430f321c5c38d8e570f92036420c8ad11f222b9c7d481dd168d03661e685d303ba16247d48b46817b18b42ad8049014e002420980491902010414c8af4814f18b42ad804304162a62040c04917562cd45e086310086158c1ea8081014e3b7c3e08ebf0b4d029e2bf8583000607cc5a6408180322f0402486a70d4a15e45e680810af6160c2a6819d1699) (ReplayFast.packedGroup 6 0xcb407882d106d22154429885706e21aac3f8874305110b4600b80291d020b445ef4237846e0ff419184f1123a0da40c0832d01e20ecc1b886ab103a1fac7278d1110890ece44f888b112613b4686420986ca0b441d941658746204a012c813004a05940cfcd53082905961d18025082a06740cd834b09e23c040c0863d103e20340c5908703de0594404402586863c041d185df0b86067c113819d1a362114415881d09da118c012880d08be082431b8e350ffa1fb41fa832d0d51118e364883b0fd220c222fc20918ea08ac6bf419f833e06843518367066111761b68330886f0c1c734443386ce3d2a218c4af1dc5109e1328f52884b12bc28f42e188aa3b72144c2e104ca0a2211bc19d033e08da1d9c365076510662548ee2855b196c156435791260d5c4414415901a0ff641d818f103d08de1b68236879b0bbc17488888763114c14342dd85f20b721c8c50510b90e3627586551dc10dfe1e6886a8243099409042378c1a0922118c2370462357a194c4f70d6d0c8e0ce819f18b504d640f881304b220fa053c1350606066c053831d1a6204d60538363103a0cb4053836506c60d9c2a085390a961a143308323026a21f417286731baa0ddc7204135864614e42a581350cc20cb4053854b06ce0d8c2a08685033a19cc720853f06ee18ec8434323814e0d9c4224135826a0cb4053836506c60d9c2a385410a72152c30d86850cc20c8c43d888704aa2332191c5470a7217941918867110a17343dd4323833a0ab6339853e826b0cb4053836306ce150429c854b0d0a19846d1819d1ac2007c01482b1055a32d46c28309026908262f78549046208b463140a78a72152c19486a306463934330838d07620dfc365861d065a00bc1e38547033a066c59c8b5116d608241058ad9179a3fd4053840b08622f145c8858307210ec6194832306fe0e3472685390652151c36485e5076214e42a58661065a2f321d8c5390a9619840cd85cd07622ce41058b6a871b393429c854b065219842a3838d16d62f7c1fe86c90bca21e45e6862f175d0ff672685390a960ca4330838d0d4621ec5ef802f10d221d436584e709ee16d474a90870fd60bf472782cd10d50fd6181908687b30f6443c85cb10e50f662e885cd117d0f362e68898877b0f5464043b3833e06841a183308763195c44843ab87562ffc0a88be6875705540a78c88862b05540a48cba84271fcc3fb87330ec2084c18a83748747151c29c8e470696178c780439b869e0d4443f432d8cae0cb21c6c65710d10dee41184af1eb90cb632a888e86530d1474042f58c1a1b0216ec1c71d990b5e6e186911c590936860890b0b96244a0d9c24d0366091a168c049065e0e3410e863903690b1628383bb0cd10afe08d82e50cea0d6472e42a184ce0bec15042b989d61b62157c2531df90aae274839708450a7e3da8ea31db90a66206870685071864212413b86ca393200ac13b002a33aa12fc3bb08dd097628286c706ce1712112c65705de3b82111c4f10a35083630a861101f1027601a805f1de63f2202dc05b02aa022204bc09d012e00b2002c0ad009a001200cc3a3018a10d2002c019000907ee00c909083e700640fd41f1803240120f2c019091d078e00c8fe883ab006430941cf80323f5a0e1c0191f6d070600c8bf281ab006406a41b5803227a20d9c0191a2506a600c8cda834f00642eb4199803218120aec0191501054e00c8f3081f300642a6402d803200b203ec05d1071019e1e78ebd00cd00e60e086e4805f00bc03e803900920572029c06b075100e614380f9007201cc80f81e2807300e4017807d01f2054c0294185a0de3df20afc46702b313ac693415382b21fe424b85a5033a07940af856f02a60a1a0afc63f0941056619687f9092e0ca42d18bd105ae089430784a082a7054c3498b7107aa2dd20a9cb9307aa2ec207cc07d005e1a9c0af819d01f2097c0a98463033103e60c2815f033a01f40178b890332079407c878b16be2e9c318845d02a6104c2b68bb681f3012459880430aae3a9475f81a901f215b40ac41998d4a135c35184db0fc2097a0c2c02f00fa057c0c2865302a506165dd84a50032067435386a50ae615342d0825e82bf00bc024807d02bb16940f64159976e30fc5d340f996ee0a045dd4081810228642e58a1c810317442e68a7080fb020403e8039005e0c8c19486a301f216c41fa40f98032012435386a50b7215342cb81ea80fb0204017804906460cb403e883d053d01f60408039005e0ca4191837900fa105206cc6a70aca178a03ecf6d007200bc06c832906460de4400863d09a61374219863b09ae1114024832f064600e4400863d043e18ec35186cf09ba165403a80cf095619447c8807d131e28540c589ca81b30ca419183790d4a09d483580f91002006413a80d902ce011c35386a50b5a16c42a68029021903e6194832306f2105206cc04901b22ca459c828315e903665828281050a2be2053c565014d01f6024807d164e2b2c1078b64814f18f42f24081805e078c040804903da029c02380730145029e0b38bb4810301240fa40558146011c0c2402f850e01540178b61005e01545af8b5d01020f542518b5916da029c3528f2c814f1a3c5b5408196c22d741e78b5a805f00bc26e84d71dde00e402a8081005e0774053804b00923cba053c04b0146)) (q (ReplayFast.packedGroup 6 0x17bc00544a39c8e0d2c4b4818112e213b4839448788ee254c470818b11f111f62e6872e88ef10dc6b3843707c603c423b891d1c7a25c449a89450cba13ac686447792fa23e427f88e108ee24d432b8895128a11ee16683718ce60dc223bc97d11f213fc67489450f9e25c221bc97908ee10dc1b3900d061211ec4bc423982ba08e223dc8e1031a23e221bc979086e11de4a9818f11f110de4be8979086e243c23b8e4712d20d1427b8ce9128a25c418cc7130caa1fa4401876906320b7c0788fff06f110de21b8477926a073c44a8944886f0cfc674894512e210562df84059d121c4a1ecc7ed065d0f363648570858b0b1401743a186d61a041ab438b8ad207021c3c3bb080240b21abc50b06ad026e04d8127012a00b2062c0c1018a00b21bfc65d08f90b46078866b213a1fea12ec6b50d6e19ac2f7837e841b0e1c168820d04b9044633981110e960e2a12ec86302ea13fc106825d11850b461688387901e13e40ba825d10650e161788d1c86af1714360860b0da10b4610688cb05a208341ab903f11910d5e106835709d6230a1abc20d118608341ab86550f2a1fc42ea86a910ee172c72388bc864734f4129875c85a30b4446143178ce20f32168c20d05a222a2111c0f30809083610684eb082a354c3638847070a0f64111832310c1088e1c38317074108361ec88a5086e0e1410688c50d8e39b425a8222886f0e14460885f06c20e821e6c2f10d350e2e3ff8f98871316a434b438787160e1c1c484fb0ce21c021c2c385082a20b441984ef1ab6203c4238175086d0e161c284150a0208341e684f108ed10de27f825c870b10dc3cb877b082a13c4280820d070a0e1c41383dd0b5211de7c18840886f20cc20a84f10ff603c41c2838b09d611da1abc38507160d5a20ac3d91041101632d82ac87e3197478843d985a220ca1e6c453104d0e8e33a8dc0862312a4366851e841b0c4410682d110bd0e861c583870ce2348c27d901886230c441068d6710b10c46106886507420c5c18883a30fd6393c1e643a1841a13c420c88610742217a1e6c20d09e210646918860874708342df885e874313ec12e439b89e214721bfc3bb202a40ba196d02f0d723dfa106c20d1ead0c8e0ba88a711821b1c12e84ff118d0b461c2838b057319542758f111ef9083625484af041a0b4212ec4eb06590836254825d0f260dfc27e832303163a7c3ff820d09c20ae44528d5b1cfa2312106c4fd02ea08321bfc385071623041abc65509d611d212ec4a90f3e097425d8323106d09763ee84a9070a0e2c1ab84ff09fa231c460865508ea1e543f88f7d114e097436383670cd634a416f8d4a86af1e7c0ba832311820cb61c2838b0712195420284ca86470e2c1c38113090d0b460ba838b070e0e24427884d09fa0ae43cf84850cd619c4428825d10963df4275869c857305d41c5838905710ab623d84bd08fd0276158809c84a3142c810423983f20c7c136821f1cfe013c016420d87120e2c36c420186d2002a0fdc2e905d60b944d141f380f61fba0f1c04b07e23d320eac3370fc5073e27386470e25070e2789006837f0c9412840658a063f8200bc22b00ca06fa002c0170009025e00b80968383005c10641a9802e07ea0d3c01703e5068600b83a0833f005c0f1419d802e07520cdc017039d066600b81c282d7005c0e0415d802e069a09ac017033103ee00b815c81f3005c0d440d1802e1eaa034c01701f100b600b802c801b01a400640a7802e16f42cc8443040100fe1f48e6a805300fc07d401f86be08e200bc39b014e034400f86c3002e105200fc0170a8214e40ce854b03360e8c85086d1086e0c042788661065a04d429c85470bca36641bf8a51033a35842a0801f0052152c09f8689196a0ac46d140d1802e067a053c017033e029c00b816b05a206740cd81ed0c7607ac00b85410a96068425186cf09e2294434182ad05b20b540688834855b005c191831d0696417415683cd10320b94449432389e206040b38ee282d7005c053839b0d9e13c463e834b063a005c1cd86cf09e20c0418382df033a066c19182ad0c7607bc0b58ee2855b0d5c2a0854b0d0a14e4330819d10320f6445588a311060ab444943d9a0a6135a1cdc01705a1029e00b86cd0a72151c1d185e5002e029c6ce83d91aaa1052053c3a3026a005e29c80a70a960e8c1cd83030cc2080c00b852d065a3692296c5390a96198405383770a5a0cb45b5439b814e0d0c780819d033640e21abc39b06ad14b61a58e808a570d1c61e45298a5a39f228dcdad1b960f546df44db8fe21fdc3a187611a65135e3b98830886f0d2421b44a585de1dda251c3491cd112860d786088933072484f401582c200521e9c481153505ce1e9817281f7038407d448f89ce195c3ef8e9488c713ec6cd401989e6006222fc4f71a410106020862488070f5435f432785c63d52104c25504110bd61b682f4831313fc0c440d5864e03521fec5d908050fd60248b3a87670124593420f841e41c21b8c2e50a4907ee1a481fa83e7070c0f9432f8676412a167c25921350a362b28aa4846f0bac1674209867e3fe20b2c049051904461ac811081ab0cbc06a402583f23eea00bc025102605941a58017005208dc40a8209137108de40a823705a3207c404818b101908de20a8f010b86177c11b85390a9613c448e81810cc2) (ReplayFast.packedGroup 6 0x16e60fd89a705e2295a2d3c6570caa29822cbc4e11c8915ee47b8f7d11e110fe2fb8403133637620d6c1f903590b4621f84a6835b0d2c0d641b783f239e42bd81b705a115ee18381ab012a29a2094c12d0251138605f857a8633183c84642d1817e00b2061c34b099e11ac72281810186043215dc65d140100ae1a58e4709c20b842cb818d0b5a165c0c684e11c8e0b84272802b216a1af41b281f906960b4418c90b902de073c74a88d70fd614b47278e350bde151415d81d302ba291a2cbc5a709c2391c17084e5005642d435e81f906960b4418c83a5217205bc44d859708a20a1c1dd860f21920aec2a244e1869600ac6fb84e10696391c2dc818f0b8b255c4a882b3129d16e627085a78696391c210c42111e913861a5802b1bee13822cbc8ed039e23ba270c34b0b2e063c4a88e47129e00ac1688959074a07e428686cf0b4e398c2698723127a1fa42e184e08b4f254432a892d0cc60a7c7198451095a25322cbc34b00560b441d28e4711e223d447b88ff06aa3df43f587f51c9e1e142378597050d11be2288edc85a3142417a86790cfa057425081a6825304a4016402b88de391c1a5802b05c20b4418c85a7031a16b647282b311bd169e72382e10696108647e88f70567115427286550b963be43f887f30fea1e543be87850a22130c260842105663eaa18cce4705c20d2c3d08ce9074a42e42ce818d11be0c6446b459d919e23dc3e788ee85a300ac2a58e4705c205bc168859d08aa167e47e818d11c9167672382e109ca167427c818d1d2a1fd43c28edd11bd167627288cf11363a5426087f10f2a15ce2b988f68a9723ac0c688d285a300ac23787a121720e9472382e10a960b44251c4a311ed0b461af82d08a9711bc3d083a5005605bc72382e109ca226a251c18d11bd0b8646e818d11e90b46271816f08a20a1c74a850707761fac72786b70bde3d6405a85890ff505be46a8073831a23b2015c46f069604140158e63020e0c140808a55099e133405f802d025a05b403980750e42129c859832504d6394c7a78f58805711bc25184f91c8e00ac0b78921123e245c4938455053d05be015846f0946139c0b7893312ea3a543f58e4f1c7215344bb416f805611bc25184f91c8e05bc498893908aa172c7948bf51db905be23784a309f200ac0b78e470f6a1fd43c2854d12de0b844c1416f8a1a2092015c46f0f4238f40b7802b122e24a40e7891882df25dc49981cf128500ae23784a31c7a1e8427c8e4709ce00ac0b7896f1276252c228865d04ca0b94143848f189212b4168437186e21c4a0b7c46f09460d7471e84f9020a391c2ce89311256114479487e90ed20a1c2e182df095a31440b7854a8b3b1ed43f58e4f0b2e0a1c22881cf1281165e256825c805700ac14f893a8057165c015892a894723b42738e950fd6393c2ce854d094516763d08e3d074a23fc16688ee8a9702fc249416f825203fc0b744a391ee23ac47688ff0a9623f2249c4ad005a025c4dd446fa16a391c27382cb0926398c0808a55099e133426880b9017e00b4096846f031e23dc47583510caa40943f58e4f09460f0c253866b0d023b8417488ee89470e9447f84a30d6d11be85a812d09ce253c4a888f109f219541e1846f095a0a1c22883971dba10743d8449389260d2c2cf818f11ee23b432d88eb06a2139c3da828b0fe2095c3a188fd204e23bc2ce8288892742d42cf818f11ee23b428683a511fe124c33988ef11ee23b432d82ef0cc61b3c2d1c3011bad167e72388f109f224b44a8894f216a0a7c22a845112ae253425685070776167c30585a1816a04b47e9459f874a167c4ac818f11fd167e2cf818f06aa23dc47a88ed0f6a1fac727859708a20974479459f9236253c4a8892d11e20d743da87eb1c9e165c228825d12991676078818114de05f22cbc4f7053d164e12e828682430b8c09040278696009a2c4c01d002204322bfc65b0d4115ee061802c8ae7196c0798faa8727192c075839284a318341988e8f04a20b26164864d20bd0ade15b87fe8ae314d437d456d895e30da04dc5b101362a52165c34b059515767bc87b68ab7031474e454d86ce3aaa2a5c65f0a933a243da45478d8a1c2a2a0c6a308020ed42858d7b09bd14fe1b688b0886f10dc5074539820e05ba082c1050186403a297c4eb0d6114b63528ece89c306ac724420d841a1cb226bc20d0a5d132e78d86e11d7112f63638d54894b1004251c5ef1ee5121e178848e88ef42cc1c744378ce627ba1bac4eb0f4d0a2e32b84a4801711dc4a98437090e247449a82ef090e10dc48e893509e20a2c4a28265094610dc243800b12fa11dc4a981c312f623e41a9891d126a0b3c487428b88ee254c2438437001625f447c83530d46247449a84f10cae0a2c4bd82cf121e391c1a58969030225c427680f10ee6312412b8263102e248a145c487086e247449a800b12fa195c23b89530d8635447c789690cd6068e2768ee0801723e40058487086e247449a865708ee254c17784f10672391c1a580f912d206044b884ed01e21ed462487f104ca1d0c4a2828b0346299a005c4ff02ea121c21b891d126a195c23b895305de0d5419c890f001625146888c9d0ffa20143a08761040a0dd2005c90f09fe11dc4a98487086e247449a82ef06aa25c43b987b50926094c3f5866b1246393c18083691c6a))) (q (q (ReplayFast.packedGroup 6 0x16452380d906ca1af40fc862d0cf103660058d6707c603c428f869d119d01660e283e31ace107c10c8f210406002c078851f009a0d14338828d06ca1af406c810d09c206d4328828f00b2349430f802f158a2e4c1fa83c71da1036607281251d763f7c06c85e30a621a0c5b68bc70c622ec2146cd6707c613c40e2841f043202fc287828d03523c8428184f10a323dcc25a840708120efc2f1806f0aca0fe2146cd670a1e140c0e283e3009a0d14278810d0bee039c072908f09be0cc4203836306ee0a342f1441f801603c428f804d0bd2432c08685f10b96107c4c645f199d21a1c3a8451f9392271427685cb0caa40c4738441f89da0d8473e83df0ffa264c3c986ba83ab075446c42ab872e415415543df8cce348a0eac1d511c62374278900711ce237c27684f10caa3df40c287f10fe6002c3ca877d08320a1c1cb8475055a13140788d3f030202e41a582ab0ba223420c2c35503090f762e88d3d1f721fca196c3510515075647181d511b20cb446e437f9a461e4483b432d89e21f1c47285cb09da0ce46e887f10f2a13c41a5818101e20cb4143845306fe237a196c32d00161aec46f43899cfa19c43ff86dd071108362d48397083e1dfc3c18e4f0ede1e547cc8e3507ba0f7c156866f0cda17c4030865918360832196c4190952133c268832d0a3d10360ba84fd08ce10320eac8e311ca23740ea88d886ff13b42ff87f30efa1fc43ca833909e20e5c20d87a9098a02e40c18d3f069203c41bf88d483ab233c27685ff0fee1d843f986df0fe21e543f58e4f0d4e172c278835311a20754732863505d2235414388d706923ecc0bd8fc701e2237c0578655187a39c4473800b09fe1aaa35fc5f5047d1aee32a8e708d6303c4274908b050d0816102875884fb09f468846ab89520972204c44b089210241df819e8d4f0964468445388a6236a1c7c133071d1a762e584ed11a638e43fe87ed0d52195446f46998696117229bc18d0a6e0a94170869909ea1a744f58a010cea0bac73787a31a51123e33a848e8d3b045408989ea819702bc0654537854a22540c885368d330634501468d8682225a342c343208119863f5873f0fe1121e1d78e6a864f0be481a42a583220b840c683270d0a27e427a89cf02de198469e84550fd627ec3ce8487054a22c44fb86bb06d6119c3358fcf13cd121e4fc89db0a1a121c335867506ae0dac4f3468582de3fb4342440d881a1bc2342c2e102de1a1427a818d207e1a3434c845513c6038c504469989ea12fa346c4e513961a344e94685831a40fc1a286848b3b045408988ee864f0634478816f05c20d9c44a8e4d0f42139400584f5064e14443d986dd0b3a3ca4312468d88aa261c8444685941a0acc503467d83fa19f20b7c19102de1a12345cf6921020432342c18d11e105be85c82e102de002a2cec92b01c6250a193c4551272038c4ba416f831a13dc193816f19d21672193c32711de0d8c80682df0ce2123a32fc671090d18162598cd28a8f0c6c66a89d485c302d41704421866e0cd448143a588aa261c2ff40b5816a0e9446740b5816a13e41d2802b11a2157c25f40b5874a02d401590b50cbe42e444a8604874b02d41d28509031a42d42a3834508410e96342859f031a00ac4748455074a12fa342c02b016a063485a83a511d20d1425f845111e6183c80583bb1eb23f1233ec3691e6519e675d810c83a301240e84661897e273a32fc5090a8d194617b90c6816b02d4170464b84663a52323c927056624822d6c2b3121902d685a80b5068a191c81f85ac8c8f06341a2903f084102d605a82e08b270cfc20a401f84aa007a202c4e50f0a1d6c34c40b58a96101401590b906be233c27b850d11a234f43f587f51c9e1e1471a8f990bde19ac46f80b508de164a202c647031a00ac85c88ef080a42fa323c8952169181646b860511a1190622a89268c7b1144484427f83ee09fa118cca1051d08b669e8914845708ac1188c65045a3182115cd931aee08ac637455f88aa239229cc3050a71009e1838026886313c4218422f83f208ba16ec36905b901062af804082cb1af40fc8365068605922f3c3cb0bcd084e19b8212877b15541de462d948e3ef2312c2eb14f118561e88d7c8c270d441aa835313b11846015890a8c0b101469e45ff8b961ac2157c337055d0c8e19c83228a6f06344fa44d989ee14da168c5cb147d07460fc81d0816b12e42838fa3016a1374817900b1eb201dc26c82d082f301740a28178816302c47cf821e813b163404e45e1930611544b7425f88ca056211cc12904bd031e2c783b880d307e42f080c7039601a40b541d183a20cc413781d30471087632a89de82cb059410e42218aca08821fdc50920450fde29a8e8a875b0eec735405187ee0fec02885b3075917ee64a8dc880d3049403445f7a14a004c08644dd89ba40bc017425f895a097a2f5c5891d611796391893c833306641e08fe08bbf24fc22889408bb31a0416c45a18a120bd20d3c60b0a0e0bd433c867d034e05742d8863e888b12b42d0443988720ffa0e0c401088a3e1c0e045d7860e3ec222ec6a303f211721c5c3bb205e406c1c583fa819303247ed45d39fde23622e4c2f3216116e61a58180819313cc064881a8ac716342b1809c83f707ec2dc45a1877616820fdc1fb0b9104c609981310059172617982ef1341) (ReplayFast.packedGroup 6 0x23bc0e788fe816f05fc08b80b701fe00b205dc4f3007e02ec144817512ae24b419d84e70ab21fac3f98733063a246c1ae81f70a9608243aa895904f602d4232815912a10c7605d828912ae1734273803f125a0cec194895112ae15643f8879509ce13e4279850d0cba103414383870016119c23c80f103020c7436885c101b22562194c5ef0c3208fc4ac428991e202ee01f818f066e23b447e8259051223ac1a881f709ce15642e687f319da1ccc05d906716c60a045368b688513063c47e88f70ab21fcc3998259007e063c47683370cba0a2405c8d3485131fc43a1817f09e6045c0c180b701e203fc18f84db051200b416f812b11dd0c4e32e87b51e1e11fa00fc9051292007c48c43079b7a082c6c140b38cb602ca146c301145508b617f86f481670b9453c405185ca123a01fc03f09c6128c7fd803f807e42d40288e6314aa1344059803f08ed02ce01f8e6309a213346218a5500a202cc47f84f7098e08b4143828d060e101c7b9835f0bde1adc20287fc860f310c52a801b2196041c1a48306851b09d41468312845b114447a4051807e1434292803f045a310c52a801b2196041c1a4803f016623fc27b84c712b60144183c3070652028483444c78a221ec4202c7ed0af50ade15b831a875b19cc34f403f807e09d41d640b384ea13e40c6818f0166101426380f713220db42f189af0b9e22c44da44c7831e10140598a551cc613442f1834912a2253c159895708ef08b4808444d8fbe1752202c275075a389c05942a592160acc48940b38166178c0c7818d080a26444d789b713620b8419f82a50caa14a2202c0b3020e063c13a8951120e256419f84150caa24f42948399080908c60be85108167063413a850d007e03dc05990b911a2237c2c988d681670d9417b82310d1900fe13a850d027602cc2408107201e310c73183051ec638f409f853902da00fc258441f8236107a1d6c13b01ed0e661a483070732012406b4399860e0d2413381270cfa04ac085802c80a3256c1dd84ad00a10e06050816c85a30b4451b432984ce42cc16e425d86c20972146c60f205d08c686386ce845b143429f8ea8827f295462190cb003604fa106c59d1dd9067e27985ed035105f62af88dc81ef02cc07b845682ef067c0be40f782ee03dc85a90b9041a0d8c14642158ffa147c401420d890204e42868eed11ae19d425988df19a619547e0874519a105de85a80f719d212043438139031a143447f88ef0ce2045430240f7a16a0d9c72690b4816b1a8c285844c8167002c2028457016608b407b802b081602d418283411cc6041c52a80b91ec608c41a0840b016a0c14823802b02ee0d740ba84e50702241426c802b075a18f20bbc35d02ea24540838a5503ee02e410a40f7805623a422b840b016a411c47f835f14aa02e40838305028213941a0836f03ee34f42e8820d0fe21fcc47b81930992131c0bb87950efa195438884231f563b141cc80f6845b08b420580b5060a00ac1ae81750682041c52a80b90652244c1c0c1f704190ca6015855d0b5908b6015840b016a17c452a420d841a34f210ac22d041b0cfc2e882148167101422b80b3041a310c82383050682041c4b3896f0c220cfc20a89410463099c0978476841b310c4b68611041a1572059c23105c2101422b83291d3a13cc06081a90a0e0f0c334806f01660e022fac4010a0e3f847b983c1070703ec3dc432980560b840c688e506522342118c231188623d2194ce9d01721572118c40508ae17d4170834108ae00ac74e84f3030208c447f835f0a0e10047b985ef06521ff43f688e9067e16fc47b423186821a8c1b386c50a120e0c118837c8beb00ac170834109e6060c2f8c0b911fa23a42aec1f704aa15742ac42158fd61fcc3aa873304c63fcc10a44058626002a152c2a513650c4e2f8818f0bc6253c015834905c2041c0be8e630172241c1898f630ba21fd4202845119ea39aa2f8c5e308ae139c17088f500560d24083817d01723fc447b875711d1178e62190b48a97173419f86be8a4b378c85a8c430bd21b441268d9c88af101c48b440f8c82247a203c54b080e1492206c4e70ab2115c4c34407860a0d042738e631886041c80788eb02ea13e448f89210c8e10340158e3d0d0a002c48c89291d6a101c20787e8881b195448f84f909ce24047b18d3d097e1fc43fa84510f2a0a1c20683ad0015149648d818f11d5147e3c9840c803f17d40fb801e8a1f16fc53042738c9e09ca26bcc5309ad122633a894a88a70bac81d428d91be195414682df201910b617486750719107e33b831b046a3ce2028c0a100a109e64bb831b128509de19d835d0175084632b869b0fb61f743ce87ed0911083e15f874d14f102ee0fb85cd042209dc10780ba8423355c13c905b042110265318dd6880f119c2168cac87eb141c09484a6843312b410c40bb84aa02ea187c30f0dc5022e1e3808a851b19c42928cd484330c1c721420d817229520eac2ef1f11016647181d5133a23740da84f100b2106414383e301e2071405c848111ca201c46788df08a6172c10641b59ace239a072c4fb0ce239bc75085be80b3267402c800b137a03941f180f1131204961b0880a81cb01646b389be81b3195c19e852880b313c47bd83e301e2359c005851f00b226344e1836109d21d4a02cc1c507c6359c20f804d068a)) (q (ReplayFast.packedGroup 6 0x5d44784073800e42d400fc01f046200ac1a183b50c32151404b845c803f007c0be803f00e505f6003803f11a9007e00f80698182063427983450302139c0788895070a23ba00fc231207e01a400f81199482001a00fc2e1023205f400f800a80d308c481f8069000e167c1a284f3030203c419e800711a2156432b87f1112a1d0c46b8e7305ca235a034c34306ce0a0c30c854507fa01a2118c2730462050407b807284e708c406084f3058e1fc43ca818d016a11942b94231846200ac005827301ee40fc723817d09ce13d444d88d484ef38f44a442738a9a08c6003903f11a6001c467800709ce13e4468859f0ab215743fa80b90f0a3a7411841bf812e06fa12fc6710cea29ea12ec397050d0956078815e845b0ce467841e789d60c4a0eac677056d070627683a481bf13ac35d409781be025a0c9c107073105f60be805882df13ec4d2415b866a075208cc4e700b103de13a80f681ff03b413940f5828205ba060c1410a6d02ee2838444816f142c0e0409786560b2201dc33509b5007e27a889a800f001c00f803f143602dc0f3903f1c7a28ec0e78a22803f001c01d801f0cb602dc04b903f1229025e00f80b706e238f4482403b816e0d14003850d0076025c19e86cb122a10540ad8904812f0a942798181016a03c412f403b800e007e01f8902800f02dc003803f126600ec00f81cf1c7a250a01dc00711ee05d401f8933016e0d144ba86631e5217341848df7124209542ae82770172373c74e85e8803f40fc4bb4007816e007c04b84ad007e198c01d80bb067619743da87eb1c9e001c27c8e330d8a097471e833b068a37dc13f400789020dbc0a08e330d8a064c47f870f082a40044778007025e334205dc6631e520cfc71986c51276105471e892a812f02dc1a2800b09ea00fc01d861d09c6025c0af829f01e21fec27980c102ea09ec05d820f12de2504362815a8183014407a4097867e23b479490510a521fac49d879d0d8a32b40ad892a807700fc11684f902ea02dc1a2801f0a1a0464256809700764304279817f1d3a0604060830901fe124a01dc65d0cc60d145dd8e331c5a1b2c2f4850909e63a740c0842b01e2097c01d4097803e00fc05b822d02ea13e408c84ad0cc60d1428689391e520acc2e68bbb1c6624c471686cb09e63a742b8842b0a1203047ee8097071504661a2800b051a04640af829f01e21fec80784f3017215746fb840e851b138c49c905105661fc4498879509e62f3c35d411989c6119c0af829f01e2046418e427f82ea24a413f894a845b02dc1a288fd056623d474e8df701721574475401f850e02dc01f801f051a08b481f833b09f20c8c14f8965082a38f42ef43298dba15fa191c345005e13cc0c080f106450aee33582ba864705640af840108ca3d9400542bb87860fd2116c4f909c63ca419f85d50fd61fd4727878508de24c481f817f1d3a030449d8323082a3e64005892b0cd604a41b1822c851b23b419d903f11fe105407ace3d11dd007e01f80b7057613e414680f5007e3ca427c8663016e14343658e330962007c4ad8e2a803f0d140ad84f302fe3a740608181025205a4670837d1bae061c1b282e5003e252a15dc34511da0aec47e84c10566056447a80f118a90c8e73e893a863b31544b642bb881a23f2146c40d127109fe1ac827e84f7119c08c41e7816e03d428686ff016d046669e87eb18b20c7207ac36703cd02ee23384f50cb60d8473e867119461ff43ff880301ea1e4c74f878508ea26942428edd02321e2205bc0bb016e241a103c65b09ca0b1c330829e816f02ec05b894f051a0a1c69e87f10f2a1fac272803f0a1a198c4a885a704f623c4256817509f238cc25f892d0d9e0a641d0820712790a3669e87f30efa1fd43c285d10576114425f84f913ed081e26281751a7a1fcc3be87f10e861fac2e8833f06b20b941328ce71a9a1d5423882070845083e32d82e5041d09ee13d800b1a7a1fc43ca87eb09ca119c25f88f1125a05d432e829884f713d427c89f882130e8436740bb8176063c13d8109007e23b417790bf06461fac4758e4f0e8e0ca419688ef051a19ac3408d1f11fd0cb6177832311d613941a781cf059e23fc47e850905ea19ac1124329821e04bc477834f039e1d8c16788ff0cd6168447e431d87e234f215dc45109ca0e5c23784c3083509ee05b818f11e904260c7803f016e042413d84e7057627841778225064619ac1da89d68577139c01f850d11da0144112823911dd0a2680b88ea84f7277450184e70a1a014411289eb047319ac0d0c36b06ad04260c78109016e00fc28684e70d9e198c11c851104f606843f587f11c9e1e541448a0b08be281a144c5d10caa2f7471d853b1a6e1a0c720829908ce278421b82ef0b4509ee50089dd1406204450242398f621fb40d0cd3d1cc20aec4ee40b7816e241c05dc18f11d102de01f80bb016e09ec4a884e7125a0cec27c840102fe13cc32e87b50fd61fc43fa87470f2a1e143318edd0512030418e8329014240bc2da81a104710ca6283840109e600bc1438fdd09be03142328095078611d41e483d7182d0c76200800b0a520afc4ac893d2022049c2a0428989e6045c21a80f1072a0c4a13dc0b711e106861dd84690c0e180c0d040b7817600fc0c788ed09ce02dc322832d11d502de0c7860f093202dc06281272012) (ReplayFast.packedGroup 6 0x25d20c8c03f032206c61808d4e832313c40c082551219063e01f836912ae23c4483832f09fa1fac3ce81c70602063c18f82d505a619ac0878e6f12a1063e278818104aa25420b5c09b007e032e240834b01f20b2c22e801d02d5026e0b2803f19ae03d432b80cb003e001c01f88fb05de13f41a9809b130205fe3388d5c8197007c06580d5800e25fc47d8353059e391c48840cb800e25fc4b58a430fd6393c003803f1d5228446918980813718341b681c70602080414882490cfe07f404d80d4807f00fc065891d122e032c48e803f02fe0f8c6b380f111da24ec499835d101505fe0bf80cb123a00fc496818d92760614499417f8196141448e803f125a0ce40c68903031e24c46a8817f0ada24e449785cd0b52132c12980b9133e1cc43e984a50c65063e065891d007e0ce40c6890309da0f7469e80b90fe234fc3ca80f11e5239c4499418d8196247401f84f10696391c0c089311e5224cc07884ed0d5a04fe78780de819700fc06580f502ca0c140838481031a04fc0c78538831b392c192802681eb06240c6801e819738f401f81650692041c15086530196007c19c800701e9032e0658189800e25ca065c03f090206240658165020e063409f801f0a720c140c7c3810961032e0c4803f02ca0d240838c3d05f6035c6218a550362032a0c4c03f031206342a6801e831b001c216894683130d2c0b2810714aa14ac17d821701ad0596003893682b728e42e685cb146104663da8972812f1b3433185a71c8100fe04b8119007e00ae47f84fb0055025e04b84f1007e046430982ef0cae13f419e815b102214a473e84ed100a259c3b08e4712420abc486415b85de0dbc4bb815f0ee603c42dc823a812f001c47d8119067a195c04b41198232056c0e1803f11d60d44278816511ed056e08c81c3007e0464278843106a6195c177816512ea25742d486a10dba24843af815a82cb0bbc1b7815f0ee603c42dc8de28233001c47d803f000e0dbc4b982ef041e0e3411c894681ef001c492897f04ae0bbc3b98972807f046407b899d007d05663388488823323c401f80f712a213ac06c81c312b103de01f801f000e23ec003827514c60cf481f809681eb23ec04bc00712e62604275852880e713b4294403f807e01cc47888eb11fa359c47b88ff09f615243cd4073807e01cc48d83e31ace24840788125125101ce01f8073038a0f8c6b380b901e213f404b8e47067a057c4ba897708fa243204bc33d02be25d44bb90af12cd01ce01f895109d6255c2788e9502be1fcc07887331a7e060405c834b1bc6241c0fb87b6807f001c01f892480d3001c74a87b509da2a8201fc007067a255447d897f12e6083c23387b5128e1fcc0ac83630e6603c480787fb017213cc7558a331a8e2442015c81111ed007e4aa8007800e00fc0c8818f119d001e01f80070056002c0c7801f11fe01460c288f6807f025c00f80f70232014407a818d1c8e00fc476806900a30144723803f11aa07440e7889511ad01460c480730016014400f850d11aa33a42598f510d0e2ef401f83451e820d940fc903302ca06e47e1862d017e06cc06d81e483130d1400f850d0d960faa07bc119012e007c0c480f509e61fec1a2878701ee081c0c6801f11fe197c4764189838213cc3fd83450f0e03dc200818903a6002a0c4c1c109e61fec078818902be128a103c00b0802074e283810d0bee0b147ee41d1803e42e20e0c051031303dc46a405180a201cc00584e701b2233a08cd0b5012f070408c80071c8e0704015800b003e38f40c4809712de23d420f89408313001c015800b09ea139c00f897711ee09e44a180d90ce21ffc401811b12663a7c38681890916398c0668486812f025c22882870382001c0e88e3d0056002c27a84e708ce074c1038457042a1ff43c987ed043e194c794830517d6392a10fc47508261aa210ac00700563354005420788ce1ed410a87eb02ea393c2a341d3800e00ac005846709ea007c47f8175040e175c49d41d1800e391c015800b003e17840e888f512ce107c71e894083a3001c723801f0bc200ac005845512ea23f420f8276812f001c72381c10056002c27a84e7003e38f428887af1c9e09e404b84571d6a33544b741c18382001c0e889510056002c00f895911e2107c18c893c83a3001c723802b0016139c00f895912a2253c48d835f11e205d420f893d03a6074210ac7b50cba19820e9cd230caa08520e8c0070056002c4a884671c8e253c1a584f509ce025c288892d0f5e1ec40838a550e0e1fb415080b90ca6107420886a88383001c723802b001613d4273801f12b2255c4a8894f08aa0a7c288892d0f5e398c72784d30f360c6c2f2891a837f10047b2417d8c1e05f20d0c60f03f20da42968e8f03a607440ae821e82fb141c62780db1fc213cc20084dd1fba0f0426f80c508d20e0a060c4010a0e137484c85f480a30304473801f8d46007c028803f068e05f41b681f9005609420bec05101ee38dc00fc051007e007c015800b1c8e05f427a818f11ea070447e417d807e391c1a385c480a3014400f892d031e23b20b5c16b076a18640df409789ea0a7a039c2e10056001a028c01f00e600ac0058275067a025c0c784e7044a0144335801f0a1a068447740979c8e00ac00584f509ce169c35687eb0fe21fd43ca87850a2225444a784670532)))) (q (q (q (ReplayFast.packedGroup 6 0xd140c484eb004a03640b2833d02320994077835902ea41b403f903f02120cbc3f58df70eaa07dc08b412182ca0464090818882570b8c132865d0c91049e11986a8807f007c01f82e9023100fe093809b007e0b7c06bc2670056041c1a4800b01ae42cc09782d903b205b2093c2f3003d016619c8cec800f001c02c4067800e019a092c007132904660038946822f001c492410f800e116a084c00712fd03e6003896a81ef001c23040f5800e2702077c00711f5039600389c681b3001c48840d5800e116204dc00711c501fe003898080e30bf4345406980fe01c41fc4027804e423418c834b01a9009e11780ad0696068484a8369069607e42968027045e42340e382a900d22254366809b00ee04dc1368441033a0cc4250856f17662e945ca8b5507923efa04dc89500d2002c01381c706d20c9c0038059013624b4061c18b11d9026e04d818b05da23fc47a86570ce2068a04dc8f112b2026c4a7406986d2071c0d6822f015a04c4193834b004e4234061907d01b203940f78f9d2056110c22084a7062219ac03440e586d20d2c0fc852d211a06bc0ce40d986960da40fc852d211a02ec250819c81ab07e48498e7e819713c4731804a818b12a421740bb8aca1352013c025004e09a40db40b388760ffa050c4f11f65026e27680d8812b195c10e404b8056002c4af803f8096001c2d28937013600fc4b983290fe1012e0258025000e298c16f8301000e24dc4aa8421122223ec01f8973128e27c40ba87f10fee1dcc13287430409012e025809b0195012e003802b00161b3c3318a6300960e8452d8dc4809700ac00586cf0a1202ec050802502ce0584059804b074e13cc08b8429012a0312059c00702c2298c33186cf0da202cc0728a5b0a360352072ca5307f6176413786390c0215e40a940b3800e298c331850903b2176452d80d51b9636b46c283cb016636d424b82f48177001c05d802b0016198c531810914b603546018dcb07b636fa05dc0070056002c36786d10c3a00940a083c7095a05c40978a5b0cc6298c60180bb1b9503560038960818b03bc06240cb800e198c20440bb81223e4c3e28dc70d72374c2be85af1dbe345c3758dac8167001c4aa891104a6249204dc007126e0bbc4aa4025804a00ac005809b095630e407c409b800e00947558367112a298c0038937130223ec4a384ff08f5025e096816700ea0604267882e80d3001c49b898111f625cc2a48f98807f001c08c8936804b0094278802b14a2002a012c00700d200fc49b88fb130213fc04b8025063225ac4a384ed0cc9025e003803f11f601a44c084ff126e195c4aa8a1105de0cd44bf80d512d613b42e5828b047e189c2f78c2d211a251a034c03f0056002c0d38ea8807f001c3318a63126e001c492895506a225cc17787731c8e01a43f580f7066a0b2c015800b11f600fc36789811bae09f41808946807f001c47d817512d625cc49290270c16251c05d8a7312c20e9c11483971bf100ae01580971ab200fa04bc02b123a00fc0c980f480e704fc828403b927623b40928932805700fc66b803b00e6025c015818c812f026c1bd803e80e7026c01d8e47007e00ac4ed813d06f629941b08d230ffa1fb4287403b8056026c01f803b072201cc04b80b313ca0d544e583df13b902ce1a9893b12620f7c481409780e600fc04d803b072200ac52f8a1514ca0f7c1b089da8103183c24c403b80e600ac01d892d010224c449c8903125e290c12c8e510c6901ce01d802b013613c41a5818101e205ac039893b126224bc4998355072e13a41bf407394be29944ed8a5d14c20e5c274836106fd00ee218809a805700ac66b803e8057025c01f809b00760e44015809705de00fc04d803b072201cc27e80b3084e049a059c03f072213f4093820f12ed025e04d803b00e602cc01f8391012e39f406c87ff09d61d2c15f8a76812f29ec1078a8e80e701cc01d803f01360e44015865705de13f41a9817f007e026c1c882ef007e0da4278897702be0e34078866b03020c7c0e3830105a901ce01f809b00760e44278809713fa19c432b833d00e627dc4e7815f09d60394078844d021e060416f831f1f2d025e01f803b012e195c73e87fd0fda3bac2e187ff0dba19c434b85a50739025e01d809b007e0da41c884f1151e057c07881810642071c62d403b812e00ec065802b05de04ac107842712ed04ae27e8127929620444a14097819600ec12f84810d0e025a065c09b0076032c09388f709e210b40af8f7d129203c43f98d3f03021ccc05c834b1a6a2732093c4f1024e0d4c32b82ef128625d415f8fa50e9224343f68e472112259a093c35305de10b40af8773129203c412c818106962412065c09b0076032c059c9f7067a16fc3f886dd0166279a065c03f024e2a3453b80cb057e28941ec8748824f083c49e403b824e00ec33186cd05de195c2d14127813600ec33186cd0b4e00fc4788127151a2a4427580d8824f049c1c48425050d049e2788073144e2a3c2e6815f1c7603c42f48127060234fc0c080c5063e04aa039c33d0696391c0c080f102be27dc5478073151500ee04d816b031e064447e88e905de195c19782590b9a084c414803a8323026c0b5818f06a606447c7866b03620bbc167838d12e906c648684eb0449064604d816b031e06441a9803f059e06c4278818104aa) (ReplayFast.packedGroup 6 0xb040a990ab1a11003e0008bf10012018c01c8d010b06017c0078c310062051c7828cf90dd23e4c1f087370f8a33ec06a816f19e6105c2a987e71a0a340c6838d090b7a0342007c00117e2017c01c8d010b06018c0078cfb07c233e42aa803702de1f147c98f04801f000401c8bf100be34042c18063075e00fc7908d030aa205bc36987be8003018c00f84a9095e002401c8d0107de0fa40078cf919f615542c0802d02de1f043df8ea51dea0002016c063003e12a4007806f07d233ec1f78cf900a6002401c8d010766045c3158d0b1a06144c28a809f03ba002c672803d186202b4016808b1a12120c64d80eb1e91022e3b8843d0a6a029a01ec5e70079014e01c8d0100c6022c1f78cf90aaa0fa467d801f095233dc00481ed0d261a546858d091a0e02944ff8c9b00a63412045c03903e901ae0a48006800b15f42208d04800304bc01e8c31000201ac0368ee719363394205800503ba001c63d815119ed018e01c8d0100c62fc405e800880c700e468080091e6e046467c8cfb1f42047c683868f1a1100e60318cfb00722fc41f9800918ae078c67c40398012018c67d806102360fb467c8037020e12bc01c85230b1e33940ef8cf702e205b43b686ef02aa022a0b8c40b02aa001a0a6c12f0ef21bbc782403980c633ec08d83ed19f200dc03080391e09041e685806319f6046c1f68cf9006e018478286150dca341477a81071a12162c097406380121bb464d83e7003e06440a681df19ca05c42d881991a12003439482a7056216345f8802100c633e462585f903e60f4c63d419983222fc41f38ed300220024010900319f105c60c88bf10b2a0f9c3c68cf9004200220a6cbf1076633dc0f5814d0ff212ac2468171000d064600f80cf09560ecc2468171000e1bb464d81e90df9018e3768c9b00c60f9c7e4872b1f2607a45f8802117d233e42fc8c7a83130dbc0658007031623d20bfc3e501dd05de6148e210236384209fc13f0b7d03462cc80d082eb13b4116416f878e16aa087c3c7021d03de1e380f682db0f1c77b4153878e0eda048c3c7012104be1e38e3081ab0f1c06a4087810e0a1a08dc3d1050d04661e78286822f3a1c0bf4023803a008a083c6b902e903ee28380fa82030f5462f40bb8c6e02ea07cc49f0725039e0a1815119710336723800680ef01dc3c040af83f20d0c1b28330810705040058073022619dc24082a90272359c3438b2106b20f8c07884f1068a071418d8ce30ffe200c384874b1d3e1b743868561019a0bac11b84630c4a055c0ea8cbf04c60ebc04281bd06ee0cc40418f29015e06a2039c0f90c3a01cc0da835b0552001c1f180f109e2359c0738419001604e4343831b0ffe3a7c080880b1315040633b84ff02362c847ea817081cf10047ae8e47038a0f8c02684f1068a359c017817101ce12d42ad8a7f025e036c51e873502a634e207cc1b500e6001c723899d132e263468887fd0fda41444e14073800e01cc0b688d680e713c420c800b00e60f8c07888df01df202c06f865509d60c343ca8c4080e7001c72383e301e213c46b389ab133205b420c800b00e6271202bc01f0aee015c29385030a420f8428c40dd88da03660b8801e81af146400f40a989de007a04dc59501660f1204bc2f3129d01fe0ac800a809717242e9403f87f20374143401f803e012c06b80a9003e33a4025401f831201fc00f811909d610b432a8f7d00161fc43f987950efa00fc06c80970135036602581071886295407c80b905560864143403f80fe007c08c842d001600fc0258097013604047318c4314aa133c07c85d101b240cc05f84e105760e3204bc07f028202a203fc04b0606063403f8117031203bc08c82cd0ffa1fb43e790510136025c06c411780fe03bc08c801f03220b32077c4ff01dd012e08b804b0151045e44a811682530d6c094416d805e3d7425a850106c60d143c383e309e610040b88fdd14fe05bc2ad82f71fc904f620085030c320ed4032844b01b63e32094c2eb0ce6114c6ae87dd097640f2082c2eb0caa04f434d402380460d240cf90cb02ed00ae015800a812f041412d8343004a00ac0838a551cc638f4182800b017e13440808129005a14e40b6809700de42cc1358f4f14b106460c887fc8327195c49c41918fda3df40c4418f89da34720c6c3672019035e17d80d682bf057c31186211b2d05fe0ff8d0082eb18ec365417189de1004393416783de07d41618f6081f7176c0cc80fa825713ac079812a82a7106480140dd82a610fc20180dc82cb0f0c1df84b482a710fc0a983d7079230520a9cc0b07a23772084c8fd021205940a988e502ce359c4c1897509d641b413b416782a623940b282750095054e0b3810902a6359c4c1415382e2002c089816505e2054a0b8c1650212062c4ab81711292359c088898282e3059413a81410316255c08483e3038a013432b82f102d6260c1b084ff06c63574335807082df11ac086416b8d8e0a4a0b3c18b12ad059649c810902ce062c0b2416792ae24e40b3898309fe04242788e6311ca25d43e78ce91291059e0b389571ace04220b3c10912723ba40b2c91d11c905862e6833f069e09641738cec82bf367c3178e2882a713ec3388210827b08f418787da826f044c73e823502dd04be7e2855b00f60192096c4ef1a71048616885cd0ba22a9a08bc1210136)) (q (ReplayFast.packedGroup 6 0x560f0824f002a362c6b683731e85005637680cf00ea12ac2ec901f054607ea006c12d1b7a3794712804301a61c7c7c9800d1bfe01a4029814b18da001c02d84ab019e3072006cde50086034c38b8ef51cae0ebc04f81e11aea00343d286f709023324154801481373d5c046c0010b621b440c6807a80fb13cc69c400d801a1a440568dfe80f702942b2809700f614c42d980011b7a15a46f2856b0012159c712804301a61c7c7c987171dea395c2d8809b011a307476a807d00d102360f08d751c2e02343d2800d0dee332424082a918fd023670b8515005e37fc029808c80f716c436683450aca15ac00085b10d961b342fe8569025a048404e85330a620de468d843307ee01ec339815e814b16c4365409d800215ac2b385b1013a029404d8938814b16c400080970ace09d40c98dbe813b16c42b385650ad215ac04b80010012026c49c82811bd2365402e820b06e61ce204dd0cd1c9a1b32049c09b183d02266c18d5f1b1601b43d286f71b1e024c65982a91b2e126c7e0408780ba06945518da680cf04046c3405d80863cac18380d31b2a082c7124041801201ac00280d30053369c6d88ed517f9005e38c805a801b01b406340018002077c0f480970ad615a42b285b3001201ac00b8029013e14f438b8e571dea01740068c1117ee021c07581230fa2058c1548227056a2f8a006c5b30ad2025c0f481df000215ac0048017001a00a42b3800500d6159404f853d0e2e395c77a805d0e3e1dac76a8c8d00ce010202ecc071ad2376402f86f7055202942408fc10cea00b2014c017001a15ac04b800903d215a42b386ed0052301c6f48c8b02f23302014c0170dda0ebc006856b012e00242b285670b6614c4043805d1c4a01a40148c8e80bb025c0ef80170dda021c02e800d0ad607a42b4806b001200042b385b30a9e14f4105871f1f261dac044814100ce0e7c25a8497013a11cc08f409d990631dc04e8c9280bb017c02e8cae810f005c006856b012e07a42b4806b001200042b28567183a30845f28bed0a7a0a1423980e10e3a1c0c07e40178ad6025c0f4856900d6002400081df0aca16cc29a80171831019e083801e802f021c6b98e170a7a1c5c72b8a9d1c32110463580171f520aa42c68e1b1e9e019a043cde118323b546fd400d82d20034072856b012e002400081e90ad201ac2d98565013e14f438b8ef51cae001c25c80870969027e07a8de4810f12040ef81e9012e15a42d9808718222fdc03680a4810f12042d98097005e07a42b4800103be021c04f8a9d0136029470385150292331424d8491005a10f42c687ad18d103962b2856902d216cc09684b8813f35a476a8d6c8137026c6f3400d82d207a404b85690aca16cc376800d09a2027c25b84b8801b15a42b28d390b6600bc006409f82d2001c25c8515013d00360b480070dda025c0f485690002077c2b285b10b66014c08d822b0496039400681090c46379a006c01f020e247a000c1df03d2025c2b585690aca159c2d885b30a9e00046c38d951b1e357c5fc81010dda32cc0148c8502d2003208dc439096900363768cb31b22361c0cb81090236365c321858d0ac600342e384d682370594769402988e605140144107820e07a404b85b10236047208fc145199504762b281090816032c00384f10a06146437685cb01c9046e281840b03d2025c2b285b10612001c27885190dda039408bc5cb0211041e04b85b304ba102c0f485650b6203d40ad85b3012e07a40ef856b0012080c79587171cae04040838565081609742d885330a620d2c250861b1ace032c00388f703162542083c10718222fdc62e8c1e820f3b5404d8a9d1ad904065fc8ed51b1503d63578dfe81d73b5437b8bf681cb33240a48c1c81ab195c32540ad823e000a04bc5b1021216cc1d885690aca16940568097003e13c46b38ee312de23d427f80a714a2259c00387cf112a2502053c02b0969025e1d8801f014e259c00f86551efa1fc436e86a1012e03460658006815b007c2b485650259029e096894e814b0ee42c78bf71daa35a204fcccf02923092010c0a5013e008479b8c00814b369c5fe8f031b75027e5fd80bd1b55026e76a80211c0100160028e0318423b546f440959e6e3c0c610408d8cc6389404a8c6d030e01a2045c0211c4501ee4a485cb0b9a2882035c0091a86010c6034005800a377c08d8c0c800b008400240699c2e37fc5e88cc880cf37cc70e8021184d018e066807301ca049407a8345000e13cc19f8bcf027d014e03d809a807b18c405e80910be6035201cc543193e3f0a016cdeb1c0a3b546114005982e315c610400199fe00045f880630072340400480050c56340c016803f1e4230c40188cfb00c216040a6402d801200045f8801f00723404002811700c612a425783e1088233e462582bd0816001c0a7814918f6326c0348f6e800b00045f88063001200e468080051896019c67d83e119f200dc007c0f70f1e1bbc046400580022fc40298063003e12a42578009007234040078ce5005a33ec1f082db000a33e464d803700d6102c1de402d807a30c40078ce500022fc40298063001200e468083af0b02018401f8f211a0615440b783a90f7e00b4682403d801e33940008bf100a6002403180391a0200c40808cf907c233ec2c0806119e63c1468286e5005b091408e8ef502ce) (ReplayFast.packedGroup 6 0x2f2027c55702e605bc663857d0882337201ecbef0b4a00f414b8662807b336405e806d197e0554003840b007a32da00bccd9197e1a5466f8575009e005c0dd829b0141005e66c8cbf19a6333465b83730c621a5466f820304360984001873d0e7615447c987c3130a331c0408bef00ae005c0aa809081033e841f48f371985014602888f0800b00147a681770102023c08c8c208103305c05e8e02805701cc040802a81a7162480f402d804a025c1a28589005903460128048819b165400040cb84ae23aa02bc05703e9007e09e801e818f032c00f40c5818a007a059c4bd003d0286050801e81631f1c00f40af8ada007a056c4cb003d02960e1801e80cb019400f40a39876007a04fc419003d02764ce801e8137355400f409787c6007a049c517003d0236803801e811705ec00f4089838a007a043cd51003d020e75c801e810312ac00f407b8952007a038c503003d01b6257801e80d71b2400f40498a3a007a012c4f1003d00767ae801e802f005c00e8c231e6e30aa00ecf030115005e6fa8c0f017a37aa006c01f001a0d2c0fc81c7002e0e4400e90430d4a19341988243048201cc79e8448803b007c00b800d039206b4012834b003a198c13884e1021a3eba020cee3003d00760e5815d0c12076c25081350c7d005e020801e801b007c01280cd003e0094033800d0616005c00e80490bf617ac2ee4049803e0094033800d061607ec00b801d009201ac1d5801f00ce00940408eb08093007c0128067001a0c2c0fd8017003a0d2c366850508ba01ac07f813901d23c64759402198e6007a00bc01f004a019c006830b03f6005c254800b0cc604e4794820d1979005e00f84f10092007c0128067001a0c2c0fd801d069607e4331802f1c8e02c401080170496007c27884b51e5202cc00240499ef6007a020c00d004a01c42c48041003e0d2c0fc84f1100239540c18ebb09c101066a9801e803b007c0398067001a00941a581f9035a007425483f303f60c2c005813903da0124020801f004a0332020c071021a3aec1b6868700d9007600f81ad004a0d2c0fc84f120b2028c125824700ea060400f801d00ce00340128ecb03f60c2c04086171caa000402040739eae007a038c01f069631ca036c1590b3a32fa02ec05d00a501ae18a8bfe801b225400f83e301e21af416f8e4700a601ac1e68109004a01cc6b3806d1256003449d406d803e391c02984ed07c603c435e82df00d60f340848d6709e242243f58e4f00da252c32b8e7d1892002c1318419005e02ba036cf29192d01ae477818f11d9000600085b680d3045408989f301de27b2033ce47004d01761d8810880b7257c00f405585e20352029c0531262015400a894e80ab014c49888f5003e062c48e800680a7007c0298189129d014e47a801f00a6001c6b3896f112a04444a0405392ce09d447a801f00a6250417f86631a820cf42df87eb1c9e359c012802b12de09342f484ab05ae3e62029c8f5003e13ac8368d6712dd010e02389070086007a023c0450016007c48688e9008e24140b5891506c213fc27580530fd6393c35a866b038a0f8c026805b1c7a0154038405b802a0e3c0cd405380aa3a54481801504ce0bdc0cd81331931011e023891509fe3444744805280ab0d341b38363122a23a448284ff0ce61ad43fe87ed121a014e00f87cf0f6a234448e8902808b0114483890d008e24540bf801e808f359c00f4045803e0dbc021c8e90196062c46840419b9a36bc7338db6804b2474012402da0560152014c18b11ed006e12e904c802f00043794015803e0f8c48e80f1000e002400a80170caa04a467488ee802f007c48e8007002a00244ce810907c607142788341026e002c20c90a919d2005c1a083031c9a06ac8668f3b0bf9005e00f84f108323f142f4801b049a3ac463880011d1a16dc2c8844e802b007c48e8007133a042400488f7001a33a44a1400d89fe13c4175867301060b3420c87ff215242ea004c01f1ace25dc4b784e9003e267408483e301e213c432a85cb0d521fc43ca80df055a002c20c825c8003007c281839b0ad6025c046809b0012145403d86b30b6600bc00085690aca159c298800d002a0ebc00b80290082001438b87cb00ce010c04986b90d2200b2021c5bb0b0e1612014c017002a0ebc29885b30ace15942b48097000200bc046809b0a2a15ac004800d00f61b1c2a781e1008a1c5c72b8089008600a425586810095011602e80870416361a021c1e1002a0ebc04d807b0ace000404b856b0b66022401486b91f821124154806f0dee407c6bc82a31e5100a60f080170aca023404d807b0d8e00042b385b10b660ed46f1874f0442011467582d9019607ea00bc015075e14c42d985670aca15a404b8001005e023404d85150ad6002400685351b4e00a46c181e10faa359438b858f00da395c77a83b91f9212041548689074500562d985650ad2025c000808d013604b403d86c7002a36c437680cb1972001c0a480e717fa321c03a901c802b16cc2b28569012e00bc046809b0a2a04b403d86c7002a014c065800702aa05446088c8d008e416200ac5650ad2025c046809b025a01ec363801518d21bb40218c44802b023404d807b0b66159c2b28569012e00042b5812d0d8e005400b805b02aa034202dc6ed17da010e0a580d0802f01ac02080171821))) (q (q (ReplayFast.packedGroup 5 0x1254220800100ed016620080a914fd015e359801d00ae000c062802f00e210040548fdd0ab6036c53f40578022026c35986cc80a300441b78de30152102c08488d311a2237c1a885cd09d614bc02c87f10fe61e54399809f0412002c23382b901be32a474c9060800701fc001403f8152150201ec011016100de05480b4802f005c1b0835312b1005e478835511fd0046008802b002e235c04e893d006b062c477401780e2225401b88f10056236401280d7011a005c4a8865509d604dc005809f006a24b433180f300aa079c79b809501a6324201ac025112a00ac0468017006e236447881370016027c01784eb0caa0284078803d0fe21e5401a403d8692022c050810305f2099c0858895004a00ac0468017006e2364478813700161954828904f0086170c05f81ab0b2e04c47c581cd206900de0158895004a023400b803700160614028818b11bd00de0158895004a023400b8037000e237c4678f7d0fd6393c71a85ef018200ac0be8006806f009404f802f00562254046801706aa0ce4179818b11ee15ec32a84eb047a1e9c3f8866b0e121e5436e86a1006e00f47f882dd018603cc1118f0302ad00f60128e470b721ac40294037804a050c01ac2ad08f2097423281bf00a5005e473801712b10046038801100d60342008c01105d200ac01a8007010e239c339838d11bd00d6052801100520044174838d0ce6005e0c588fe80230aa401588d90096254432a80a512b219cc094823d01e20ccc010400f820a0c3411e4001880201c42238079002211a403d80ad0002149c67781ee800301ec032803f0b22100485b803f01f60002001c00300ae050c034800a800700ac09c8687196e33340388003081602a400b8bef006a043c3c5878f1d4a1bbc0078cc3006e41847738f051956035c66c805f00c20f9c0ed8d70801f334c1f68cd90c62003a01ac4b519a5005e343802b027232dc0018071199a005c7fe80a3019e166c03a8cd9078a18c41f4803d0211005e343802b0272000c054801701063e1c7858cd2802f01bc015813900ae1a1c7b3813b0cc600d2001c02b02721a1c65b8ccd00063364318809d0211000e343802b0272333400185b5002d000e01581390d0e042465b86290c5e337405d800280db009472f40638d4a037202bc02b00c5005e0158016809f03c4050403d80d6024a01ac00b00fe3ca42ce8cde8067020c1f080ac8063026c032871501b1005e25a8072801f02f400b80311956015c027800f188d00c6042803d19be154c05e805702de1a542c18cbf03ae32c200bc5a5006200dc01a8033185e330c6558c790aee1b5c0ca8295002d015e3e1873701ee) (ReplayFast.packedGroup 4 0x14a007c001004e23ba001c36f018d000600e80010056000c01488de8003003c0178013014e100401580a9006e0ffc53f8469003e02dc82480011ecd003e007801380060dbc054803c801f004403d800b080200ac00181090d46391c00c8037008a096400783b5093a00fc01880f9038e03b401183e100663dc4794807d01720b7c2e182131df5003e0088109000601ec005804504b200ac028818b11d60d441798374800700440388003112a003c05486cd0091003e00780c50022000c44a800f20fe016c46c836b021242a401c80a312a213ac02a892d05f23f940098f67015900e6001800f07f61a8c05484390039003e00e8003112a003c01588d900161a8c4a880e3125a0d2413382f901b202ac14e400f8006225401588d900160dac33d8401076a018c4a880a701c624b4723801900da0d2401c400380ae003c059802b11ce252c1758003018a25dc00881092152195427581270b9a391c023400f927a00ac46c804b0016045433a895105d6003a025c0c5002200ac02581092152254432a84eb024e1734064890680af01c4054805700b223c402f80af013e2364005813712a1017e008805700b2246c08488f11c721ffc36e893d0056012c85483ac80b31acc0158003018a00bc0088071018a100400e8059002641640568f731ece)) (q (ReplayFast.packedGroup 3 0x2c84b8e71009e24b2006c0110002014c27681090b96017400d400386de006400180170025000e00880010006001c0848259008600740088109000209640218257001a000c00389190316003a00cc00d0002000c003803500220424000801904b2010c0018007003b019c0c580ca80330004001800705e60ce4009835306a223dc144823c801b004400c834f0002000c00382f30212014c276833902c2004c0218257031623dc11e812b0caa19cc0068127068e169485480cb11fe40cc010808b03f21a640d586a306da0a3c05f809903e100660088001022e014a006c00d122d004e00880010006001c179810902ea) (q (ReplayFast.packedGroup 2 0x4242e5800309da0014015800700121acc0128097002a03c479486a90fe21b74020807b00160c5c01d400580220424854800100ba000c01580970112005402686631e5200b471080cd0009002600180010011000e008800100a6000c27681090b960094063800712a2195435487f10fe61e543be800d013e) (ReplayFast.packedGroup 0 0x8800100a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29245 : (runProg 6 (evenMask 217) (s29245,get4 s29245 0) p29245).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h64 h72 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29245 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R (R Z5278 u79 79) u106 106),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6833,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2815,(R Z7772 u104 104),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z130 65),Z4375,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1322,Z5668,Z1322,Z1322⟩,⟨Z2189,Z7209,Z2189,Z2189⟩,Z3044⟩,⟨⟨Z488,(R (R Z4799 u8 8) u72 72),Z488,Z488⟩,⟨(R u84 Z1447 84),Z6216,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2409 109),(R Z7506 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3413⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4897 u8 8) u72 72),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6528,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7630,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4007 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),Z5445,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1948,(R Z6860 u104 104),Z1948,Z1948⟩,⟨Z2843,(R Z7805 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u84 Z187 84),Z4520,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1356,(R Z5797 u106 106),Z1356,Z1356⟩,⟨Z2235,Z7311,Z2235,Z2235⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨Z535,(R (R (R Z4819 u8 8) u72 72) u106 106),Z535,Z535⟩,⟨(R u93 Z1486 93),Z6288,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7525,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4979,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,Z6592,Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R (R Z7684 u64 64) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4035 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1191,Z5511,Z1191,Z1191⟩,⟨(R u103 Z2022 103),Z7029,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2893,(R Z7852 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z282 78),(R Z4651 u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1394,Z6016,Z1394,Z1394⟩,⟨(R u45 Z2302 45),(R Z7354 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3263⟩,⟨⟨Z565,(R (R Z4840 u8 8) u72 72),Z565,Z565⟩,⟨(R u93 Z1527 93),Z6408,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),(R Z7543 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3564⟩,⟨⟨(R Z958 u20 20),(R Z5037 u106 106),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z1808 103),Z6656,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2731,(R Z7710 u104 104),Z2731,Z2731⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4231 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5601 u106 106),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z7099 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u1 Z408 1),(R (R Z4745 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z6128,Z1414,Z1414⟩,⟨Z2329,(R Z7396 u64 64),Z2329,Z2329⟩,Z3339⟩,⟨⟨Z600,(R (R Z4863 u8 8) u72 72),Z600,Z600⟩,⟨(R u29 Z1569 29),(R Z6472 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R Z7575 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3619⟩,⟨⟨(R u84 Z1025 84),(R Z5241 u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1846,(R Z6712 u64 64),Z1846,Z1846⟩,⟨Z2779,(R (R Z7741 u44 44) u104 104),Z2779,Z2779⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3974 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R (R Z5294 u79 79) u106 106),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6841 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2820,(R Z7776 u44 44),Z2820,Z2820⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z4422,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1330,Z5716,Z1330,Z1330⟩,⟨(R Z2212 u44 44),(R Z7241 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3049 u124 124)⟩,⟨⟨Z499,(R (R Z4803 u8 8) u72 72),Z499,Z499⟩,⟨(R u84 Z1456 84),Z6240,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2420 109),(R Z7510 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3434⟩,⟨⟨Z750,(R Z4928 u79 79),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6544 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7645 u44 44) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4012 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1152,Z5464,Z1152,Z1152⟩,⟨Z1957,Z6871,Z1957,Z1957⟩,⟨Z2850,(R Z7813 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z206 1),Z4535,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z5956,Z1360,Z1360⟩,⟨Z2273,Z7316,Z2273,Z2273⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z542,(R (R Z4825 u8 8) u72 72),Z542,Z542⟩,⟨(R u93 Z1492 93),Z6360,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),(R Z7530 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3503⟩,⟨⟨(R Z907 u20 20),Z4992,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1761,(R Z6608 u104 104),Z1761,Z1761⟩,⟨(R u60 Z2645 60),(R Z7690 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4048 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z5526,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z7082,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z293 78),Z4695,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1401,Z6048,Z1401,Z1401⟩,⟨(R u45 Z2310 45),(R Z7372 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3310⟩,⟨⟨(R u16 Z570 16),(R (R Z4845 u8 8) u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6424 u44 44),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2518 113),(R Z7547 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3574⟩,⟨⟨(R u84 Z968 84),Z5053,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1819,(R Z6672 u64 64),Z1819,Z1819⟩,⟨(R u62 Z2742 62),(R (R Z7717 u44 44) u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4318,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1286 93),Z5611,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2121 109),(R Z7137 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4769 u8 8) u72 72) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1420 60),(R Z6144 u44 44),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),Z7491,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨Z607,(R (R Z4870 u8 8) u72 72),Z607,Z607⟩,⟨(R u93 Z1590 93),(R Z6481 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z7589 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3635⟩,⟨⟨(R u84 Z1035 84),(R Z5248 u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,Z6766,Z1853,Z1853⟩,⟨(R Z2784 u126 126),(R Z7745 u104 104),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3984 u8 8) u72 72) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1117,(R Z5306 u79 79),Z1117,Z1117⟩,⟨Z1930,(R Z6848 u104 104),Z1930,Z1930⟩,⟨(R u103 Z2827 103),Z7784,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4454,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1344,Z5749,Z1344,Z1344⟩,⟨Z2219,(R Z7269 u104 104),Z2219,Z2219⟩,(R u60 Z3056 60)⟩,⟨⟨Z518,(R (R Z4808 u8 8) u72 72),Z518,Z518⟩,⟨(R u29 Z1471 29),Z6256,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7514 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3470⟩,⟨⟨(R u16 Z796 16),Z4955,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7662 u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4022 u8 8) u72 72) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1158,(R Z5474 u106 106),Z1158,Z1158⟩,⟨Z1969,(R Z6947 u88 88),Z1969,Z1969⟩,⟨Z2859,(R Z7830 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z4556,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1380,(R Z5984 u88 88),Z1380,Z1380⟩,⟨(R (R Z2289 u106 106) u124 124),Z7330,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z554,(R (R Z4829 u8 8) u72 72),Z554,Z554⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6376 u44 44),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2506 113),Z7535,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨(R u84 Z923 84),(R Z5005 u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1786 u39 39),(R Z6624 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u84 Z2667 84),(R Z7697 u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1200,(R Z5544 u106 106),Z1200,Z1200⟩,⟨Z2041,Z7086,Z2041,Z2041⟩,Z2942⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4736 u8 8) u72 72),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1406,(R Z6072 u104 104),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z7380 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1555 29),Z6440,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3585⟩,⟨⟨Z979,(R Z5213 u79 79),Z979,Z979⟩,⟨Z1825,Z6684,Z1825,Z1825⟩,⟨(R u62 Z2754 62),Z7725,(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4331,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1299 93),Z5621,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2145,Z7158,Z2145,Z2145⟩,(R u60 Z3005 60)⟩,⟨⟨Z459,(R (R (R Z4773 u8 8) u72 72) u79 79),Z459,Z459⟩,⟨(R u60 Z1429 60),(R Z6168 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7495,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3370⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4883 u8 8) u72 72) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u16 Z1620 16),Z6496,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2555 113),Z7603,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩,⟨⟨(R u84 Z1039 84),(R Z5253 u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1860,(R Z6794 u88 88),Z1860,Z1860⟩,⟨Z2789,(R Z7750 u44 44),Z2789,Z2789⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3998 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z5434,Z1131,Z1131⟩,⟨Z1943,(R (R Z6856 u44 44) u104 104),Z1943,Z1943⟩,⟨(R u103 Z2833 103),(R (R Z7799 u44 44) u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u84 Z177 84),Z4498,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1349,(R Z5773 u106 106),Z1349,Z1349⟩,⟨Z2224,Z7307,Z2224,Z2224⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z530,(R (R Z4814 u8 8) u72 72),Z530,Z530⟩,⟨(R u29 Z1477 29),Z6272,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7520,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4965,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1730,(R Z6576 u44 44),Z1730,Z1730⟩,⟨(R u113 Z2612 113),(R Z7679 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4028 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,(R Z5490 u106 106),Z1172,Z1172⟩,⟨(R u103 Z2015 103),(R Z6951 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2868,Z7846,Z2868,Z2868⟩⟩,⟨⟨Z247,Z4586,Z247,Z247⟩,⟨Z1385,(R Z6000 u104 104),Z1385,Z1385⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7345 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3242⟩,⟨⟨(R Z561 u79 79),(R (R Z4834 u8 8) u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6392,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2510 113),(R (R Z7539 u44 44) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3546⟩,⟨⟨Z927,Z5017,Z927,Z927⟩,⟨(R Z1791 u39 39),(R Z6640 u44 44),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2681,(R (R Z7705 u44 44) u104 104),Z2681,Z2681⟩,Z3767⟩⟩,⟨⟨⟨Z88,(R Z4211 u79 79),Z88,Z88⟩,⟨Z1216,Z5588,Z1216,Z1216⟩,⟨(R Z2051 u39 39),Z7091,(R Z2051 u39 39),(R Z2051 u39 39)⟩,(R u60 Z2960 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z4740 u8 8) u72 72),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1410,Z6092,Z1410,Z1410⟩,⟨(R u109 Z2322 109),Z7386,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3321⟩,⟨⟨Z593,(R (R Z4858 u8 8) u72 72),Z593,Z593⟩,⟨(R u29 Z1565 29),(R Z6456 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),Z7555,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3596⟩,⟨⟨(R u84 Z1018 84),(R Z5234 u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1834,(R Z6700 u64 64),Z1834,Z1834⟩,⟨Z2770,(R Z7733 u104 104),Z2770,Z2770⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4354,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1311,Z5658,Z1311,Z1311⟩,⟨(R Z2159 u44 44),Z7186,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3037⟩,⟨⟨(R Z481 u14 14),(R (R (R Z4778 u8 8) u72 72) u79 79),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u84 Z1441 84),Z6192,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2386 45),(R Z7502 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3384⟩,⟨⟨(R u78 Z714 78),(R (R Z4889 u8 8) u72 72),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6512,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2574,(R Z7609 u104 104),Z2574,Z2574⟩,Z3651⟩,⟨⟨(R u93 Z1070 93),(R Z5262 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1867 u104 104),(R (R Z6821 u88 88) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2809,Z7763,Z2809,Z2809⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1095,(R Z5279 u79 79),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z6836,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2816 103),(R Z7773 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z139,Z4378,Z139,Z139⟩,⟨Z1323,Z5671,Z1323,Z1323⟩,⟨Z2209,(R Z7219 u104 104),Z2209,Z2209⟩,(R Z3046 u124 124)⟩,⟨⟨(R u78 Z491 78),(R (R Z4800 u8 8) u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u84 Z1450 84),Z6220,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7507 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3417⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4900 u8 8) u72 72),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6532 u64 64),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R (R Z7635 u88 88) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4008 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R Z5447 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1949,(R Z6861 u104 104),Z1949,Z1949⟩,⟨Z2844,(R Z7806 u104 104),Z2844,Z2844⟩⟩,⟨⟨(R Z189 u72 72),(R Z4526 u106 106),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1357,(R Z5798 u106 106),Z1357,Z1357⟩,⟨Z2236,(R Z7312 u104 104),Z2236,Z2236⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z536,(R (R Z4820 u8 8) u72 72),Z536,Z536⟩,⟨(R u93 Z1488 93),(R Z6292 u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2490 49),Z7527,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨Z883,Z4980,Z883,Z883⟩,⟨Z1751,Z6596,Z1751,Z1751⟩,⟨(R u113 Z2617 113),(R Z7685 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4036 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1192,Z5512,Z1192,Z1192⟩,⟨(R u103 Z2023 103),Z7054,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u78 Z290 78),(R Z4655 u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1395,Z6020,Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z7360,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3298⟩,⟨⟨(R u16 Z566 16),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1528 93),Z6412,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R Z7544 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3566⟩,⟨⟨(R Z959 u20 20),(R Z5038 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1809 103),Z6660,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2734,(R Z7713 u44 44),Z2734,Z2734⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4235 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨(R Z2056 u8 8),(R Z7106 u64 64),(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4746 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1416,Z6132,Z1416,Z1416⟩,⟨(R u45 Z2330 45),(R Z7397 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3341⟩,⟨⟨Z601,(R (R Z4864 u8 8) u72 72),Z601,Z601⟩,⟨(R u93 Z1580 93),(R Z6473 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3620⟩,⟨⟨(R u84 Z1029 84),(R Z5243 u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1847,(R Z6740 u104 104),Z1847,Z1847⟩,⟨(R Z2781 u126 126),(R Z7742 u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3976 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1108,(R (R Z5297 u79 79) u106 106),Z1108,Z1108⟩,⟨Z1924,Z6842,Z1924,Z1924⟩,⟨(R u103 Z2821 103),(R Z7777 u44 44),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z163 u8 8),Z4426,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1333,(R Z5718 u106 106),Z1333,Z1333⟩,⟨(R Z2214 u44 44),(R Z7249 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u78 Z502 78),(R (R Z4804 u8 8) u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1462 u124 124),Z6244,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7511 u64 64) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3460⟩,⟨⟨(R u16 Z783 16),(R (R Z4930 u79 79) u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6548,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7652 u88 88) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4014 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1154,(R Z5466 u106 106),Z1154,Z1154⟩,⟨Z1960,Z6872,Z1960,Z1960⟩,⟨Z2852,(R (R Z7816 u64 64) u104 104),Z2852,Z2852⟩⟩,⟨⟨Z218,Z4550,Z218,Z218⟩,⟨Z1368,Z5968,Z1368,Z1368⟩,⟨Z2275,Z7318,Z2275,Z2275⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z546,(R (R Z4826 u8 8) u72 72),Z546,Z546⟩,⟨(R u93 Z1493 93),Z6364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),(R Z7531 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3505⟩,⟨⟨(R u84 Z920 84),Z5001,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1762 u106 106),(R Z6612 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2651 u20 20),Z7691,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),Z5528,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z7083 u88 88),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z296 u72 72),Z4707,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1402,(R Z6056 u88 88),Z1402,Z1402⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7374 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u16 Z571 16),(R (R Z4848 u8 8) u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6428,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2519 113),(R Z7548 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3575⟩,⟨⟨(R u84 Z969 84),(R Z5209 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,Z6676,Z1821,Z1821⟩,⟨(R u62 Z2748 62),Z7720,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4322,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1287 93),Z5612,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2122 109),(R (R Z7145 u44 44) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4770 u8 8) u72 72) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),Z6148,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7492,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3355⟩,⟨⟨Z611,(R (R Z4871 u8 8) u72 72),Z611,Z611⟩,⟨(R u93 Z1592 93),(R Z6484 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),(R Z7590 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R Z5249 u79 79),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1854,Z6770,Z1854,Z1854⟩,⟨(R Z2785 u126 126),(R Z7746 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3990 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1119,Z5421,Z1119,Z1119⟩,⟨Z1936,(R Z6849 u44 44),Z1936,Z1936⟩,⟨(R u103 Z2829 103),Z7789,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4470,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1345,Z5757,Z1345,Z1345⟩,⟨Z2220,(R Z7270 u104 104),Z2220,Z2220⟩,(R u60 Z3061 60)⟩,⟨⟨Z519,(R (R Z4809 u8 8) u72 72),Z519,Z519⟩,⟨(R u29 Z1473 29),Z6260,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2467,(R Z7515 u44 44),Z2467,Z2467⟩,Z3471⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4959 u106 106),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7663 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4023 u8 8) u72 72) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1160,Z5476,Z1160,Z1160⟩,⟨(R Z1971 u104 104),Z6948,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2862 u64 64),(R (R Z7831 u44 44) u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4564 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1382,Z5988,Z1382,Z1382⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7335 u88 88) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3211⟩,⟨⟨Z558,(R (R (R Z4831 u8 8) u72 72) u106 106),Z558,Z558⟩,⟨Z1500,Z6380,Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z7536,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨(R u84 Z924 84),Z5006,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1787 u39 39),(R (R Z6628 u64 64) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u84 Z2670 84),(R Z7698 u44 44),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4202 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z5546,Z1203,Z1203⟩,⟨Z2042,(R Z7087 u104 104),Z2042,Z2042⟩,Z2946⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4737 u8 8) u72 72),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z7381 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318⟩,⟨⟨Z579,(R (R Z4853 u8 8) u72 72),Z579,Z579⟩,⟨(R u29 Z1556 29),Z6444,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z7552,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3586⟩,⟨⟨Z980,(R Z5218 u79 79),Z980,Z980⟩,⟨Z1828,(R Z6688 u64 64),Z1828,Z1828⟩,⟨Z2757,Z7727,Z2757,Z2757⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4334,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1304,(R Z5633 u106 106),Z1304,Z1304⟩,⟨Z2156,Z7165,Z2156,Z2156⟩,(R u60 Z3006 60)⟩,⟨⟨Z475,(R (R (R Z4774 u8 8) u72 72) u79 79),Z475,Z475⟩,⟨(R u60 Z1432 60),Z6172,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7497,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3372⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4884 u8 8) u72 72) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1623 16),Z6500,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2556 113),(R (R Z7605 u44 44) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3645⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R Z5257 u79 79),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1864,(R Z6798 u104 104),Z1864,Z1864⟩,⟨Z2792,(R (R Z7753 u44 44) u64 64),Z2792,Z2792⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4000 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z5436 u106 106),Z1140,Z1140⟩,⟨Z1945,(R Z6857 u104 104),Z1945,Z1945⟩,⟨Z2835,(R (R Z7801 u44 44) u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u84 Z181 84),Z4512,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1353,Z5779,Z1353,Z1353⟩,⟨Z2225,(R Z7308 u88 88),Z2225,Z2225⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨Z531,(R (R Z4815 u8 8) u72 72),Z531,Z531⟩,⟨(R (R u29 Z1483 29) u61 61),Z6276,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2484 u80 80),Z7522,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4968,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6580,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R Z7680 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4030 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,(R Z5493 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2016 103),(R Z6952 u44 44),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2871,(R Z7847 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4588,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1388,(R Z6004 u44 44),Z1388,Z1388⟩,⟨(R u45 Z2297 45),(R Z7346 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3258⟩,⟨⟨Z562,(R (R Z4837 u8 8) u72 72),Z562,Z562⟩,⟨(R u29 Z1505 29),Z6396,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),(R Z7540 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩,⟨⟨Z934,Z5020,Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z6644 u44 44),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2682 49),(R Z7706 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4212 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5593,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R Z2052 u8 8) u39 39),Z7092,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u103 Z345 103),(R (R Z4741 u8 8) u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1411,Z6096,Z1411,Z1411⟩,⟨(R u109 Z2323 109),Z7390,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3328⟩,⟨⟨Z594,(R (R Z4859 u8 8) u72 72),Z594,Z594⟩,⟨(R u29 Z1566 29),(R Z6460 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R Z7556 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨(R u84 Z1019 84),(R Z5236 u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1837,Z6704,Z1837,Z1837⟩,⟨Z2772,(R Z7734 u44 44),Z2772,Z2772⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1315,Z5662,Z1315,Z1315⟩,⟨(R Z2160 u44 44),(R Z7203 u88 88),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3038⟩,⟨⟨Z483,(R (R (R Z4779 u8 8) u72 72) u79 79),Z483,Z483⟩,⟨Z1442,Z6196,Z1442,Z1442⟩,⟨(R u45 Z2394 45),(R Z7503 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3385⟩,⟨⟨(R u78 Z715 78),(R (R Z4890 u8 8) u72 72),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1654 u88 88),Z6516,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2575,(R Z7616 u44 44),Z2575,Z2575⟩,Z3654⟩,⟨⟨(R u93 Z1077 93),(R Z5264 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),Z6829,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z7769 u44 44) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1096,(R Z5284 u79 79),Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z6839,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,(R Z7774 u104 104),Z2817,Z2817⟩⟩,⟨⟨Z141,Z4406,Z141,Z141⟩,⟨Z1327,Z5694,Z1327,Z1327⟩,⟨(R Z2210 u44 44),(R (R Z7230 u88 88) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u78 Z496 78),(R (R Z4801 u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1451,Z6224,Z1451,Z1451⟩,⟨(R u109 Z2411 109),(R Z7508 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3422⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4925 u79 79),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2586 49),(R Z7640 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4010 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R Z5457 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1950,(R (R Z6862 u64 64) u104 104),Z1950,Z1950⟩,⟨Z2846,(R Z7809 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z194,(R Z4527 u106 106),Z194,Z194⟩,⟨Z1358,Z5807,Z1358,Z1358⟩,⟨Z2237,(R Z7313 u44 44),Z2237,Z2237⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z537,(R (R Z4821 u8 8) u72 72),Z537,Z537⟩,⟨(R u93 Z1489 93),Z6352,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2491 49),Z7528,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3500⟩,⟨⟨(R Z905 u20 20),Z4981,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1759 u106 106),(R Z6600 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2628,(R (R Z7686 u64 64) u88 88),Z2628,Z2628⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4046 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5521,Z1193,Z1193⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7060 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z291 78),(R Z4671 u106 106),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1396,Z6024,Z1396,Z1396⟩,⟨(R u45 Z2306 45),(R Z7362 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3299⟩,⟨⟨Z567,(R (R Z4843 u8 8) u72 72),Z567,Z567⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6416,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2516 113),(R (R Z7545 u64 64) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3570⟩,⟨⟨(R Z960 u20 20),(R Z5041 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1815,Z6664,Z1815,Z1815⟩,⟨Z2737,(R Z7715 u44 44),Z2737,Z2737⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4251 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),Z5607,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R Z7110 u88 88) u104 104),Z2083,Z2083⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4747 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1417 60),Z6136,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R Z7489 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨Z605,(R (R Z4867 u8 8) u72 72),Z605,Z605⟩,⟨(R u93 Z1581 93),(R Z6476 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z7580 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3632⟩,⟨⟨(R u84 Z1030 84),(R Z5246 u79 79),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1848,(R Z6756 u104 104),Z1848,Z1848⟩,⟨(R Z2782 u126 126),(R Z7743 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1111,(R Z5299 u79 79),Z1111,Z1111⟩,⟨Z1925,Z6845,Z1925,Z1925⟩,⟨Z2822,(R Z7778 u44 44),Z2822,Z2822⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4432,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1335,(R Z5734 u106 106),Z1335,Z1335⟩,⟨Z2217,(R Z7257 u104 104),Z2217,Z2217⟩,Z3051⟩,⟨⟨(R Z509 u106 106),(R (R (R Z4806 u8 8) u72 72) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1468 29),(R Z6248 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,Z7512,Z2435,Z2435⟩,Z3465⟩,⟨⟨(R u16 Z784 16),(R Z4933 u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6552,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R Z7653 u44 44) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4015 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1155,Z5469,Z1155,Z1155⟩,⟨Z1967,Z6876,Z1967,Z1967⟩,⟨Z2853,(R Z7824 u44 44),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z221 65),Z4552,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z5976,Z1369,Z1369⟩,⟨Z2277,Z7323,Z2277,Z2277⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z547,(R (R Z4827 u8 8) u72 72),Z547,Z547⟩,⟨(R u93 Z1495 93),Z6368,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),(R Z7532 u44 44),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3506⟩,⟨⟨(R u84 Z921 84),Z5002,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1763 u106 106),(R Z6616 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u84 Z2661 84),Z7694,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4095 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5531,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7084,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z300,Z4718,Z300,Z300⟩,⟨Z1403,Z6064,Z1403,Z1403⟩,⟨(R u109 Z2313 109),(R Z7375 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z573,(R (R Z4849 u8 8) u72 72),Z573,Z573⟩,⟨Z1553,Z6432,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z7549 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3579⟩,⟨⟨(R u84 Z970 84),(R Z5210 u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,⟨(R u62 Z2749 62),(R Z7722 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1292 93),Z5613,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2128 109),(R Z7147 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u60 Z3000 60)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4771 u8 8) u72 72) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z6156,Z1425,Z1425⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7493 u104 104),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3357⟩,⟨⟨(R Z612 u80 80),(R (R Z4872 u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1594 93),(R Z6488 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z7597 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5251 u79 79) u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1858,(R Z6771 u104 104),Z1858,Z1858⟩,⟨(R Z2786 u126 126),(R Z7748 u44 44),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3994 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z5432,Z1120,Z1120⟩,⟨Z1937,Z6850,Z1937,Z1937⟩,⟨(R u103 Z2830 103),(R (R Z7797 u44 44) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u84 Z175 84),Z4476,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1347,(R Z5768 u106 106),Z1347,Z1347⟩,⟨Z2222,(R (R Z7277 u44 44) u64 64),Z2222,Z2222⟩,(R u60 Z3067 60)⟩,⟨⟨Z522,(R (R Z4812 u8 8) u72 72),Z522,Z522⟩,⟨(R u29 Z1474 29),(R Z6264 u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2473,Z7516,Z2473,Z2473⟩,Z3472⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4961,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1712,(R Z6568 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R Z7664 u88 88) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1165,Z5477,Z1165,Z1165⟩,⟨(R Z1972 u104 104),Z6949,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2866 u64 64),Z7835,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4568,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1383,Z5992,Z1383,Z1383⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7340 u88 88),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z559 u79 79),(R (R Z4832 u8 8) u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1501 29),Z6384,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z7537,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3540⟩,⟨⟨(R u84 Z925 84),Z5008,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1788 u39 39),(R Z6632 u44 44),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u84 Z2673 84),Z7702,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4206 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1205,Z5550,Z1205,Z1205⟩,⟨Z2044,(R Z7088 u44 44),Z2044,Z2044⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z4738 u8 8) u72 72),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1408,Z6084,Z1408,Z1408⟩,⟨(R u109 Z2319 109),(R (R Z7382 u44 44) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3319⟩,⟨⟨(R u16 Z582 16),(R (R Z4854 u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1557 29),(R Z6448 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z7553,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨Z988,(R Z5223 u79 79),Z988,Z988⟩,⟨Z1830,Z6692,Z1830,Z1830⟩,⟨Z2763,Z7730,Z2763,Z2763⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4350,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5653,Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R Z7169 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u60 Z3009 60)⟩,⟨⟨Z479,(R (R (R Z4775 u8 8) u72 72) u79 79),Z479,Z479⟩,⟨(R Z1434 u20 20),Z6180,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2383 45),Z7499,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4885 u8 8) u72 72) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1628 u64 64),(R Z6504 u104 104),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),(R Z7607 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3647⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z5259 u79 79),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R Z1865 u104 104),Z6809,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2796,Z7757,Z2796,Z2796⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4002 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),Z5439,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1946,(R Z6858 u104 104),Z1946,Z1946⟩,⟨Z2840,(R (R (R Z7802 u44 44) u64 64) u104 104),Z2840,Z2840⟩⟩,⟨⟨Z182,Z4516,Z182,Z182⟩,⟨Z1354,Z5782,Z1354,Z1354⟩,⟨Z2229,Z7309,Z2229,Z2229⟩,(R u60 (R Z3076 u44 44) 60)⟩,⟨⟨Z533,(R (R Z4816 u8 8) u72 72),Z533,Z533⟩,⟨(R u93 Z1484 93),Z6280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7523 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3493⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4969,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z6584,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4032 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,Z5499,Z1187,Z1187⟩,⟨(R u103 Z2019 103),Z6953,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2877,(R Z7848 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4603,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1391,Z6008,Z1391,Z1391⟩,⟨(R u45 Z2298 45),Z7350,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3260⟩,⟨⟨(R Z563 u79 79),(R (R Z4838 u8 8) u72 72),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z6400 u64 64),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2512 113),(R Z7541 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3550⟩,⟨⟨Z936,(R Z5022 u106 106),Z936,Z936⟩,⟨(R u103 Z1797 103),(R Z6648 u44 44),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2708 113),(R Z7707 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4213 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5598,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R (R Z2053 u8 8) u39 39),Z7093,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,(R u62 Z2965 62)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4742 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1412,Z6108,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z7393,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3333⟩,⟨⟨Z595,(R (R (R Z4861 u8 8) u72 72) u106 106),Z595,Z595⟩,⟨(R u29 Z1567 29),(R (R Z6464 u88 88) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),Z7559,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3615⟩,⟨⟨(R u84 Z1023 84),(R Z5238 u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1839 u44 44),(R Z6705 u64 64),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2773,Z7735,Z2773,Z2773⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4370,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1318,Z5666,Z1318,Z1318⟩,⟨Z2161,Z7205,Z2161,Z2161⟩,Z3042⟩,⟨⟨(R Z484 u14 14),(R (R (R Z4780 u8 8) u72 72) u79 79),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u84 Z1444 84),Z6200,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2395 45),(R (R Z7504 u88 88) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3386⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4893 u8 8) u72 72),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),Z6520,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z7625,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨(R u93 Z1082 93),(R Z5267 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u104 104),(R Z6831 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2811 u39 39),(R Z7770 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3973 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1101,(R (R Z5292 u79 79) u106 106),Z1101,Z1101⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6840 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2819 103),(R (R Z7775 u64 64) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z150,Z4418,Z150,Z150⟩,⟨Z1329,Z5697,Z1329,Z1329⟩,⟨(R Z2211 u44 44),(R Z7240 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u78 Z497 78),(R (R Z4802 u8 8) u72 72),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u84 Z1453 84),Z6228,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7509 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3427⟩,⟨⟨(R u16 Z729 16),(R Z4927 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6540 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7644 u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4011 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z5463,Z1148,Z1148⟩,⟨Z1956,(R (R Z6868 u44 44) u64 64),Z1956,Z1956⟩,⟨Z2847,(R Z7810 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z195 1),Z4531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z5813,Z1359,Z1359⟩,⟨Z2241,Z7314,Z2241,Z2241⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z541,(R (R Z4822 u8 8) u72 72),Z541,Z541⟩,⟨(R u93 Z1490 93),(R Z6356 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2493 49),Z7529,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3501⟩,⟨⟨(R Z906 u20 20),Z4991,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1760 u106 106),(R (R Z6604 u44 44) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2636 60),(R Z7689 u104 104),(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4047 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5522,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z7066,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z292,Z4691,Z292,Z292⟩,⟨Z1400,(R Z6028 u64 64),Z1400,Z1400⟩,⟨(R u45 Z2308 45),Z7368,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3300⟩,⟨⟨Z568,(R (R Z4844 u8 8) u72 72),Z568,Z568⟩,⟨(R u93 Z1531 93),(R Z6420 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R Z7546 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R u84 Z967 84),Z5042,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z6668,Z1818,Z1818⟩,⟨Z2738,(R Z7716 u44 44),Z2738,Z2738⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4314,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1281 93),(R Z5610 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R (R Z7117 u64 64) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R u65 Z441 65),(R (R Z4750 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1419,(R Z6140 u104 104),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7490,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3352⟩,⟨⟨Z606,(R (R (R Z4869 u8 8) u72 72) u106 106),Z606,Z606⟩,⟨(R u93 Z1583 93),(R Z6480 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2550 113),(R Z7581 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3633⟩,⟨⟨(R u84 Z1031 84),(R Z5247 u79 79),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1852,(R Z6757 u44 44),Z1852,Z1852⟩,⟨Z2783,(R Z7744 u104 104),Z2783,Z2783⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3983 u8 8) u72 72) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1114,(R Z5302 u79 79),Z1114,Z1114⟩,⟨Z1927,Z6846,Z1927,Z1927⟩,⟨(R u103 Z2823 103),(R (R Z7781 u44 44) u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4442 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1336,(R Z5737 u106 106),Z1336,Z1336⟩,⟨Z2218,(R Z7267 u104 104),Z2218,Z2218⟩,(R u60 Z3054 60)⟩,⟨⟨Z512,(R (R Z4807 u8 8) u72 72),Z512,Z512⟩,⟨(R u29 Z1469 29),Z6252,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u16 Z2444 16),Z7513,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3469⟩,⟨⟨(R u16 Z787 16),Z4953,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6556,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R (R Z7660 u44 44) u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3696⟩⟩,⟨⟨⟨Z35,(R (R Z4016 u8 8) u72 72),Z35,Z35⟩,⟨Z1157,Z5472,Z1157,Z1157⟩,⟨Z1968,Z6930,Z1968,Z1968⟩,⟨Z2856,(R Z7825 u44 44),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z226 65),Z4554,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z5980,Z1370,Z1370⟩,⟨Z2286,(R Z7324 u104 104),Z2286,Z2286⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z548,(R (R Z4828 u8 8) u72 72),Z548,Z548⟩,⟨(R u93 Z1497 93),(R Z6372 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2505 49),Z7533,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨(R u84 Z922 84),Z5003,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1765,(R Z6620 u104 104),Z1765,Z1765⟩,⟨(R u84 Z2664 84),(R Z7696 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4099,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5532,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2029 103),Z7085,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2939 113)⟩,⟨⟨Z314,(R (R (R Z4734 u8 8) u72 72) u79 79),Z314,Z314⟩,⟨Z1404,Z6068,Z1404,Z1404⟩,⟨(R u109 Z2314 109),(R (R Z7376 u64 64) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R u16 Z576 16),(R (R Z4850 u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1554 29),Z6436,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,(R Z7550 u44 44),Z2522,Z2522⟩,Z3581⟩,⟨⟨(R u84 Z972 84),(R Z5211 u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1824,Z6681,Z1824,Z1824⟩,⟨Z2750,Z7724,Z2750,Z2750⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4330,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1293 93),Z5616,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u106 106),(R Z7148 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u60 Z3004 60)⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4772 u8 8) u72 72) u79 79),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1426 60),Z6164,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2357 109),(R Z7494 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩,⟨⟨(R Z614 u80 80),(R (R Z4875 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,(R (R Z6492 u64 64) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2554 113),(R Z7598 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z5252 u79 79),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1859,Z6777,Z1859,Z1859⟩,⟨Z2787,(R Z7749 u44 44),Z2787,Z2787⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3996 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,Z5433,Z1127,Z1127⟩,⟨Z1940,Z6853,Z1940,Z1940⟩,⟨(R u103 Z2832 103),(R (R Z7798 u44 44) u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z176,Z4492,Z176,Z176⟩,⟨Z1348,(R Z5769 u106 106),Z1348,Z1348⟩,⟨Z2223,Z7285,Z2223,Z2223⟩,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨Z528,(R (R Z4813 u8 8) u72 72),Z528,Z528⟩,⟨(R u29 Z1475 29),(R Z6268 u44 44),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2482 u104 104),Z7519,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3488⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4962,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z6572 u104 104),Z1723,Z1723⟩,⟨(R u113 Z2605 113),(R (R Z7665 u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4027 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5480,Z1167,Z1167⟩,⟨(R Z1974 u104 104),Z6950,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2867,Z7844,Z2867,Z2867⟩⟩,⟨⟨(R Z244 u77 77),Z4576,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1384,Z5996,Z1384,Z1384⟩,⟨(R Z2293 u124 124),(R Z7341 u88 88),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z560 u79 79),(R (R Z4833 u8 8) u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1502 29),Z6388,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R Z7538 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3545⟩,⟨⟨Z926,Z5011,Z926,Z926⟩,⟨Z1789,(R Z6636 u44 44),Z1789,Z1789⟩,⟨(R Z2675 u124 124),(R Z7704 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4210 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,Z5587,Z1210,Z1210⟩,⟨Z2047,Z7089,Z2047,Z2047⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R (R Z4739 u8 8) u72 72),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1409,Z6088,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z7383,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3320⟩,⟨⟨(R Z589 u44 44),(R (R Z4855 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u29 Z1564 29),(R Z6452 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z7554,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨(R u84 Z1017 84),(R Z5229 u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1831,Z6696,Z1831,Z1831⟩,⟨Z2764,(R Z7731 u64 64),Z2764,Z2764⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4351,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1309,(R Z5656 u106 106),Z1309,Z1309⟩,⟨(R Z2158 u44 44),(R Z7180 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3018⟩,⟨⟨(R Z480 u14 14),(R (R (R (R Z4777 u8 8) u72 72) u79 79) u106 106),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1440,Z6184,Z1440,Z1440⟩,⟨(R u45 Z2385 45),(R Z7501 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3382⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4888 u8 8) u72 72) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1639,(R Z6508 u44 44),Z1639,Z1639⟩,⟨(R u113 Z2558 113),(R Z7608 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3649⟩,⟨⟨(R u29 Z1044 29),(R (R Z5261 u79 79) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1866 u104 104),(R Z6810 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2808 u39 39),Z7761,(R Z2808 u39 39),(R Z2808 u39 39)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4006 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),Z5444,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1947,(R Z6859 u104 104),Z1947,Z1947⟩,⟨Z2841,(R Z7803 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u84 Z183 84),Z4518,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1355,Z5785,Z1355,Z1355⟩,⟨Z2231,Z7310,Z2231,Z2231⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨Z534,(R (R Z4817 u8 8) u72 72),Z534,Z534⟩,⟨(R u93 Z1485 93),Z6284,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7524 u44 44),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1737,Z6588,Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R Z7683 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4034 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1190,Z5505,Z1190,Z1190⟩,⟨(R u103 Z2021 103),Z6957,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7849,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u78 Z281 78),Z4606,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1392,Z6012,Z1392,Z1392⟩,⟨(R u45 Z2299 45),Z7351,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3261⟩,⟨⟨(R Z564 u79 79),(R (R Z4839 u8 8) u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6404 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2513 113),(R Z7542 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3563⟩,⟨⟨(R Z957 u20 20),Z5028,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),(R (R Z6652 u44 44) u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2720 113),(R Z7709 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4227 u79 79) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5599,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z7094 u64 64),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z406,(R (R (R Z4744 u8 8) u72 72) u106 106),Z406,Z406⟩,⟨Z1413,Z6120,Z1413,Z1413⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7395,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3335⟩,⟨⟨Z599,(R (R Z4862 u8 8) u72 72),Z599,Z599⟩,⟨(R u29 Z1568 29),(R (R Z6468 u44 44) u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R (R Z7570 u88 88) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3616⟩,⟨⟨(R u84 Z1024 84),(R (R Z5240 u79 79) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1844 u44 44),(R Z6708 u64 64),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2776,Z7738,Z2776,Z2776⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4374,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1321,Z5667,Z1321,Z1321⟩,⟨(R Z2162 u44 44),(R Z7207 u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3043⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1445,Z6212,Z1445,Z1445⟩,⟨(R u45 Z2398 45),(R (R Z7505 u44 44) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3390⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4894 u8 8) u72 72),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6524,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z7629 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3671⟩,⟨⟨(R u93 Z1083 93),(R Z5271 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),(R Z6832 u44 44),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2812 u39 39),(R Z7771 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29245 ok29245)
