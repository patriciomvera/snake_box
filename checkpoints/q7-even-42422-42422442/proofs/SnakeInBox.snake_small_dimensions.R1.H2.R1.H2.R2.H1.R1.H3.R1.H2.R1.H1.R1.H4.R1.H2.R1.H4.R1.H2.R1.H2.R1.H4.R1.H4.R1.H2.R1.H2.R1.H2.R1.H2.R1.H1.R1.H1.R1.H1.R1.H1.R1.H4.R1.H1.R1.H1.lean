import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s33963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 129757942218856) (lf 57349)) (node (lf 10551960982613777399830) (lf 7896125281440327368728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744825) (lf 137997836648456) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 1062977065811017832) (lf 16577847527) (lf 16577847527))) (node (node (lf 1188989885655097350) (lf 1008895937198424092) (lf 134154915053616) (lf 1188989885655097350)) (node (lf 8633859947400709554314) (lf 774706002963824670) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 698140415546802196) (lf 1679437) (lf 1679437)) (node (lf 62129722695761) (lf 1153030365385375752) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745239183) (lf 13691805772) (lf 140750776565830) (lf 11745239183)) (node (lf 64324987297813) (lf 109962706092076) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 747687708499165220) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303352131776) (lf 14496727060) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118208171548823) (lf 1080962876280012852) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 131953475846196) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826975) (lf 138001057972280) (lf 1826975) (lf 1826975)) (node (lf 3522869) (lf 108862657576996) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1335443) (lf 3539325) (lf 828752495953510436) (lf 1335443)) (node (lf 1351717) (lf 7895918118056491204636) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 698139315498287116) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080992019110461640) (lf 7305577260705321746440) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1138699) (lf 10603749406) (lf 1098979471933341752) (lf 1138699)) (node (lf 130304812884133) (lf 819741999237611550) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062970472097464460) (lf 16845553686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 1153051256106614792) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 774702708455473176) (lf 1071986461069115472) (lf 1204243)) (node (lf 9002857884217955877012) (lf 7379508373079091216430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778333) (lf 1130534359360454692) (lf 778333) (lf 778333)) (node (lf 3260681) (lf 1098959680724041748) (lf 3260681) (lf 3260681))) (node (node (lf 7896026205551422750854) (lf 112159850397772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 123157516910646) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 127553751547972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 12348489776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 13087408212) (lf 1108004266729979942) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 95667980976156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503909063) (lf 118757658820620) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873069) (lf 129751499767816) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 112710479093899) (lf 918829992434565166) (lf 8781713129760258621496) (lf 112710479093899)) (node (lf 61026049777679) (lf 8855355976573503766558) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 1130534358420930582) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443539636) (lf 828739301813977100) (lf 16443539636) (lf 16443539636))) (node (node (lf 46731190509573) (lf 783713206245113886) (lf 8781713156148537688168) (lf 46731190509573)) (node (lf 105015777091751) (lf 8265060175009817395246) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 138003206160422) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 127553416003606) (lf 3391773) (lf 3391773))) (node (node (lf 119307280490633) (lf 7895918115857467949080) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 8855355999663247949896) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 1062958374113345606) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 134152767569976) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 17180426288) (lf 9597689991)) (node (lf 12416491657) (lf 8855355975473992138780) (lf 12416491657) (lf 12416491657)) (node (lf 119310502125705) (lf 85221681004558) (lf 119310502125705) (lf 119310502125705)) (node (lf 1648379043718676526) (lf 1098953083654111240) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 7527046286980976582788) (lf 105558753935395) (lf 134148203872324) (lf 7527046286980976582788)) (node (lf 1369155863667154988) (lf 810742496564248620) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12544308438262509764628) (lf 2056272) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 206716105818216) (lf 135249460641806) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1237015) (lf 11543904300) (lf 1237015) (lf 1237015)) (node (lf 31339772813337) (lf 7896071253637961613364) (lf 31339772813337) (lf 31339772813337)) (node (lf 761933) (lf 138001997414448) (lf 761933) (lf 761933)) (node (lf 3227943) (lf 828744799372115990) (lf 3227943) (lf 3227943))) (node (node (lf 1269899) (lf 7084360455804573614104) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 14362001492) (lf 4228309023) (lf 4228309023)) (node (lf 1099008067021611172) (lf 130852286480464) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3375457) (lf 130855172161606) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 17181769832) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 1080947480969510936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 138003205914632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1130537662458789992) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 10469531676) (lf 1071984262045827120) (lf 110510650499207)) (node (lf 59926403964941) (lf 6715398556030482104350) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192107241) (lf 1098953083654373384) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96217938911367) (lf 1335380) (lf 140751985492038) (lf 96217938911367)) (node (lf 99517816152213) (lf 8855355984270085161004) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 828752501791981604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139))) (node (node (lf 100615985488019) (lf 918834389206007862) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 105565330604086) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 1130533261190987832) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 134151425392676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 107212853870620) (lf 91264834207782) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 6715389547731715719196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 16845471756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 675614715459846152) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 118759604486200) (lf 13624254603)) (node (lf 1062952877763674276) (lf 7379562407478526738462) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681615) (lf 137998776008726) (lf 16040681615) (lf 16040681615)) (node (lf 9224480056519836713138) (lf 9395798028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 83572548075544) (lf 1108016358136594512) (lf 10134659219)) (node (lf 31339772698647) (lf 7084369475098456277038) (lf 31339772698647) (lf 31339772698647)) (node (lf 778315) (lf 1130538757407031332) (lf 778315) (lf 778315)) (node (lf 3244301) (lf 1062930883168305172) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301641) (lf 1179732) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466523) (lf 7896125303430559924288) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 138004682096708) (lf 1876163) (lf 1876163)) (node (lf 3342661) (lf 1769520) (lf 3342661) (lf 3342661)))) (node (node (node (lf 738671712145571973) (lf 131951059927107) (lf 101160438923312) (lf 738671712145571973)) (node (lf 11745419399) (lf 819740899725983772) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 1071941932861472780) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 17180983304) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95118293082253) (lf 13087653934) (lf 1153052358839484472) (lf 95118293082253)) (node (lf 855780147877691534) (lf 10603888670) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 16845668388) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 118756651696140) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 99516071190675) (lf 86871082958878) (lf 9003083094431732973676) (lf 99516071190675)) (node (lf 135802102669463) (lf 1080959575597416494) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728667) (lf 1130533259983028262) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 135249997512726) (lf 3522845) (lf 3522845))) (node (node (lf 972861642219094152) (lf 7527046284777389129752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499741) (lf 123158724870216) (lf 499741) (lf 499741)) (node (lf 7047258149) (lf 1098987171132375110) (lf 7047258149) (lf 7047258149)) (node (lf 3424597) (lf 655428) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 10201096216) (lf 1062958370958917680) (lf 10134610055)) (node (lf 101166211170440) (lf 1080949679992766492) (lf 101166211170440) (lf 101166211170440)) (node (lf 118760746303624) (lf 891797947900542990) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192058031) (lf 74772159954952) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215988393071165446) (lf 13087801408) (lf 129756868476996) (lf 1215988393071165446)) (node (lf 12282405043) (lf 7084369473998944649260) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 16846225512) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 9076545759876487626766) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 900815592649981998) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655833) (lf 900818887158333492) (lf 3825655833) (lf 3825655833)) (node (lf 15101304989) (lf 127553751547952) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 891795194960723990) (lf 3457325) (lf 3457325))) (node (node (lf 10478164998020038606860) (lf 7084369463003828371480) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 123159664394326) (lf 12953575583) (lf 12953575583)) (node (lf 7047274567) (lf 135250333057104) (lf 7047274567) (lf 7047274567)) (node (lf 3514795) (lf 15570108496) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 135255903092846) (lf 1335429)) (node (lf 303139) (lf 8855446045267516456984) (lf 303139) (lf 303139)) (node (lf 565315) (lf 1130533257969762312) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 1099009161364930670) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110510650499205) (lf 810737553727979550) (lf 1099009158747635760) (lf 110510650499205)) (node (lf 59926672416781) (lf 8855220868584682405918) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 137998641954836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507124990184) (lf 1062968268442927112) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 6420178585566483398790) (lf 14362001475) (lf 130856380121168) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 1080958476085788716) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509721) (lf 1130512369127571492) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 747678907372978196) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532423) (lf 918839886764146752) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 8265060179407863906358) (lf 417835) (lf 417835)) (node (lf 141302345474265) (lf 1130538758749208632) (lf 141302345474265) (lf 141302345474265)) (node (lf 3350935) (lf 11140628518) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 98966986424372) (lf 9002839861568947552294) (lf 1409392645)) (node (lf 12148056197) (lf 8264916049926136627228) (lf 12148056197) (lf 12148056197)) (node (lf 12027664485213765386246) (lf 85221546786828) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941613) (lf 90169080578056) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 918841537910636588) (lf 1107986671322398776) (lf 1155085)) (node (lf 1062952877763625100) (lf 8265006123018195828766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122059348295822) (lf 891797948437413910) (lf 122059348295822) (lf 122059348295822)) (node (lf 958517) (lf 129751768203276) (lf 958517) (lf 958517))) (node (node (lf 14161207443) (lf 810733704497758236) (lf 1099005866923688040) (lf 14161207443)) (node (lf 65424633258007) (lf 8264961095818015064110) (lf 65424633258007) (lf 65424633258007)) (node (lf 12765570287955020955674) (lf 1130504672680280102) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391763) (lf 8781713109969049321492) (lf 3391763) (lf 3391763))) (node (node (lf 1261038683667218440) (lf 16107307120) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2056347) (lf 1008911876090396736) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 138005219033156) (lf 1892547) (lf 1892547)) (node (lf 3293511) (lf 16375513136) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 1597584) (lf 140749836845104) (lf 2617319431)) (node (lf 127005875364007) (lf 864776895999770652) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1107970729880502284) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855504637150434525356) (lf 8560036922513145774088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 112710479093893) (lf 1080962877555081268) (lf 118760543928388) (lf 112710479093893)) (node (lf 1071961176664227982) (lf 131951999451166) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 2056240) (lf 16309182611) (lf 16309182611)) (node (lf 135805928128694) (lf 6124994650483552600078) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99516071190661) (lf 783720902826508332) (lf 99516071190661) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 8855446057362144362542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1107976778201088038) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 6789149499130388987926) (lf 3522847) (lf 3522847))) (node (node (lf 972878684850651272) (lf 7084333434206809341976) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 1080976068271833164) (lf 12685058221) (lf 12685058221)) (node (lf 7852564517) (lf 140750777180230) (lf 7852564517) (lf 7852564517)) (node (lf 3359063) (lf 15972810820) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 783715955829489692) (lf 14496170032) (lf 13355901063)) (node (lf 127555698196616) (lf 117658213859356) (lf 127555698196616) (lf 127555698196616)) (node (lf 1663051) (lf 138003205963790) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796782) (lf 1098953083654275080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 87420906365067) (lf 109956800512067) (lf 1062977062656868420) (lf 87420906365067)) (node (lf 16308953267) (lf 7527136367765052981292) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 15973179502) (lf 119311441748167) (lf 119311441748167)) (node (lf 208914994659388) (lf 1071934784022380558) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84023517546408279848181778) (lf 1008901983707070510) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4362543129) (lf 8855355988668131672116) (lf 4362543129) (lf 4362543129)) (node (lf 6510338135) (lf 134150821412912) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 1098960780235767830) (lf 3211569) (lf 3211569))) (node (node (lf 846763051944411276) (lf 7527136356769936703512) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864796144030826654) (lf 1130485978969063432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7449927719) (lf 127557845606504) (lf 7449927719) (lf 7449927719)) (node (lf 3178857) (lf 16509747280) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 17181884534) (lf 1335431)) (node (lf 1351843) (lf 6420178592157042720796) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 1130538755527983112) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 140754334679156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110511187435657) (lf 918821190502998046) (lf 140753998102576) (lf 110511187435657)) (node (lf 95119232770189) (lf 7896017198347805163550) (lf 95119232770189) (lf 95119232770189)) (node (lf 129757137707210) (lf 1044920335634071572) (lf 129757137707210) (lf 129757137707210)) (node (lf 1990771) (lf 8781695088973470040072) (lf 1990771) (lf 1990771))) (node (node (lf 79724123619464) (lf 16107462768) (lf 1062977062656868432) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159866687640) (lf 1130531060825522212) (lf 123159866687640) (lf 123159866687640)) (node (lf 3547567) (lf 9002839851673342902292) (lf 3547567) (lf 3547567))) (node (node (lf 7895918115861830975622) (lf 12886081600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 1080963973643927606) (lf 1548459) (lf 1548459)) (node (lf 140752589652184) (lf 10402529348) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506497) (lf 129753513033766) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630683653) (lf 112159850332195) (lf 1044926379994939430) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 7084333436405832597532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430052551) (lf 85221546950668) (lf 14430052551) (lf 14430052551)) (node (lf 62129722466349) (lf 108860778528776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321394720907) (lf 13087637548) (lf 140751985377336) (lf 86321394720907)) (node (lf 61026184060967) (lf 109961766567966) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770662473870) (lf 1044920335768289302) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 134706416615604) (lf 972867688861040652) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190509587) (lf 85771571331100) (lf 140753327816812) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 8265006131814288850990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1130512369261789222) (lf 2056413) (lf 2056413)) (node (lf 3408153) (lf 10066722838) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 8264843990133075312664) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575917) (lf 117660629778496) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 138001997496390) (lf 1925283) (lf 1925283)) (node (lf 3440973) (lf 12348686392) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764852231) (lf 810737553325326360) (lf 127550328700976) (lf 4764852231)) (node (lf 15637733541) (lf 7527172387765978988572) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 10403037198) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 118756382998536) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 12215148598) (lf 140750776483908) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 95669054717996) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544200348022960848916) (lf 13288824902) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986913385) (lf 9529851918) (lf 7986913385) (lf 7986913385))) (node (node (lf 810733705035423890) (lf 900814493138354220) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 138001057775664) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 891795194289455126) (lf 3260709) (lf 3260709))) (node (node (lf 221203) (lf 8264925054926368129048) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 8855446073854818779212) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 127553751547984) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 13288210502) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188963496369373188) (lf 900827138327379996) (lf 134148203872304) (lf 1188963496369373188)) (node (lf 11611234443) (lf 6420241643651337650206) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130534357884059662) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946225) (lf 972886380290555912) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 96216999387271) (lf 112163272949836) (lf 1062958370958999622) (lf 96216999387271)) (node (lf 64324987412517) (lf 105564659515436) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 16510050422) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248944352) (lf 91269397528596) (lf 17248944352) (lf 17248944352))) (node (node (lf 100615582834835) (lf 864790094165835828) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 12080283700) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 138001057873976) (lf 1843423) (lf 1843423)) (node (lf 3375413) (lf 9076897045045469675542) (lf 3375413) (lf 3375413))) (node (node (lf 8117414155484147122316) (lf 105563317338136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 85221278351368) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 138004682965102) (lf 16040927463) (lf 16040927463)) (node (lf 3342697) (lf 15973679214) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 130857453863016) (lf 90117)) (node (lf 10551960982613777399822) (lf 112160387203096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197728441) (lf 1130512367248523272) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1130533264412213352) (lf 16040911047) (lf 16040911047))) (node (node (lf 1188989885655097348) (lf 1080953531236483100) (lf 135254426697776) (lf 1188989885655097348)) (node (lf 1417261) (lf 7895981169550786134046) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 10403086356) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722695729) (lf 118756383260680) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 96217938911371) (lf 123158389325908) (lf 1044953874094161990) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 918828887621337132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1130494776941264932) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303352131776) (lf 127553281785876) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615582834823) (lf 12080775220) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416622745) (lf 7527136373262611120182) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 118759605100600) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 11006509092) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1062968270321975332) (lf 1597587)) (node (lf 10773348927599370608674) (lf 8855148809891132719132) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412128261) (lf 1130484879725854732) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925227) (lf 666607517010395144) (lf 1925227) (lf 1925227))) (node (node (lf 1006739467) (lf 13087522846) (lf 1107986671322300472) (lf 1006739467)) (node (lf 130303739076749) (lf 8264961087021922041886) (lf 130303739076749) (lf 130303739076749)) (node (lf 129757137707148) (lf 738675561106538518) (lf 129757137707148) (lf 129757137707148)) (node (lf 16577880275) (lf 1153056753664835592) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 783709907710230552) (lf 1099008059235991632) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7896017207143898185774) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 761939) (lf 1098968479434702884) (lf 761939) (lf 761939)) (node (lf 3293449) (lf 1107966880113000468) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 1080976070419546188) (lf 1253401) (lf 1253401)) (node (lf 1564827) (lf 131953610063926) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 129752774836292) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 557104) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000375941) (lf 123158389719136) (lf 140751985229862) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 7527082315773431414812) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14430036103) (lf 1044920335097200652) (lf 14430036103) (lf 14430036103)) (node (lf 130307900154029) (lf 130851011411976) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321394720901) (lf 918841538044854318) (lf 9003074058645175894072) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 112160789856286) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513271052884082760) (lf 1130537656955863062) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 2023543) (lf 828739302619283468) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 810734804009386014) (lf 1153051262549065832) (lf 46732801187861)) (node (lf 135802505339063) (lf 112161863598126) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 129752439291926) (lf 3440925) (lf 3440925))) (node (node (lf 119309428007061) (lf 8855148807692109463576) (lf 119309428007061) (lf 119309428007061)) (node (lf 499765) (lf 112163608428616) (lf 499765) (lf 499765)) (node (lf 7315726437) (lf 1130533262130511942) (lf 7315726437) (lf 7315726437)) (node (lf 3293521) (lf 135252279214136) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10134560903) (lf 1080953530968047640) (lf 108857020432432) (lf 10134560903)) (node (lf 15637880997) (lf 112160655638556) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147913) (lf 828747553117241358) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194347) (lf 140746615554056) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 12885426211) (lf 135247849717828) (lf 1171471)) (node (lf 1466419) (lf 8264952087519248678956) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1769627) (lf 1761367) (lf 1761367)) (node (lf 206716105818168) (lf 17181032462) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 17044108140551) (lf 810743600102408238) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655861) (lf 8265006135112823734324) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 10402529328) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 828744800177422358) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 7896017195049270280216) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1080987063388209236) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 138004682096720) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 135253218738246) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 134156257230956) (lf 1106053)) (node (lf 999903581552459926) (lf 10201235480) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 1044920334828765192) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 1130538761970434152) (lf 15503777959) (lf 15503777959))) (node (node (lf 10268778631) (lf 13087506460) (lf 140753058463792) (lf 10268778631)) (node (lf 33538393350181) (lf 7084333437505344225310) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551661581) (lf 1130494775867523092) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363565) (lf 1107960283043332104) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671480967) (lf 688195) (lf 8707908146763358076998) (lf 10671480967)) (node (lf 134702322573477) (lf 112161729380396) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 1130504672546062372) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3219847) (lf 135249863294996) (lf 3219847) (lf 3219847))) (node (node (lf 118208171532435) (lf 100065222492214) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 109963377180726) (lf 499763) (lf 499763)) (node (lf 193520556818512) (lf 1071957876786708536) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391803) (lf 135250937036836) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 86871082819614) (lf 1107976775717486630) (lf 1409359877)) (node (lf 12148121765) (lf 7084324429206577840156) (lf 12148121765) (lf 12148121765)) (node (lf 97926681115943859833552900) (lf 738675560435449868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726059) (lf 7305586267904576503816) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 819749701120606252) (lf 1062950674377605176) (lf 11476787339)) (node (lf 1062944631225090188) (lf 7527136360068471586846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966907023) (lf 1130504671606538262) (lf 14966907023) (lf 14966907023)) (node (lf 2007157) (lf 9395896332) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 10201727000) (lf 1108019656671526992) (lf 12013707411)) (node (lf 65424767508519) (lf 7379517380278345973806) (lf 65424767508519) (lf 65424767508519)) (node (lf 778267) (lf 140748495478820) (lf 778267) (lf 778267)) (node (lf 3162383) (lf 1098959680724140052) (lf 3162383) (lf 3162383))) (node (node (lf 31337759285257) (lf 1080981567977685078) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 8265060184905422045248) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 134150821412932) (lf 1876131) (lf 1876131)) (node (lf 3162439) (lf 15570108464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 131954482741360) (lf 1062950674377408560) (lf 1105927)) (node (lf 15503581351) (lf 8264961085922410414108) (lf 15503581351) (lf 15503581351)) (node (lf 57729259987013) (lf 1130534357749841932) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 7305649318299359805448) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112710479126669) (lf 819754099167117364) (lf 1153055657374416952) (lf 112710479126669)) (node (lf 1071961176664260774) (lf 8265105202209998159902) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 11141341222) (lf 5839167571) (lf 5839167571)) (node (lf 135805189939383) (lf 1062968268711362572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516339626131) (lf 1008893187614048286) (lf 1153056760509939822) (lf 99516339626131)) (node (lf 100617327796375) (lf 11677630510) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056395) (lf 1071947981182058534) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 17181098006) (lf 3359007) (lf 3359007))) (node (node (lf 972878684850667668) (lf 7895981166252251250712) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 131954818023496) (lf 12953559221) (lf 12953559221)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3473749) (lf 1769540) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 1071965570347876400) (lf 11208351879)) (node (lf 127555698213028) (lf 10469670940) (lf 127555698213028) (lf 127555698213028)) (node (lf 127556839325832) (lf 85221681266702) (lf 127556839325832) (lf 127556839325832)) (node (lf 16175194287) (lf 118756383162376) (lf 16175194287) (lf 16175194287))) (node (node (lf 1215997189164187654) (lf 918844280247222307) (lf 130856380121156) (lf 1215997189164187654)) (node (lf 12148170899) (lf 819749695819005996) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672326) (lf 15838576667) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056427) (lf 78070694674446) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327059) (lf 918829991159496750) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832738461) (lf 138004279394352) (lf 14832738461) (lf 14832738461)) (node (lf 3359023) (lf 118757322784790) (lf 3359023) (lf 3359023))) (node (node (lf 85837127663780156267462668) (lf 7896026202248525037592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 131955757547606) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 138005219033168) (lf 7047274535) (lf 7047274535)) (node (lf 3539297) (lf 15838576720) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 17181818990) (lf 1597573)) (node (lf 319523) (lf 123155503644696) (lf 319523) (lf 319523)) (node (lf 581699) (lf 1071941932593037320) (lf 581699) (lf 581699)) (node (lf 132506789404873) (lf 1108016360619688046) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10268778629) (lf 819744752982736926) (lf 1108016358136594480) (lf 10268778629)) (node (lf 59926403915789) (lf 95668115193886) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 891797948303196180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140753663541484) (lf 1071975467697684488) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724190736521) (lf 14362894422) (lf 134154915053648) (lf 79724190736521)) (node (lf 134702591025301) (lf 11543412780) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441666201) (lf 118758262923300) (lf 119311441666201) (lf 119311441666201)) (node (lf 3416479) (lf 81368424251412) (lf 3416479) (lf 3416479))) (node (node (lf 118209782210711) (lf 105562780631104) (lf 118209782210711) (lf 118209782210711)) (node (lf 11584834534455200006170) (lf 112162400469046) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 123709958095064) (lf 140754334187576) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375425) (lf 108862791794726) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 100066498052150) (lf 1153022670817132582) (lf 2483134469)) (node (lf 15369412773) (lf 8855211860285916020764) (lf 15369412773) (lf 15369412773)) (node (lf 12027736542807803314182) (lf 137998104920076) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194661) (lf 9127198728) (lf 7584194661) (lf 7584194661))) (node (node (lf 24740957888523) (lf 1080958476085649452) (lf 1044953873154637880) (lf 24740957888523)) (node (lf 1433647) (lf 8855301933377975222302) (lf 1433647) (lf 1433647)) (node (lf 130855441318030) (lf 1130512368188047382) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852433461) (lf 134149814779916) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161436819) (lf 864776900026302492) (lf 1108013066178445416) (lf 14161436819)) (node (lf 65424633159703) (lf 100067235512366) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827037) (lf 91269867536422) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 9003074038853966594068) (lf 3277077) (lf 3277077))) (node (node (lf 1261038683667202056) (lf 7084252369413516525592) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9224227824150015983770) (lf 1080969471202066496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 17181139012) (lf 1892515) (lf 1892515)) (node (lf 3342663) (lf 16509747248) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 734172511369134104) (lf 108856349327408) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 8265006121918684200988) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1130538755796418572) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218401956012) (lf 74771354484744) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112711552835717) (lf 12080930868) (lf 1062958370958917700) (lf 112711552835717)) (node (lf 35737416622125) (lf 7084333445201925619756) (lf 35737416622125) (lf 35737416622125)) (node (lf 1089988771729391762) (lf 16845832248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 6789077437138304417806) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626117) (lf 810742500590780460) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 123156980039726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1130538757541249062) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 7305658333195195957270) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 7527055291976643887128) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 13690896460) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 140754334302278) (lf 6778560549) (lf 6778560549)) (node (lf 3408215) (lf 16375513156) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13356032135) (lf 878297595318222876) (lf 127550328799280) (lf 13356032135)) (node (lf 1400875) (lf 8855446047466539712540) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 1044920335231418382) (lf 7181279307) (lf 7181279307)) (node (lf 1974385) (lf 1107960283043233800) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 1080973872671359048) (lf 1071984262045827140) (lf 96216999387275)) (node (lf 16308920467) (lf 7896071249239915102252) (lf 16308920467) (lf 16308920467)) (node (lf 135804250415315) (lf 16846274670) (lf 135804250415315) (lf 135804250415315)) (node (lf 208914457788476) (lf 140751985033230) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 84023517546404981246148614) (lf 1080959577745129518) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 112162266251316) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 138005084799024) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 140747555340310) (lf 3244337) (lf 3244337))) (node (node (lf 990878240020267148) (lf 864774696976515096) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 10402988040) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 138004280311912) (lf 7986798663) (lf 7986798663)) (node (lf 3211625) (lf 2097232) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 118758262046756) (lf 1597575)) (node (lf 1368227) (lf 7084261378811794538524) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 140747891343368) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 140754334695542) (lf 16175145189) (lf 16175145189))) (node (node (lf 13490069641) (lf 89620801552414) (lf 101160439021624) (lf 13490069641)) (node (lf 130303739125925) (lf 8855247890182446678046) (lf 130303739125925) (lf 130303739125925)) (node (lf 120960038027404) (lf 1071941933398343700) (lf 120960038027404) (lf 120960038027404)) (node (lf 7852679219) (lf 9076842994153359736840) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731948684) (lf 16107044931) (lf 1071984262045827152) (lf 9731948684)) (node (lf 9002857885867424759972) (lf 8855446056262632734764) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374549144) (lf 1062939682415673380) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178761) (lf 891794094777991188) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551489900690) (lf 918844284810657864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 12214501430) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 16844980292) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 130853024677926) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 112161125957708) (lf 118758396526630) (lf 4630814725)) (node (lf 1368103) (lf 783712102706954268) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 891797947766325260) (lf 15503794375) (lf 15503794375)) (node (lf 7315497005) (lf 9127460872) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743115) (lf 810743601377476654) (lf 9003056044246666379320) (lf 95117487743115)) (node (lf 61026184060943) (lf 918821191039942686) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395977) (lf 1130531059885998102) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654324) (lf 9002749775282748817420) (lf 16443654324) (lf 16443654324))) (node (node (lf 29139004497941) (lf 1080949682140479516) (lf 1108016364713328750) (lf 29139004497941)) (node (lf 101717107957927) (lf 105564793733166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 91269867634726) (lf 1810587) (lf 1810587)) (node (lf 3424537) (lf 101165136543766) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 85772107743256) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 123158187999296) (lf 4362575901) (lf 4362575901)) (node (lf 1990851) (lf 138003206422598) (lf 1990851) (lf 1990851)) (node (lf 3457357) (lf 14497022008) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 900809545872900120) (lf 129749620391984) (lf 2617434119)) (node (lf 12416508041) (lf 109961632350236) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 16845488142) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648379043718709350) (lf 1044909887320358920) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 7527046280383705464964) (lf 12214362166) (lf 14496170052) (lf 7527046280383705464964)) (node (lf 1369129474381430828) (lf 7084360466799689891884) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509879316) (lf 16845946950) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913337) (lf 9530015758) (lf 7986913337) (lf 7986913337))) (node (node (lf 810731505810817156) (lf 918828891647868972) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 10402431024) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 1062931982679670806) (lf 3309861) (lf 3309861))) (node (node (lf 1286299) (lf 8855220865286147522584) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 123158993305676) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 138004279394384) (lf 16443613413) (lf 16443613413)) (node (lf 3440987) (lf 14497136710) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205143286557491204) (lf 918841536836894748) (lf 135247849717808) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 6715389548831227346974) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 1098963530759962638) (lf 1925323) (lf 1925323)) (node (lf 62129856913489) (lf 8707754990291166740488) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731956871) (lf 1080976073842098252) (lf 1071965570347958342) (lf 9731956871)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 16846340214) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248944320) (lf 9932505108) (lf 17248944320) (lf 17248944320))) (node (node (lf 118207768879251) (lf 918833289694380084) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 8265105214304626065460) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321375) (lf 891813891691561016) (lf 15101321375) (lf 15101321375)) (node (lf 3391797) (lf 11006246948) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 900803493995544600) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 137997836484616) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 138005085618292) (lf 16577798375) (lf 16577798375)) (node (lf 3195245) (lf 16376332404) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 134155988795496) (lf 90119)) (node (lf 86441664369572064459407374) (lf 963853888913047576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 85221278613512) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 1071984265065775208) (lf 16040911015) (lf 16040911015))) (node (node (lf 84122371432583) (lf 1080971123422527516) (lf 17181638704) (lf 84122371432583)) (node (lf 26941055131685) (lf 8855211861385427648542) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 738675560972320788) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722499121) (lf 1062924286098538504) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671480971) (lf 131948912214083) (lf 1062968272603676742) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 7896125292435443646508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 90170355744804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162371) (lf 129752305074196) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879239) (lf 864791193677463606) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526425) (lf 864791189650931766) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457348688) (lf 138003206307896) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424567) (lf 127554355527716) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 89620399390744) (lf 1153055656032239652) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 86871887822876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926090784102505085681668) (lf 698140415009931276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449976939) (lf 8559955857719852957704) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 783720904101576748) (lf 140749836943416) (lf 9597722763)) (node (lf 130304812884109) (lf 8855256897381701435422) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681671) (lf 747682760361295894) (lf 16040681671) (lf 16040681671)) (node (lf 16577880243) (lf 90169349013516) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 810731505474502680) (lf 140753326932048) (lf 3422724115)) (node (lf 1499191) (lf 8264952088618760306734) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 1130537657895387172) (lf 761883) (lf 761883)) (node (lf 3326217) (lf 891794095449096212) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 13691387980) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056383) (lf 109964048269376) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 138004547862596) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 13288128560) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074117765) (lf 131951059927075) (lf 8707908129171172032550) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 8264952078723155656732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 1062934733606715404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057823949) (lf 134149546344456) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95117487743109) (lf 1080971124630487086) (lf 1153051259327840312) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 963857187447930910) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513271053890756684) (lf 1130538756467507222) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7986667575) (lf 8707691942095406694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 864777999537930270) (lf 1153055660595642472) (lf 83418980840614172431630340)) (node (lf 101717107859607) (lf 963865983540953134) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1130531060959739942) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 130851950936086) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007049) (lf 86871619387416) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094009373) (lf 13422461000) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1071965573368102982) (lf 7852597349) (lf 7852597349)) (node (lf 3375445) (lf 17181376568) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 10200834072) (lf 118760543928368) (lf 11208302727)) (node (lf 15637717129) (lf 963856087936303132) (lf 15637717129) (lf 15637717129)) (node (lf 128107668906121) (lf 1130504671069667342) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192090799) (lf 7305739390291907379208) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750411) (lf 12886237248) (lf 17180524612) (lf 25840603750411)) (node (lf 3691421747) (lf 8855247897879028072492) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 2056408) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105719864) (lf 6789149494732342476814) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 30238650343447) (lf 819750799357165614) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 761885) (lf 16844980272) (lf 761885) (lf 761885)) (node (lf 3326247) (lf 9076626829067826954262) (lf 3326247) (lf 3326247))) (node (node (lf 10478164980977407000588) (lf 8264952076524132401176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575607) (lf 15033172052) (lf 12953575607) (lf 12953575607)) (node (lf 7449944167) (lf 134150821412944) (lf 7449944167) (lf 7449944167)) (node (lf 3440993) (lf 17181491270) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 135255768875116) (lf 1138821)) (node (lf 999903581552459918) (lf 8855401009271242670104) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 1130531058946473992) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 1071986464089030764) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432581) (lf 774708756708950046) (lf 1099008059235991600) (lf 84122371432581)) (node (lf 26941055082509) (lf 783713202218582046) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1130504671472320532) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 141303419363561) (lf 140746615816200) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222791) (lf 1597524) (lf 127557845188688) (lf 11745222791)) (node (lf 103916265447589) (lf 963864884029325356) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 90170355908644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 17181081620) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 1008906381753581622) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 918834385179476022) (lf 499739) (lf 499739)) (node (lf 193520556802128) (lf 1130534360702631992) (lf 193520556802128) (lf 193520556802128)) (node (lf 3440955) (lf 17181212708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 94568939913260) (lf 828753595465138214) (lf 2483101701)) (node (lf 11611185285) (lf 7527046286976412385308) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 675614716265152520) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 900814494413422636) (lf 1071957873766563896) (lf 13624270987)) (node (lf 1062952877763674252) (lf 864777995511398430) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040648847) (lf 85222218039318) (lf 16040648847) (lf 16040648847)) (node (lf 7852679253) (lf 14496661516) (lf 7852679253) (lf 7852679253))) (node (node (lf 14161191059) (lf 774704907478728732) (lf 140753863868496) (lf 14161191059)) (node (lf 65424767508503) (lf 819750795330633774) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 91269867372582) (lf 680011) (lf 680011)) (node (lf 3211535) (lf 1107966880113098772) (lf 3211535) (lf 3211535))) (node (node (lf 1261038683667218452) (lf 14362476630) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1400987) (lf 112163071557696) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 138005084799044) (lf 1925351) (lf 1925351)) (node (lf 3211591) (lf 15838576688) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 1335440) (lf 1098979471933243440) (lf 1006706695)) (node (lf 12282290311) (lf 100066027552796) (lf 12282290311) (lf 12282290311)) (node (lf 40136939708425) (lf 1098963530625744908) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 7305658325498614562824) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112711552868493) (lf 900818892459933748) (lf 1153056756886061112) (lf 112711552868493)) (node (lf 1071952929991475342) (lf 117658348077086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 16845684774) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 1153055654421626892) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86321931657349) (lf 1080950781652107294) (lf 1153056760912593012) (lf 86321931657349)) (node (lf 105015642742935) (lf 8265105211006091182126) (lf 105015642742935) (lf 105015642742935)) (node (lf 1663131) (lf 1098969578946330662) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 6789140491931134230550) (lf 3408159) (lf 3408159))) (node (node (lf 7969822186296669536392) (lf 8264916047727113371672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 963882476215369804) (lf 12953559213) (lf 12953559213)) (node (lf 7315693605) (lf 1107994370387132486) (lf 7315693605) (lf 7315693605)) (node (lf 3490133) (lf 15570108484) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355835527) (lf 711654507528044572) (lf 1098987168514752560) (lf 13355835527)) (node (lf 127554490237064) (lf 8265105201110486532124) (lf 127554490237064) (lf 127554490237064)) (node (lf 1044953874296258696) (lf 137998239399950) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943791) (lf 1044909887320522760) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215997190170861578) (lf 918844286085726280) (lf 134154915053636) (lf 1215997190170861578)) (node (lf 16308936883) (lf 7896026213243641315372) (lf 16308936883) (lf 16308936883)) (node (lf 12617996332616565440534) (lf 15838961772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 208914994790492) (lf 9076626824669780443150) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 30238650327047) (lf 95667175981102) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362543157) (lf 918833285667848244) (lf 4362543157) (lf 4362543157)) (node (lf 123160135041180) (lf 129752774836272) (lf 123160135041180) (lf 123160135041180)) (node (lf 3457327) (lf 1044917583902015510) (lf 3457327) (lf 3457327))) (node (node (lf 103914386137229) (lf 8264961083723387158552) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 131956428636256) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 17181139024) (lf 7986864231) (lf 7986864231)) (node (lf 3309923) (lf 15972810832) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 135256305746036) (lf 1138823)) (node (lf 352291) (lf 131951596797976) (lf 352291) (lf 352291)) (node (lf 614467) (lf 1130534357481406472) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 1130538762373087342) (lf 16175145191) (lf 16175145191))) (node (node (lf 13490004101) (lf 900809546275553310) (lf 1108019656671526960) (lf 13490004101)) (node (lf 90673421238059478307651596) (lf 7527082316872943042590) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 85222083919892) (lf 130305886871693) (lf 130305886871693)) (node (lf 140753663541480) (lf 1098997065461956616) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 15033172035) (lf 135254426697808) (lf 79724123619464)) (node (lf 103915996881045) (lf 8265105209906579554348) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709622395033) (lf 138003206144036) (lf 123709622395033) (lf 123709622395033)) (node (lf 3449251) (lf 81369229557780) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145159) (lf 1008911879311720512) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564861) (lf 963870381587464246) (lf 1564861) (lf 1564861)) (node (lf 140752589668572) (lf 108862053597252) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 11140726822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 105564056191040) (lf 91264834371622) (lf 4630618117)) (node (lf 99517413499013) (lf 94568469331996) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821732469624815622) (lf 828747552983023628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584194637) (lf 101164197019656) (lf 7584194637) (lf 7584194637))) (node (node (lf 42334217805837) (lf 1080971124496269356) (lf 1098997068683182136) (lf 42334217805837)) (node (lf 26941189349415) (lf 105563719991326) (lf 26941189349415) (lf 26941189349415)) (node (lf 130856783528078) (lf 85222218137622) (lf 130856783528078) (lf 130856783528078)) (node (lf 7852433461) (lf 135249326424076) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 900805697045331996) (lf 140753059381352) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 7527136368864564609070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810643) (lf 137999849914406) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 1153055654958497812) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 7526974227183351070744) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 12885590080) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 17181925444) (lf 1990891) (lf 1990891)) (node (lf 3408201) (lf 2097200) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1543626759) (lf 734173610880778264) (lf 5369266224) (lf 1543626759)) (node (lf 12416508069) (lf 8855301932278463594524) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 698140415144149006) (lf 57729796874309) (lf 57729796874309)) (node (lf 1067481769849749676) (lf 891787497708060680) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552966797) (lf 900819991971561526) (lf 1098987168514752580) (lf 112711552966797)) (node (lf 62125695688749) (lf 7527055302971760164908) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 1269828) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 9076473702282449567758) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 6641530511650192507012) (lf 819749699845537836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 140748629696550) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 747680006884605974) (lf 3195173) (lf 3195173))) (node (node (lf 237595) (lf 783709903683698712) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 8855401037858544992332) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 14496784464) (lf 15906709733) (lf 15906709733)) (node (lf 3424599) (lf 16509747268) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1122313) (lf 810737553593761820) (lf 129749620490288) (lf 1122313)) (node (lf 3154485291) (lf 123155772080156) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 1130531059349127182) (lf 5167996939) (lf 5167996939)) (node (lf 62129856946281) (lf 140746615717896) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956875) (lf 13422362691) (lf 1108013059601662020) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 8265006130714777223212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 122610110881991) (lf 16375832692) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711431637323710524) (lf 675621313334919188) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 84023517546408279848181766) (lf 11678122030) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639157) (lf 963869282075836468) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 138005219033136) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 1062968269382451222) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873428) (lf 7896071238244798824472) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 1130493675550572552) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798631) (lf 138004548747372) (lf 7986798631) (lf 7986798631)) (node (lf 3228009) (lf 15571026024) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1098968476816900132) (lf 1204363)) (node (lf 1400995) (lf 7526983236581629083676) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 140754333794312) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 81372987424776) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490135177) (lf 107212987596830) (lf 1062950674377506872) (lf 13490135177)) (node (lf 130303739125901) (lf 98966650126366) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049612) (lf 1130537656821645332) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577896691) (lf 1153049057083326472) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948680) (lf 16107724912) (lf 1108013059601662032) (lf 9731948680)) (node (lf 9002857885867424759956) (lf 123156845821996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008925627905540248) (lf 1130533259848810532) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211529) (lf 81369229721620) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 1080973871396290632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056381) (lf 8265105215404137693238) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 14496784452) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 112163273441356) (lf 1071947978161913894) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 7895990175650529263644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512007) (lf 85221547048972) (lf 13490512007) (lf 13490512007)) (node (lf 110016382146554406048989228) (lf 14496628744) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787531) (lf 900815593925050414) (lf 9076843020541638803512) (lf 112709673787531)) (node (lf 25841409253391) (lf 7896125284738862252062) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418185) (lf 1130533258909286422) (lf 62127843418185) (lf 62127843418185)) (node (lf 134706416615604) (lf 118756651433996) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190542357) (lf 10470162460) (lf 1108019663248212084) (lf 46731190542357)) (node (lf 101717107957911) (lf 900815588623450158) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 137999850012710) (lf 1827027) (lf 1827027)) (node (lf 3490073) (lf 10066984982) (lf 3490073) (lf 3490073))) (node (node (lf 119309428007063) (lf 6420178589958019465240) (lf 119309428007063) (lf 119309428007063)) (node (lf 532541) (lf 131954281152576) (lf 532541) (lf 532541)) (node (lf 1990819) (lf 1044943975603830854) (lf 1990819) (lf 1990819)) (node (lf 3178833) (lf 127555697705016) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4764917767) (lf 918841536568459288) (lf 130849266237488) (lf 4764917767)) (node (lf 15637880999) (lf 918820091528314908) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077023300) (lf 738675560569667598) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13503521126143666995246) (lf 1062924286098276360) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980976582794) (lf 13087719478) (lf 129749620490308) (lf 7527046286980976582794)) (node (lf 1369155862660497452) (lf 7379508371979579588652) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12544308434414017740820) (lf 655387) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986815033) (lf 129751902421006) (lf 7986815033) (lf 7986815033))) (node (node (lf 810733704834072708) (lf 94567664353324) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 7527136372163099492404) (lf 1515577) (lf 1515577)) (node (lf 761941) (lf 16844881968) (lf 761941) (lf 761941)) (node (lf 3326245) (lf 1098960780235505686) (lf 3326245) (lf 3326245))) (node (node (lf 1302683) (lf 95667712540696) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 131955086458956) (lf 4362592287) (lf 4362592287)) (node (lf 15906676901) (lf 129752774836304) (lf 15906676901) (lf 15906676901)) (node (lf 3473755) (lf 127556637229126) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1188989884648439812) (lf 89620667334684) (lf 17180524592) (lf 1188989884648439812)) (node (lf 11745452171) (lf 7084324430306089467934) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 1107970730014720014) (lf 1663115) (lf 1663115)) (node (lf 62129856913457) (lf 9002902895471056437256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96217938927759) (lf 13691543628) (lf 1098987168514834502) (lf 96217938927759)) (node (lf 64325255864357) (lf 900814489111822380) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804116164807) (lf 2097307) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248813248) (lf 101165002326036) (lf 17248813248) (lf 17248813248))) (node (node (lf 87421443301511) (lf 98965710864436) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 117659824472116) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 1130512370469748792) (lf 1827031) (lf 1827031)) (node (lf 3424565) (lf 101166076067876) (lf 3424565) (lf 3424565))) (node (node (lf 10551816850382935736334) (lf 109961363914776) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047669808) (lf 1130504670667014152) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638257863) (lf 138005219836022) (lf 15638257863) (lf 15638257863)) (node (lf 3244397) (lf 16510550134) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 135255500439656) (lf 155655)) (node (lf 855771350710796430) (lf 1008889885857841176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 137997836746760) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1130534363923857512) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731907719) (lf 10940022812) (lf 1062977062656868400) (lf 9731907719)) (node (lf 59926672416811) (lf 94568603549726) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388872717) (lf 1130493676355878932) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454063665) (lf 1071931485487497224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222795) (lf 688163) (lf 1071975471858434118) (lf 11745222795)) (node (lf 101716973740197) (lf 8265060173910305767468) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 137999715532836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 130851816718356) (lf 3187075) (lf 3187075))) (node (node (lf 118209782161559) (lf 900819990696493110) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992472) (lf 8265006136212335362102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 193520556818524) (lf 1130531062167699512) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522871) (lf 129753378816036) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 85771571191836) (lf 828753594659766310) (lf 1089541)) (node (lf 10773348927598900822020) (lf 6641602571436743295004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 10403020812) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 6124994647185017716744) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 878297596391964716) (lf 9076689898154307928120) (lf 11476770955)) (node (lf 846771849111306380) (lf 100066161770526) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 1130494776001740822) (lf 13624729743) (lf 13624729743)) (node (lf 16309182643) (lf 9395634188) (lf 16309182643) (lf 16309182643))) (node (node (lf 82814444134824463330082835) (lf 918817896531591192) (lf 1099009158747635792) (lf 82814444134824463330082835)) (node (lf 31339772796951) (lf 98967723868206) (lf 31339772796951) (lf 31339772796951)) (node (lf 778323) (lf 1107975678689460260) (lf 778323) (lf 778323)) (node (lf 3178765) (lf 1044916484390387732) (lf 3178765) (lf 3178765))) (node (node (lf 31337759301653) (lf 123154966773844) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466539) (lf 918839882737614912) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 130852286480452) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 655408) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 131952335257712) (lf 101159633616944) (lf 11074183301)) (node (lf 12282355879) (lf 98966515908636) (lf 12282355879) (lf 12282355879)) (node (lf 1646665) (lf 1130533258238197772) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 135249057988616) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112709673787525) (lf 11678277678) (lf 9003083065844430651448) (lf 112709673787525)) (node (lf 131403384938639) (lf 1080950779504394270) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756680) (lf 11007123492) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 65427854778423) (lf 118756651597836) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 86321931657363) (lf 918821195066474526) (lf 1153056760107286632) (lf 86321931657363)) (node (lf 135802102669479) (lf 1008901980485746734) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 1062940781927301158) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 134150485868566) (lf 3490077) (lf 3490077))) (node (node (lf 828746454143238280) (lf 6420241640352802766872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 117661166649416) (lf 499757) (lf 499757)) (node (lf 7047258181) (lf 1130534361642156102) (lf 7047258181) (lf 7047258181)) (node (lf 3391829) (lf 13288128580) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 1044943972181000240) (lf 13355786375)) (node (lf 15637880969) (lf 1008892084881096732) (lf 15637880969) (lf 15637880969)) (node (lf 127557845983430) (lf 85221681168398) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175194343) (lf 9076626821371245559816) (lf 16175194343) (lf 16175194343))) (node (node (lf 9961448981879698046982) (lf 12885450816) (lf 127557845188676) (lf 9961448981879698046982)) (node (lf 92487031301390908245950482) (lf 98967589650476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 52232641372183) (lf 15570526312) (lf 52232641372183) (lf 52232641372183)) (node (lf 206715971502136) (lf 747675608838094862) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 47830836387863) (lf 864786795630952494) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543159) (lf 7527172400960118521908) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 16846094384) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 82468741349398) (lf 3375405) (lf 3375405))) (node (node (lf 10478164998020038606868) (lf 98966247473176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575599) (lf 16107044948) (lf 12953575599) (lf 12953575599)) (node (lf 7986815079) (lf 138005084799056) (lf 7986815079) (lf 7986815079)) (node (lf 3490145) (lf 1769552) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 17181802604) (lf 1204357)) (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 1062934733338279944) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161865) (lf 1130537662727225452) (lf 7584161865) (lf 7584161865))) (node (node (lf 9731907717) (lf 774706001822973982) (lf 140753326932016) (lf 9731907717)) (node (lf 59926672416805) (lf 8264925058224903012382) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 85222083821588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 141303419347177) (lf 1044953869933412360) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745353871) (lf 14362632278) (lf 129756868477008) (lf 11745353871)) (node (lf 101716973625493) (lf 1008900880974118956) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509769) (lf 891802896575283236) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293443) (lf 8707601874500905631764) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488007) (lf 12214992950) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 7896125297933001785398) (lf 516147) (lf 516147)) (node (lf 141302345490649) (lf 1130537659237564472) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473723) (lf 11140464678) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 95668451541038) (lf 972878685722312742) (lf 4630585349)) (node (lf 15369347237) (lf 774704903452196892) (lf 15369347237) (lf 15369347237)) (node (lf 12027736550504451858498) (lf 747682759690207244) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9224444023324234301610) (lf 8559964864919107715080) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 918828892922937388) (lf 1098979471933440056) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 7896071241543333707806) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130856783528134) (lf 137998776172566) (lf 130856783528134) (lf 130856783528134)) (node (lf 958549) (lf 127552744914956) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 783712106733486108) (lf 140753998102608) (lf 12013723795)) (node (lf 65424633258023) (lf 7896026214343152943150) (lf 65424633258023) (lf 65424633258023)) (node (lf 679963) (lf 137999849750566) (lf 679963) (lf 679963)) (node (lf 3244303) (lf 1098997066267262996) (lf 3244303) (lf 3244303))) (node (node (lf 10330428896601853558792) (lf 15033565280) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056363) (lf 963875879145603136) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 135250333057092) (lf 1990887) (lf 1990887)) (node (lf 3227975) (lf 15972810800) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 1179715) (lf 1107986671322202160) (lf 1543577607)) (node (lf 100617059360903) (lf 7527136358968959959068) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1130537656284774412) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080994218402152620) (lf 747672310303211528) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 95118293049477) (lf 98966985932852) (lf 108857020432452) (lf 95118293049477)) (node (lf 1071961176664260750) (lf 123155906297886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 1269808) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 82472901722126) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 99516339658901) (lf 10604380190) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968320663) (lf 117659421818926) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 1130537658029604902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 747680004737122326) (lf 3440927) (lf 3440927))) (node (node (lf 972878684850667656) (lf 94568200896536) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 1008918473160163404) (lf 12953559197) (lf 12953559197)) (node (lf 7852564549) (lf 1130538759688732742) (lf 7852564549) (lf 7852564549)) (node (lf 3539285) (lf 15838576708) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 774708756574732316) (lf 140750776483888) (lf 11208417415)) (node (lf 127555698213000) (lf 8855401011470265925660) (lf 127555698213000) (lf 127555698213000)) (node (lf 127557845983368) (lf 118757658837006) (lf 127557845983368) (lf 127557845983368)) (node (lf 16040911023) (lf 1062924286098440200) (lf 16040911023) (lf 16040911023))) (node (node (lf 1215997190170861574) (lf 918844288233209928) (lf 17181638724) (lf 1215997190170861574)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 16846258284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 208914994790460) (lf 118756785913870) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 47832447049751) (lf 963865987433283630) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825639449) (lf 8265060178308352278580) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 138004547862576) (lf 1826911) (lf 1826911)) (node (lf 3178801) (lf 1062931982679932950) (lf 3178801) (lf 3178801))) (node (node (lf 121506572181645) (lf 100065759117336) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 698134917183275016) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 17181925456) (lf 7449927751) (lf 7449927751)) (node (lf 3342691) (lf 16375513168) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 17181868148) (lf 1204359)) (node (lf 417827) (lf 6346391615862070296604) (lf 417827) (lf 417827)) (node (lf 680003) (lf 1130537656016338952) (lf 680003) (lf 680003)) (node (lf 15638257865) (lf 1130538762775740532) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268844169) (lf 918823944785068062) (lf 140753863868464) (lf 10268844169)) (node (lf 90673421238057828838834188) (lf 810734799982854174) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629901) (lf 118757658886164) (lf 130306960629901) (lf 130306960629901)) (node (lf 140753663525096) (lf 140751984984072) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 79724123619464) (lf 15033983072) (lf 17181638736) (lf 79724123619464)) (node (lf 134702322458773) (lf 8855401020266358947884) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687688) (lf 1044925283906158628) (lf 123159866687688) (lf 123159866687688)) (node (lf 3514795) (lf 8707691946493453205524) (lf 3514795) (lf 3514795))) (node (node (lf 6715326495144419672198) (lf 1080969473349779520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 1008906378532257846) (lf 1548467) (lf 1548467)) (node (lf 140752589668568) (lf 138001997414468) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 14496874534) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 109960827043907) (lf 118758396428326) (lf 2483200005)) (node (lf 125906229502117) (lf 6715398554930970476572) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504384708614) (lf 1130504670935449612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194605) (lf 9127362568) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 1108004267937939512) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 7527172388865490616350) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783495310) (lf 138003206029334) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443654372) (lf 17181016076) (lf 16443654372) (lf 16443654372))) (node (node (lf 1220629) (lf 918820095554846748) (lf 1099008065946943596) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 864786791604420654) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 891803996086911014) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 91269531746326) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462613) (lf 7895909108658213191704) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575925) (lf 8855401031261475225664) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 108862053679174) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 12348588088) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 774708756306296856) (lf 14496071728) (lf 2617368583)) (node (lf 11208532105) (lf 105563585773596) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 1130485979371716622) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994217999302828) (lf 74772159791112) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6346382602072256233604) (lf 900827140072210486) (lf 1107994367903711300) (lf 6346382602072256233604)) (node (lf 62126769446959) (lf 8264925065921484406828) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879364) (lf 2056260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 91268994875406) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 702645114753925252) (lf 864785696119324716) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076626847213796245654) (lf 7896026217641687826484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794717) (lf 140754334040102) (lf 794717) (lf 794717)) (node (lf 3227941) (lf 828744798566744086) (lf 3227941) (lf 3227941))) (node (node (lf 253979) (lf 7895990173451506008088) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 16846094416) (lf 16443580645) (lf 16443580645)) (node (lf 3359067) (lf 2097220) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133852209159) (lf 864776894858919964) (lf 130849266335792) (lf 40133852209159)) (node (lf 11745468587) (lf 131951865233436) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 1071941932995690510) (lf 1679563) (lf 1679563)) (node (lf 62129856946257) (lf 891787498379329544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87420906365063) (lf 13423370312) (lf 118760544010310) (lf 87420906365063)) (node (lf 1482805) (lf 8855301941074556616748) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 16846323828) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419248833) (lf 90169885884436) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 87421443301523) (lf 819754097892048948) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 1008905279020630068) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 101165472186424) (lf 15101321431) (lf 15101321431)) (node (lf 3162419) (lf 8781713111068560949270) (lf 3162419) (lf 3162419))) (node (node (lf 990895282651873420) (lf 8265006119719660945432) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 1130494775062216712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 130856380489838) (lf 6912794663) (lf 6912794663)) (node (lf 3309929) (lf 15839461484) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3506557) (lf 140748494602276) (lf 1335435)) (node (lf 1466531) (lf 711654508668895260) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 698136016963354636) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145161) (lf 666607516205088776) (lf 16175145161) (lf 16175145161))) (node (node (lf 7379382255801213173892) (lf 10940039198) (lf 1071957873766465592) (lf 7379382255801213173892)) (node (lf 103915460010125) (lf 7527091324072197799966) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062970472097464460) (lf 10403102742) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662547) (lf 8781713103371979554824) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731932296) (lf 702645114417414168) (lf 140753058463824) (lf 9731932296)) (node (lf 9002839869819446395028) (lf 131952938975276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159866572952) (lf 1071946881670430756) (lf 123159866572952) (lf 123159866572952)) (node (lf 3227913) (lf 1044916484390289428) (lf 3227913) (lf 3227913))) (node (node (lf 7896026205551489900678) (lf 13422952520) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 117659958689846) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 16846094404) (lf 843843) (lf 843843)) (node (lf 3178821) (lf 17181229094) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 9664364611) (lf 140748629082150) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 8264925057125391384604) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 137998105182220) (lf 118210990497927) (lf 118210990497927)) (node (lf 132507057873101) (lf 127552476479496) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95118293049483) (lf 900827139535339566) (lf 1153049060304551992) (lf 95118293049483)) (node (lf 34637770711055) (lf 8265060166213724373022) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192781) (lf 1071941933532561430) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706416615604) (lf 1098955282677366796) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 774706006990356510) (lf 140753998905462) (lf 46732801155093)) (node (lf 135802102669491) (lf 109962840309806) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 118758397141030) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 14496743446) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 7084261376612771282968) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 918844280784126024) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211601) (lf 129754720993336) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4765048839) (lf 89620398899224) (lf 134148203774000) (lf 4765048839)) (node (lf 15637733513) (lf 8265060165114212745244) (lf 15637733513) (lf 15637733513)) (node (lf 128107668906183) (lf 747682759824424974) (lf 128107668906183) (lf 128107668906183)) (node (lf 1648379043718709294) (lf 1071931485487235080) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 7527046286980775231620) (lf 900825483422728227) (lf 130849266335812) (lf 7527046286980775231620)) (node (lf 1369155863667154990) (lf 7527082324569524437036) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 102762974726246480931749908) (lf 1269840) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 130851414065166) (lf 7852597305) (lf 7852597305))) (node (node (lf 810733705035423876) (lf 1080958478233501740) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 35737953558581) (lf 864790090139303988) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 108862053597232) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 1107967979624464406) (lf 3162407) (lf 3162407))) (node (node (lf 1269907) (lf 6715425574329711493144) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1080981565829988436) (lf 4228309039) (lf 4228309039)) (node (lf 16443547813) (lf 138004547862608) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 129755660517446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143286557491204) (lf 107212853379100) (lf 129756868476976) (lf 9740205143286557491204)) (node (lf 15772016811) (lf 7527046288075924013086) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 1130538755930636302) (lf 15772246155) (lf 15772246155)) (node (lf 62129856716849) (lf 9076689871766028861448) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671497359) (lf 13690830915) (lf 1107994367903793222) (lf 10671497359)) (node (lf 64325255864341) (lf 8265042159511796252716) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 2097403) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303352131776) (lf 9932767252) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 100615985504407) (lf 1008905282241953844) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526453) (lf 123157382692916) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 101165472284728) (lf 14967038111) (lf 14967038111)) (node (lf 3506485) (lf 11006410788) (lf 3506485) (lf 3506485))) (node (node (lf 10551960965571011592206) (lf 918817892505059352) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1441187618913452080) (lf 85221278515208) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15638257831) (lf 17181638811) (lf 15638257831) (lf 15638257831)) (node (lf 3162479) (lf 2097368) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p33963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142c32652b382020472958c7410e9948f6256811c8f4348f43d052af83da0572956c2130bee090a923c21303520ca49238080a5570adc12052a98f221ecc89e52a78fbe1d8a952c601235e4a8e2da8670a54348843f8529f8572090294ec64f0a1716d435b45098a1214f4285529b8a3e10e428c529986660c8a94bc5f309d210d294ac7f700fe1c8e3ef872286b3181c033844486af0d5c1cf8358a52700f40899074a4230844908432384260c8a948c19d0336003c07f809ea51f1d84397c8070e5d4a3627c8444a517003c0058196a513002c0cc528784260904922807e864717ac02d8242863f0c8c1cb831ea50b15e42ca4adb877a0f1c56d419f9f7606ac780419b833e005c0cd5283a02e3e341808f0c9c63387472283011c614a061ee857323a149fe23b84b08d8304a40aa46bb8d82169c35d4657803a03048ba46538cae1694329527d903a1da64028768815b12dc25780ad022149ee13a82c4a4f3029406b420d87360e542bd820c86870414012433f86860cfc1d9527787d60d4293ac5bd004949ce0948198a4e3168c2d286708ff31e443fc526f8e0e1fc2936d10d22261b7c854526b8252056a934c0a50221499e2be854ea0eb029406d46d58d3a1af2368c6d10b5e1b5233ad07520ee19d4839518f83ba463c2a742538436182412952658ace484a931c3e723d116662998598a4c315e42c985998a6e12ba105c5810415165e2cc85330b2d1e164068784a4bf1b144f751e387de478a0fbc1db03ed49761f38670a4b7029406c5259843a09e4012523380a648ca92bd159070a055292ac32b0485494e1f384048f5703ec08e47078e0e1eac219513d8bee10ce2098432a16f44f436f90b6a4a3150c258524f8826017c21a524d85d20eca859c6db2165492e1cd83ad054d492610d86050b7d491e1219245a2d21c6a921c5790961490635886af12f948fe03e87558eaa48f6409871c8ee7201c3b9523b8c22090491cd1690fe11f0e3ef87c2a46f20443b75235a4421ef2919c413086648c603e87ab10221c6a917c2770591363e6c782fb193948b603084b0a457135c914c81b0f9320343e446a38b7e1ba4351854e8d431a8435b52278422472c114481787b60fda389c8170e261f8c2c3522587760fe2405c81b0dc61c5638a880aa447155c37644278822109a217c413085d488640887aaa43f14ec2a6849a844b0844112521d80c6027a90dc50d0a3548562fc8620892b485434585db0c9e193437c858f0b2212540ef81e107460eb42a6849b01a61adc2d785bb0b7a19c4012810d059201cc25844958d161be42c8858f23ee176c24a86b70d3f1ba434f52158d16176c32686f90ace485290cc4110b8e115421347298e521d5a90bc5db0d6d485637c92138af2164a34fc69f0a9d484617d85c9006e089a907c27701560442070c12902ad037606e800d01c145b61f6916ca3a347442c3520d83ae0f840b28200a3ff0f6c8ff520b878e18ec37952098b1247461fd870b8fce1fa43cc44ef83ba082a207c5530b09057e27791d10e9d05660ac800f02bd1036207839508191c26004870b0e111cee406873aa40f1724112520589ee1112901c2f10765410636e9040a4030ba41a951ff877a0fea63cc12903391ffe40887fe98ef31e463b854ea3fb47ec3f947a78fbe1e9a8fdc8130ea947e634e86d28ebb0bdc1c3412b82560eca18bc129008e0c5c0ad47118e221d72057c1e1015d47de2b391ed88ee126a3a8c22d00491c663a885890e321faa3a5d1ed0e9547d610d8252a3e704bc0cb51f18252065a38bc5690e2d47be08782cea3db208c3f051eb8b6a1ae28f4c277059d479e8e98588a3cb0e148d551e38b020774087820ca39f076c8e751e18436182c12951df879e102a394c8070e5147360ed91cca3bb1e94399c8010e651ff640387fca3b71a7435b51d98ace126a3c0c7190f01475e40987a08fa3208c3e851d58e821f8a8e9d1630fc5474638a87d4a39f15ac8e6c3cf03ed472e3d387df0eb51d1e2b58746a3931df44068742a38f09dc8c851c58f42204c3f951c38d620f0c37851c18c4e193a8dfc277059546f62fd8620a37709dc325822f055146e62eb86b90b5e18828dbc5a30d9d46d67fa86df1f7546ce1ff881ea36302c431891a0a35f18043675185878a46128d6d163233946ae1e68404a33b0f048ce51a9870a10128d3c38122ad469606881f6a347087410f83b2a34309dc156519f87320b2a8cec56523371ac4378519987b245ca8cbd17907f146563ca874190321d028c9d17907ed464611583d1054d463e098820a8ef720643bd518d883610742a7518b8996136a8c4c4cb09dd0abe0698235055d461e31b8294a30b159431b86f2a3070ba48c0c27707a20eca8bfc1d50aca079a8bec137035945ee1b686b107ee1bbc8bcd1630f2945de1e9814f03e945d60fb81f307a6056a8b9c2e5067145c61be81cea2df1594378516d83ba05fc105516b8ea645a6408875e8f371c643cd476d900a1db23b5c8230ed5459e0948024a2cb077410651639032205a8b0c79322bf208c3a5515d81620ab28adc39706a545661bf9157879610128aac3d105511d1e0ed80d50e2f0f540fb43ff8e2e1d1a0fac1db03e90ff61ff838907f9454e0ea85590776079a8a8c1d70ae60f74100458d813a07422c5c58d0a42162a8a7c47b095d) (ReplayFast.packedGroup 6 0xa3416e44ab894e12aa94fc5f1253d4e3e261938d8f821c7a9c3c2fd270d19862eb86208cbf197c2ce8660a71712049c4c5d3084d4e1e2e88226a70b17bc0149232a7070ba41aa47598eb205129c0c07d26ff4914120537d8d0e113c30847278e0a1c9c05b537b8f82130a90ec1bb24394de621391c50c214dde03081130376027a9bac033051a08929b9c03905f6089a9b8c05b0652090a9b7c5330a0d4db60bd8134a6d747ec3f986108a7b14f42c9536980be17dc94f53218bf24c829b3c04105554d961e6840507420ab29b1c57d25854d862be8502a6bf160427747598e661d629aec14f26b70f4c2b581f4a6b300ec2e486110fe6475c8fd8427044a12041419292a47317ac91c534d868a4d348f044a38b061c0224ec49d0a6e128a9abc5f700be0ae490353558c921a429a9d1ed08ee14cc2575351858e4d3e30291f4856304a41589272a69b091c087819aa61f4c3c982429d86f61012053c29d0c56029a9a5c3e5080d1cbe02c92bd05761cba077c2e9063103b613f85be800b03bc00280eca69304d401253478a86153425853458b5a1932053c0a705014d0e982848726314d0699c930aa30f0fa48c3533f890a486298cd31909854cf63a09152a6770e640fb52c580b64b1291cd2d70d0e48e2950c4330cf64a8299cc7f1266f488489e53358ace1262982c03526094cce2e78428a663090c9538434a65f19ac259532d8a7e165291dc2b724754cae1e781f4a6530fa4103532787da081a992c3290f5d4c8e1758134a6431a34310531f8436009298ec2ef02693e067c084491efd4c6e29f8592a6331f043d1531780ce410298ac479015d4c4e6878d110a9d4c462c08208a61f47149855239a4724c2a96bc05725ad4c362f58240a617171c30853098c06111291ac5e90d0e10cc91a84c6a60f4a9c9565305890e4862981c059246d481e903913ca60304a48cc52ff8a7a151425852ed88fa0092965cf85089e3e0294bc0b900494a4637b840ca51f15ec8b252878ad207ca91dc0eb251e090291bd13d0bee0adc903c7b30eca09028dad2130af24bd28d2c57924fd00263998008a33306640ce83ed230f16048b251758baa1882859c60b088941062fe8444a05f484c2bc92ec904701a4948481980a24a1a408c1db22e920362f5923a900f170c91b44958c4e1252402d041205d1fbe1e391868fdb46d47fd47e9809a4b5a3f3c05125551f7e02f92968fbb017c96547db8db242ca3ecc211240d079e0ea81e683fb075c0fe420383ae080a3ebc56b2349088e10882228453084411442278422089a0f4c1d503d107ae0ea81ea83cb07540f2442588221092215c41108551e761af9198840b075c102420183ae08020ffc1d703fd09161098244847b084c11e4435882610d2120c213048108fe109823e886f104c21b47878f3a1e1a3a4c79d0e911f363f487e68f231fa43e6473d8fd21cf2392c7910e491c3e3ef870e8f631f7c3d847bb900a1eea3bec80d0ef91dde40c87768e1b206438641279032049a3dbc8190f6d1e2e411878a8f07208c3c147c1900e1f02173c81105cd1c1640887048b431fbc2d0478f8fda1682298c7db0a611e363ee85308f171f5c29847778fb214c21c9c78d07251cc63c783928e1b1e2c1c942e78eee0b9a093c731024d002638680088e0b1c14004470f8e1e002294ec5db25394bf62da864ea57b016495e52ad80be4ab289ec05f22794bee1f391aa8e2f076c38b413583be04d2354c6e90d510a0610e828083e3076c0f841f383b607ca0fcc1db03f108e610c82388c5f1bac31744458832111217ac21f05e9134e20e84d284130774104420f83ba083a103c1dd040d45be1e4916e8ff7181c3fd51e180e6478297cc3a707420d4a97bc17700490ac6078802485570aac1cc82b0a5eb14dc25a52f3803a035a978c10102350d66230841909ee0d62977c53325db14dc258518387d6460a3b2c7910ec94bae19d83b2a5d311dc24f52e78c021b3291dc213057219f491d52e5a47218428a7c627229d4a869508610a5c711dc25746578ad6195a970c4f90a351f1e40c87c687eb46541fa51f98c120d1c8fc52df825a153a214c4110851090e1098242a58b084c2f592c4a5bb176c8ed52db8bd210ca96cc10700494a7e109929e8fab13ac29887d5101a1f6a96bc5eb25554b562e385e50cfa1842969c6270c991fe639287f90c214a363fc8724a46f1a0c30844ffa48a01e227ec4ff09f9204e038928c895712ac2a747fb883201c42808444896f204c3fd44b3896614fc25b472b90221caa3afc75f05b920062fb805f04260ae44004803842648da400c6250482197632e87650f22200a3c4c8230f120e4a39bc1a30a351c8639b88010e414aae10992aaa5a31a7436652cf8baa189c3448650a59b0bfc26a81448863104c21852cb86524ab2964c1c1255300fc04f47af80be4ab495487648e5f03ac39787aea46f090416f875fa46e1d7a963c39905911cd64088734a58b0ca412152c388ee12d2041c21301054b06312863c8417082c934528d8bfa106422f928ca57f16c42d98024867b0cf41d9529788260ccc94b92ad254f4a9c3d844fd89fa153a902c4190bf6117c90252bd8bde10ca95dc59b246549561098051010717d492a4081810200040414c79882200bc21441b7836e31e295cc0b1023d4ade2fb9232a56b)) (q (ReplayFast.packedGroup 6 0x534c45354cf87460e6c1d682ad296a53341648ddd0a9a14eca678291114e1284a69d4c30916534669982b718cd533e6178c1f18560adc14788a6a99b37741cd83ad055a153429d849f299a0a44a674707888e1c1aa66cc3d0d0a5334615828f299f52cca6154cd895a30ec61e81df03c2077410c8025187252cc22488fb11de19ac30f8111013611aaa65c09b0c3e11aaa64d24500f9531e1ee83f8a987077c0f088af116200926eec1df03c2377401294c31b4553162a6853b093d530e1cd83ad055a086468d8c45051a153429d84a1297622baa5ec09b04d937761cd83ad055a52d4622854d0a7612846d18ddd297a346a6eecd47083237042fb8da3006a37747008265181e11349194ddd9a8e10646e0805f0bee368c22585c71bba1ec42194ddd8bee1fdc9be8ddca97f475c99954b58a9a077c29d81e10436009420c84a1296a31146d18dc1006a52fc68d825704b2303c7008459298317a491954bf9b4652f614688b12977121c6ee54b980a601f2a5ac53b0a9a1284a5a94b0a96f4dac3ec54b58a761534250828f116252cea598c39090a30f2a58c41929620a4445894b3891612246cc54b183be076c61c8c3b1856172c12a825704b230d45f78c43005e116402986830bd218443fb872300fe068c0d58157184152be6248c450b860e6c1d682ad1862077c1d181e1185e0b2c15c88a7051e30ac10c80251872106461d805f08962032453c1df03c2229c4528024a95b0a3c61554ab82ce07faa54c0b503d1529e12394a586fa09ba31fc63f0c8a16faa51c41d08321412a50c557232e1bca997c439021e4cbaa4fc21d04360b22a4ec55927d5526e0c581910049142628f8508a93309f4167549788361262a4ac3ed0afe064c27754938ae22ee2a48c5af0b461af2a47c3ed02fe081aa46c57f03020822a45c57f030213baa44c3ed031e081aa43d1d50b0d521610194838e96161aa40c573156951fe22484571cc951f612382cca8f703ec22184b2a8f3168c2d686550d2151de043811ca8eb13d425854738a6614dca235471812e047a168c24904d10b3616883a10599515e1e99456a8df040433582cea41715548f3920aa8db091c1ab52f9a5f20b2aa35c5d9047151a68b193dca89315a48bb517b819607ca142c6b10c7651248bd881510361e243be8284a8cf1bdc2cb546587ce0b2aa31c557238551862678134a8bf0f9c8d4545d888649faa2dd44b167d5106a20881aa8b311f40575457829e07c29fcc13727f151561f391a6a3d747ac32852a38b5e4a8aa29c5610de551462b492128ecf09d43b3479181621e4219ac38b0669513e2b49284a89b51248d981ea8f2304dc0f8477f848e0b2a3bcc0cb239d14be18287790efe1e243c8852f09b5512e13a82d50529512631d85610de90e462b0920a860711dc24c428587220a1418154478cd6040425a5445812e0e0c0e854438a4e136aa20c7c909b5509e23e9426a87f093c93b543d8c8e19042df543b811a047a14ec3e5053950e613b943782020b22a1ac82127b950463589410a8670de4202543184560bac18c542f80e2073aa16c5670b2550a60629428a85708ac18c542981760092a13c0f5015d50961158268a8471bec2cb478b8f161f2424184d6a8431e0c362879ca83f464c37847818f021f3aa0ec2e528371ad4a0353c98aba1b8c9e486f0a8330fdca0bd1790de55056066811ea82715a438b81f5008602fc0a38024a8230b94a03c3c3280d1e163c2874ea8130f54a04540f8cd60b2aa06c7490f9d502e3cd880ea81315a49e25407860a1df440d86f0a80b0e1404581cea8070f242b286310de550060a7831ca7ff08ac18d53fd879a4f629fdc4410b7d4fe6355831ca7ef03240f853bf8a22484a5b4c5a7277d0cde35786b116d10ad615a833693f745bc35789faa7df15a49f753f58c92033415653f38aba470a9f8c3130d754fbe37b9284a7db15ec8b653cd87de4f329f5c13b03cd4fa68b191c2a7cf149c26b53e586424f8e1d382a8a7c310141d082a8a7bf157435786f0a7bb1abc8b753db8f92135a9ecc3e708154f5e2b4932aa7ab05a419c53d385ca1e2217cc2f9052d4f461df855b016a4f3e0a181eaa79b03f494753cb870a10329e4c71510354f1e40d87150dcd4f1606481f6a7870a9c9e0c27b0c994efe2da864ca2af0f941b99156a77b091c1644f538ad24732726c56903ed10261f2837b0811389e7a98e4d00be01747134e4d9ea6393402d8e2a9ea7013c02880531ea54eee2e99374a62f118c98b53b9809a01e29dbc1ab26e61d54040516780d2459a3e2c5f70481137e3c587c509bd4ed691f9374a767166c12053b180d64d423b6c02d247e4e8a398c5eb00a24c3412182e507be0b143b68730a75f17ac2e486870c214eb63fb8610a757011408f533389aa4cca998c4e3064a4cc215fc16b0e110af62e4802d0bd6013438e871b23f645a43ec82270fd24c3412182e5077e0af415f87678f121d9c14a53a98ba20c0403c8755044d4e9e2bf9164a74b047406e52af80864aba3eac57109961f52275c7d309d54e8e2e49374a7430f948d3539f8bd2114c016939d8b921fe29cdc02f00fd4e662e485e50cfa4dac9ba539780524e56026807c8ff31fe403e44f589ea13c42a747598eb2089a950c5e525414e4e2e98427044a120414190748f1b12443dd878ca723) (q (ReplayFast.packedGroup 6 0x267a0e6c187039953561d183a9240a204c1aa54cf8d1e1882a61c68f1835310603e9245253d1f9e3f384191881313617b86ba988315341d68543074614ec0f081dd093631341658c4109694e466cc8d0d0cfe4e429a8cd3b08ae34ca27fc05109fe4a7a626c4a10baa0eb40ef839b03c2189c3448651054e08643a847e78906333c6218c0b1bb2350c6d093511c0a0144014848708ae01f438e871b23ae45a4213859b0fce31329a8c05100524a7c3b1872300fa115c6d051eb83be076c023830f03860552397cc2f1a9634dc3978c5e9bcb00a40178c38997f32fc6f2895705aa265a6f2c2d305ae257a65fc95112e60b644b34c6f8bde48ca394c5ad0c4102de39480b698a345ac94f4c4d895a31ca241c483117f22fc602845517fd310608f8110917f116445f49ab816a25423eacdf725aa3672241cc4d199e2fcc25081d318de310461e868729aa31442168c2b0b9200b4a6b871d0e3e1c8c8eb87c10fee18442f285e71892530c27b84ad1872131c26181190852154c24187d5135531be6678bf318de32fca70868719bd32fe2a6853b18de126c25085dd189a4b4c2a6853b18de126c6678bf3189a183465f86871bca36742378487178137966678bf318de32fc34381e103be086420c8025008e153429d849b189a12846f28c8f1b4e53642f286110b8a36ac2ee8231045a47aa695d4af195932fe6ea8de11b3219f46f24c6f999e2fcca679351198e32fc6374c4d999e2fcc2508673189a00a469594e129824d46306854d0a8614ec2a493130eda4e64028804d009e371469b8c6919624d441a28270a9c736549cf8d0ca9c300a4306854d0a76126c23594e129823652a70c02929c236dc2f4805329a5538610c81df03b607849828487261e1ea44778a590bd21c9401282310102011c5b3813b192534ae5f984a1199e3134306854d03be076c29d81e1083234ac6ea8c6f1a2608640128d9d093611bc0239305090e325c3d48a59177e04f4a6fc725010131be3b69399009a37dc2568c6e9a5712846678bf3189a32fc6958cc6a9b702cc3824d2b8942333c5f98c4d1a5619cc20c81df03c2086401280471bca369c64785e529b218442e294db1b5553762da8654a9b7128496e8daf0dba35dc18886baa9b300a43f987f723ae1c8c0408873034652bca6d4de5883200a46f287f30fee475c39194dd260a020443981a3295e32d26f2d2d526863782695c673197e106401486270d16180ca6c871d0e46475c3fb8d2b04321774a6e85bf1b664c1498593330bce379434e8de8a9bb077c0f08219004a011c64a9305191d536e65a9305195953660148081272e01f40d1804f295e536265fd3a30eda4e643ad804d009e1c8c04081a3295e32fca6cc4ad18a931363398c4129aa314461585c9005a535c38e91d723f6089c61c82f7185600b42e484290d661aec62654d7810201f40d1804f29ad3146a6a841903be078410c85dd004a30e401380471842314404088730346535ea578c2498a31c7439191d70fee4ccc96a930b189a31242f385eb0c4e3144617869d2491535661d85e900a630e401794d3981e4c2aa67c02929814e7e029939ea99b01f40298cd8a98b15342a184ae8e5f028c39751f989ee47e2a61cc511a4e1db49cc8053009a384c6e684ad18f952ee028807ca973014c21a54b583be076c0238156a967189c92454b183be076c0ab54af83be077427c8198a95b171c6ad527583be07842dd9274a57f077c0f092bea63f16b432a4e0d8baa368e3448620894312846674d1b890e256a250c4a119d921ce02781a500f112861cd83ad055a21cc7068bf31a36335429d854d09420a446d14d1b804e15341cd853b07522fbc020803f094230e468d8c2b263e310ca59809304ce272461a831906de2b7a98fc7d90eb61e9c99f8c3ca6334c642134e0d9c1a309a91bc45b095a36f2706c54d0a76127c148807507360eb415694b3023e256a700c4511b3137763d0807c9b8347ec3b84da38916023c4ad4d6d868a4a2a6a3cda708ae3782622c1df03ba068c0d581a51a12328c1a28196981f4a3403e4bf98ae65212462c051253d22fe22d8d9890e70e6c1d682ad0a9a077c1d1853b03c237746b6821904422fe401284a1083248dc43982912962312461c8c3b185e52bc16586790572310c46282650c3e2fbc22688be90e7106429d854d09420eb40ed83a3188a38346d18dc1181e0b2c6a382b9118602d44394c0f8bde00d412b8259181e3804226805300fa19f4946930aa46f33b41cd83ad055a14ec2a681e103be35b425094c3043200945fc82211bba0e8ca5882cb263e48da6b6c39b075a0ab46b694c51a36530ca598c452976368a98fc8a7298615340ef854303c212246f084af0572106498f8d3aa46f52cc6224d1b9a3652b46224d1b851a0a4468d4c7798ee0aec15b8d4a98ef15342a1853b0a92317c15c8c769adb0e6c1d682ad0a9a14ec6b69237186137761cd83ad055a153429d8ddd1ada30c45fc9237893e341414994c30912358a5fccc311ada15340ef853b03c2086401284a11ab6106424585cb006a357c41e923711de109c04d87a917f21c94a5c5237889611346b4826517f137761cd83ad055a15340ef83a30a760784a5a8ddd299a0b24a678219004a128420c94d3185e307c61c8c3b00ae48dc225844d188609945f754d38522) (ReplayFast.packedGroup 6 0x12c039807100da309c2a6854318c212d2613cc6b196a30f469d8c270052028c15b923498c3006467686270bba006c30185bf00da01c4039804b0d0e318462f8c55183e17ac014807d0e361c8c8b487f72532184463e85c50d3a31ea630c073184e1c6c8b492d71995309e9cb8c26986301ec0368c611ad230c46b1845b272e1c748eb93051ab54dae8f386f2a683474c379472f8e5e34b295dc5930df149460c381caa48b044c03d523f801600f403d42fb83be078417d523b80c24d1a3acc5d106021d6291bc029272e028c91ac0e70e35485615b81a906524ee4922823c9bdb45ac1124de9875a0e6c0ed81e101b2037402282a89817077c0f0821b00e60092382c5d3007648fc112459f8a9a076c29d849901b905ae0ef81e11815039e109872b22d2090411e80e70b3e05ac3824dd588b617ac9ce4db3856e25aa6d0c451246d346e45f94d31b31345e6b18de1253e34ea61cc56507921bca615d16107f125462279234926b15342a184b4915b4e8c438cdc105b91d7e15c875f253d00260048144894300ec2e98c3927750bee2d485ab004904e602b923a80f701ec09c887105f6097c6ec42fb80f604e410d88711b32171c61e84a112a2189c2a6853b0936333c1d681df0736078412d8257054e22b47c1937523f61fcc17d8025083216a46db8651089617a4339930a85f73e0c6bf839b075200fc0478c9506320bec4a948718a9a14ec03d81390436126c66783ad03be0e6c0ed83a903c2309c12f825b04ae0a9c6158419004a00fc047809501260c6449a8d1708aa21c4647892d124204ec4a94d179b42345c1468d1a985730ac6d08d171b7a121c01a828d0ba608942248c39a396109a615c54d0a8614ec2a48687183630ac982930f0f5217a438893a3262530ae6ca8d0d0bd24e8c2e4936a9837113c22a8d9492a301ec09c8ccf03be076c4a8825b04ae375460d8c2b1886312461c8c350076172422a92d50fe647ec113921105ee308401f815c9837333c03d813912a2096c12b8dd507360eb4153854d0a76126c2a184af04ae086c2a681df03b6150c0f081dd083200940478095126a12d408882b31b66346c22a8c1a9bab30f46cc8de11bb235fc7c19399089637546db83590dba37a26d9cda11a1a369c9c88dc12745328e20c84ae98370a3468b495180f6097c09c48ad987a0a347c148719b6630e209cc07b199e0eb41cd83a319460a9c60d8139059621c490a8c2690e3254445341398272333c66f8ca3115a37b44384c1b827222b46518cdf199e306c6f688ef199d306e43888ef99960ae467848718a9a150c29d8549095a30ec9898dbd27461d6c3d393051b2904e61cd83ad19460a9c66f8ccf094223bc4388c770272229446093a30eb61e9c98294d0918331cc15b8d42914b340415b8c5c90e323bc1d183ad05920e6c65182a703b6306c4528871016a487c4604c1b99be333c47783a3075a0b24456839b19460a9c03d84a10a9a077c29d81e10936494460d8025257625441468d0d08aa345a4a8c08f12a14aee2a685431a11494647783ad115a0e6c65182a700f615340ef81db0a76078424d8c1b24a20092684d2cf096923be1d6839b19460a9c66f8ccf094215342a1853b185e307c25a849b187223bc9679239188523be2a6853b093630e49678455188522b6477842d07360eb465182a719be01ec66784a10a9a14ec68494c51bda126c456844f08923682456c1db115a494604a808f126b266c49a80b512b122b60ef81e1004a22b4663828d013620b2456c8ad242b0a346634ded89420e6c1d68ca3054e04e2684cc2f243e30e42fb844926ae31249678c430d0e4d02477c39b075a328c1538cdf199e12842a6853b0b5216dc24d86510ce623bc61c8c2f089217dc9ab8c49259e4d0462148ef9a1216dc1cd83ad19460a9c25085a90a9a14ec24d865119be01ec1d1940f11dd36ce1468d0c91df16dc2d48651085a15342a181e103ba0444257868b1b66121c22488ee9a13153421692509947337c0f081df0a9a14ec24d821900f601040128c1b184e07840ef82190082009466a8487089220f4477c09b11dd306e20c8cd89817086402080248fcf10b4a624483a56e34ca03dc4a1199e120c3f3807b0baa153429d849b298a189c344864c97df040408c4b67870609a252cc5d50c4e1a2432748eb8baa1a2490a442580fa1c748eb92bb084d04e690f92ce80f715340ef81db0a7607846218c0b1bb236f401484510826014c60d807b051a345c10c849b08d6368452c88eb11de02cc0128047193204e438e807c8273475c3848139084901ee6218c0b1bb236f460d805308a200a42a681df03b614ec0f08bef1a2e086424d846b1b42296457d88ef004a011c11a8c9916ce04ec0a1807b0f4210925f7c05308a200a45f74c1b890e36825f7d2bb27691f9e2418ce70fce12841d6839b0baa2fbc313868904b20a9c90f865097df1f9c12e84a10baa1f9c3058bef088e533c5f78c1b1b66115c6f64c139b3a115c6ea4bef89422fbc22f8c130d1e37fa609c54d0a76126c3f384a1075a0e6c12c8c05854e194a5f7c54d0a76126c66784a119462fbc6028c1317fe19fc24394c31781328e3f38259199e0eb41cd82a71946204c6138d13051a2c02651cb01184e0a347c18d1f1a12328c686867f0352121c9c78080a9ab182ca6a91f50202)))) (q (q (ReplayFast.packedGroup 6 0x33e464f833316551d762fe8d9d18260144022802719da01f438e871b23ae45a494f875d084e344c6fb84810e0a0a0c967475d808a33b42cd85d30482347c15982df8c4e0af6344867082e733b4073800b00f601140b98ccb057a0b7c12e875c8edb1a3c94e475d9b3a344c6c187358ba64eda398c5d326e51af635e8925027a24c235ec143027e247a16fc00b00f6010c64142bd8bfa002c2a6854308be383412e94d5096905ce0b9935101ce002c03d80450086009c22b8c13192a3e0c409825d0ba632d46bf88730eaa4dca0b9c00b00f6010c6478d3302e60af46ce4173801601ec0218c8f01ce111c0138c132082138c90288131b5e32b4027887302461c6c39a817304ba0cb46bb40e780ea039c45f8ce6857b068c0d28d2a83a70864022802481cf339c0e980e7005e3662073c1d31b32039c0e986bd057a34ec0288d63095a31aca6487e8857b039c0e98d6300ea37842f2867d1a76014468d40e78d7a106460580e7008601142e388c103a601d40ed82bd0e3a475c8fd8c2105be12b47c187d905064e9215ec4191816010c02285c7118201f415e84ad05bf378496a8cce857b013463541d38d7a039c3b68c310016010c02281d3199e1a1c15e84ad0e62171c46092d52616347c64d85e7276e384c6c5834704a60acc3ea87a30f521dcc392871105be020411383f303461d723ead2d5266638448fc87d49183002c3f987f723ae47ec391842900fa020402781a311823204a578c9691832304622473183ba343464785c91b4e179430887f30fee47ec3919211010221cc6bb81a31ada32b215ec687008a010c20c8ced0e6234346478c670b92013403e871d0e4647ec3fb82270c220c042f385e51b5636bc15e8da68e631a1c0228043083201d467681db18824864240811d01ba0a0c62c871d0e4647ec3fb87d925aa4c2c64285e726661cc262cc07d009a3162620c1dd0f52475c39287f300fa0204985804d009e068c2f38c5518fa0d3c94548c1827e089a398cd1f1a4e348c15ec6270d3a176c92441d39862002c3b686bd03a601f40408051009e068c65294af1a7d074e0738c31008a010c008876d0d7a02c439187f718820af402881d2857b1c8c3fb871d23ae10646768d2d1a66230464486870c4e180c999930b1a9a179c2ed8d510d3a16fa0e9c5c90e3a47ec11387d9077e1c8c3fb871b22d2074c9d78dd5261a19ec13a82bd0e6131066868d051a02171c34385eb0c2130c63b686bd0832077c0f08c0b188212046308c6900fa1c7438d91d722d230c490c8d0d1a6608643f4802500da319a634c1df03c2012c028802504323402630c76d18821af420c8c0b18c2120438e872323ae1fdc6189219275e34ca620c6bd0832302c3b680e703b6078406f828318821f643ad872318c301f4621c0511995310667681e103b6037c15182830832302c6828d010d0e01442f5875f00fa347c38d872322d21fdc3f4930b18811db635e841901ce01d46768027005e00b40158c0b0ed931062568c668edb343464785dd054608e4187826e8d7b039ca62876d0d7a30f60178cd48d7b1af4a608db69843120465c8d988d7b1af4610871d29993086676854d03b6150c29d854903c2475c8fd8cd52432120406f828305461f64a6093128d7b33b4313800b008a30f435e8481018e30848eb8cb91b2a36646868687273d30f6022800b0506031461091fb0fb2331a610cc210f5a4b6c66c4c2183c207740298051009a34dc63482c702211af6022804303ba1af438e807d0102014c028804f034636546498d0f1a6e32c42e393b71ada35ea35ecced23f61af464794e31a1a19cc2e482270ca20c042ed8daa8d7b47ec8eb8ced0b8e10a4a608c931a1e4ccc1138dc905ee04fc2ed80810d7a1944391869d0ce61fdc6e685e726151db66768d5f00a617a43b6807d0e3a1c8c8eb91fb0fee308461894ad0c2219cc3294c318902358c90c8d5a984333b414182a30fb23412422c28301bd1db60178d5a81cf01ec0738c3100d61db46308845185e34dc9c28d4a908b01ec618806b0eda039c63088451bca17ac03d804b00fa1c6c8b4930d18420ae49198d5e984317ac9198dc4908b01ec0258d691886350c702802918811db603d8c3100d6039c6d0876d1b7a310c6a18029256d1db60738c311b4201ec025800b0eda1d8c391807d010200a401581a3296230823b6c0e7186236843b685e91bca48ca3b6c0e7186231cc6d0876d19da01ec034806b1a6e32c494c8dcd0c0232646e8476d80f601a4035804b056603e43b68dbd1a6e3764986476d80f6012c209876d1886350c01485f727011db603d804b00ea076c61e8dd9261a34b46178ca50eda1a1c0148d01108a24ec4ce807d04de11b438d871f23d61dcc64482dd0246536a6ecc07b00961d8c3918de500f930f661e8d3b005253249864da19b4237642298db698e7379403d80e7186201ac676868b1ba237c463992b71a8537c62f48453246532e62e384269933189c345867098c331842298c7388a23762630cdbd08b636da62ecc5d257a347a618d34701cf01ec03a807301ce09b2460cd431a964b5469940e780ea01ec039826f00da01c40258c3118c2039c639845b18d5039e03a88bf188632e46a188c10052028c0738df10e3647ac4398c9898c301b40388073009631846218cb918e6350c460923698c3) (ReplayFast.packedGroup 6 0x154c26d4c93889e4a82647c5e926f9322622a930e990b115491c4c8180a2491a32bc00d0cad31f62b89188884b17442124c7781f251da639c575295531ae1e9940098d30f049f54c6787a24ffa173c0572555076610b82e6824f07640934c3d878a30f2631c57925851f9e1e487e698c300ec9c44c5f8c02326262ec071295d316601c933298ab0f549e24c4987d24a3a622d0b70db21b7485a47d783b61f5a610c58118411ea62ee87a880e701cc8594c4387d2522a620c555097e162261ec563295130ee2b183f9232a52a261ac5590782161c8ea949c98630934030826c985f0f242b2874122c6079c9fc916e984f157409e83c903cd3096123927698430fbc087820e983f0f54a094c1b8192515a609c24b0cd246fa605c3d103b603248c1853903f1251e0b29150926b15c4492c5590b0d23be0c9932682bf057c10048eb874223561ca82a88013028c0188008918315d40b38200917f0b5c40b48bd8dee1652452c581112b03fc8b2487387d64ef242dc17f07da0d42422c3a7072e08ac154483987a24f8c18d47e9877a4f7a3f3c56503d11f163e284b48fab15ac0fb47198e32080a3e2d26900da12ba3d4c045054608e23d1c5db29651d86028930c8e5f018c09481b50339074e0ef81e103a5150e27b86d0887b176c95a44258602089a120d2e504810ea603481a085bf0e14134417380c2491200dc01b19c505ae2e9843c803733b400d841905be48fc033846118160bec95f807b02d60ea40b9862108490ea616f801b00ce118420c923f181607840ef802502d601ec67692bf088a13e41ac83a907460d6c397854d0a86044c25a88eb19cd1d76066864c8e5f48fc306842519aa337c0ee809708aa225446a885b0b37059464f4425813e0714135401b80362fcc212923f2476333c3b0875d00f633b42a68543095e12c4080866b0e5e166a3b0c1dd0a9a150c0f084b1248a04423aecc1b1b6e112c6cc4425884a339a397c1db03c20a8c06b459b83b6078406c848101ae0a0c0ef859b004a1d742e3843d0e5e3e0a3aecd990e5f1a1c425459b83ba086c9a392690566166c2e4843d1b2a120c699459b8a9a150c29d854926263404241c05f0f5110f601d87a2884b006c212846517e5109667688eb29890b7e00d8bf2857f00ec2e9822482e7076c0f080d701cf192406c401b99da039c00d844711d6531400d841902e6302c66783ad03be0e8c0f082bf00da12b49a88d47004a0b2c15c88c6857f006c2238ced01ce17f42ea8da31269006e00d842519b1006e00d8ccf02e61064605843d057e310c66a8419181607840ef802504320b7c017807d0e3645a494f84ad0e5d0b7e16f8d32857f10640b98c0b057e01440268c5e857f0e8c20c817318160eb41648ccf03c2077c21e8025043249d400d80e719da0afc344848318ce34cc68682b7005a22f403e84390e3645a497392ab0bea36ba241c219083205cc6058ccf005e01f438e871b23ae45a416f848309024e2421388a52765120e0b984191816039c676821905be00bc03e871b22d217f466785d503b6078406f82830c421c1421c88a5048208f42fa83250da6349a16fc1db03c2340424182df0e0910f600d80e719da10640b98c0b199e076c0f0804b00e201b421e8c77057e0a8c13180df09021d84017807d0e3a1c6c8eb9169084e1d742cd876d048235523b0ccad1a66369c6bb85f1248d1d7601784270b36173c1208d4c887b17f42ea8689087a188215fc72f057e366468b802f29911cbe0ed81e11a3e369c016870500fa0a0c38e80df23ae4e2a15fc1db03c219fc15f828301be1204241929f26f61d82241cd011a6600b46ee9388857f1d7c68087051a65006e67680e70a9a150c03d921f057e01b400d924b1a110afe667842500f6012c67680e7187600a403e871b22d24d1c0358d37253e1d746e2401b82e6333c212807b0906487c025801b01ce01d41d683a3181601c403682c90232379403e871d04c60afc6178c25183e485461a42bf87520e8c1a881dd0e5e34cc6528c5f0822121c0518839128e0afc4c4472f8faa1cbc65687c518a91f566bb8c630f8b121c6d9472f87460ea41ae8329242a0d4463384871311120e025801b1b6e302c038806d184d109661e87e70e5e10b467680e70baa150c31386890c9a193c240828305460334212927f0f8a014c38284828f8b07840ee82c700d60442212c053084a3432397c42d19da039c03d872f0ebb189c34485f90eb91cbe029807d0e3648848b48ccf01ce1f5439792330b3617bc62493b504b23172397c42d0e5e31dc3e247d580a601f438d916900f601ac678929f19951d762a685430eba19c23d1c427239608923aec10d09610b7e240884482e7333c0b994c501ce1d742ff817319da15342a182df058e12c23aec75d02e6002c03d8045004e33b407383ad03b60e8c6998d011a6e014c22694c50bf20b7c164810100fa1c1438e828323ae4e2c06e475d80a205cc0138ced01ce1d74a6285f905be0acc3d187a91b9a17d49c047a98bee481a3d1cced02e6039c3ae94c50bf200442ea80130c4e16fc005807b0086009c34e805100fa4adc38e8d95192652fc6e4475d8eba113422b8db68ebb38046ca4173801601ec0738ced075a0e8c2fe817304761d74902881308be383416587a319be115c66a47a387520e8c11d835b11de)) (q (ReplayFast.packedGroup 6 0x216aa78c3c129e154c6098854e856b0ad43c4552f82863c22a96c2a70c4e177432651c987824724a72552b803e006408846e38d8a1b8aa71d4e307f554a631882aaa7a70f7c9e955278d5e2dda069c0d3054d54968d88794aa470d7ca6d52f3aa464bcc5b1552386da0d8c5c3552185e20d4a97ac53325e9547e12383eb237d547626886a8aa371594a8755198dd20bcc1d95517803a003c06c5433803a0362a03c6b50aba04fca0341758df24ff20b8c3e52865001e0ba800702e1545609f8a66aa270f0c6735511a9ca46cc9f9550f86d64e24634550d845a024c138550b8432086c13551c982864722a84c03d01b1541e2d18670a3530fa48d4550585de0d52a81c3e92a030f3420554d78aca535aa7fc3d9174153f61f39432a9f7050c3598304a9f317f42df52f386ce2d62957c04325e64abaa7bc69d29221b3aa79d4f310e553d6165837d29e70e9c61247438cd651f232bc6570e8553c68d6879529df0db41fc54ed85de3092a75c24f059153a63a488212385539e2ec82aaa9af535c8ce54e58782157c0a181e6a9c746b43ca541b8aca050ca0d54e18f2a536e1ec83f8a3630f242b2874122c646c2682c3e11a0946c63f391b10de51e163a081e6867305bc2ba83390f0a0802a6cc5d70d7147268e48304a9af207c1ff8c68a62715941e493130fcd535600f801101b1534e0228043063153465d092a18d8a2fa206dd4c52542036aa67c61f04e1533601f8268a98b005400580daa9871b4486650b7846242da309c613087611aaa60c44718c152fe37e8fc4a9630f2c92954af8cd64b0a5ecc63b17b148fe2be923e852b18dc14a480f8bb6193a3c3c787101d52b62ee864e8cdf19b433785be83fb1c340fe45ad8b5a193aa55c18f03120092699c6e91a6552a60218045063d352e29b847d1a9546de34e91b70d6d4f5636293d4a943133c2a751eb87a6054c8f5545387720fea3a7c74f0caf1cec0d6459f87a6076c2b5935d0fae195c2cf8ccaa87f1aac09b918aa7f712d4259847b27f550d618c85df06391bd6361850c852b0f1c14a927d0de934261748d08a8270a243865401878e4f7a9ffc26b04e201948fa53f9807e055a9f5c5dd2381472e0a891caa7cb17fc8fa53e38afe083a9e4c3df0f114f168bc83faa77b49a40059278a77745e48b753b9890a31829dbc3e922c94ed609e92b4a767160496153a98c0e1b3a9d2c58122d94e7630486cea72f0fa48d353138e924c4a9c8c3e3159d4e3e0b081aca7171f1c26d5389a32a0fe29c2c6c50996057e2ba815ea6eb157c9ba5381a4d2002c92d537d82fa4c429bdc55f07764dd609e81e6a6e7060ca1f430b874e0c2c154535187a208d4923483987a208d441c534f8c0a19c28bfc53f017e02ba772c3c922fd3b46772832d1da14d1e23b92e6a6671be4206532785d20d42989c8210de94c3e2c0930c81cf039c153530d89de01a48b252ff87a2054c06781f0a5ef3e3c76c82c11f5d483e907926905594b9e21c92e58afa12ba96cc03d013d15362be854ca57f17ec36752b5879245fc3a49434a5570034088430986120eca90ac58109de48548b24839807a0a9a11bc23710714a86007819ca4eb0fa48ac524b80ca4d3a394c5d50e5219328f7c27723dd46061f79180995b191c65651ef87de47ba923c0cf054d49162b084890de5365606a8d94a47f4bfc282523b87b20d941fc52398dfa3ed291bc3bd0de148d637e8cfea3df19ac8f752338e023f1290fc22b0555486631c8feaa42b05dc085462f84561924155427f84fe18ba2a6c54d0a09481e30786e6a3f310e423451eb84620c628e5c231063d42de0a88318a167018403481c8a13706f427750758e063ed2709c439096538462c0866b1c2107f63a681fc9c23043c9614d77843e35da702c251237d30860c08c209c03122c84d4df7a3661f9a6f8c14f285537962a891769abf05f497b4d55877a35541fd434381aa357a085c10b068537862b286f29bbb458c3794dd9821a4b626eac1df05d646026e2c565079237140f34dd18a26073a081c1090205373611a8151063d372635793c88443088418c4dc5a36645ba6ded269001641d26dbc6b7063536ce35b831c9b5f052c0a980249b571adc18f4da7a32a0fea6d1c3dd06e230ac4604d178c3e345a6d0c5df0d6d36768b08202951f0f6c1ee8a8e9b3311842584d958ad64ba26c5c3a707320c6a081c1030049360e0a480248e7b1cf43cc4d7f8c6e2c1a6bdc5610aca297a317c47b0c5d35de17580249adb1abc3714d5f8ad607e26adc6ab0641167e0a580248a9b1514257449f8a7615342cf849e9a9707d46a581f681db468c07683b295470f741ec8aa29a6f0f6c69b4d558f2a35468b187e89a97010c06d4d4783ee07d402190749a8746541fe4d3f845609b269dd20f24d2464269bc3d9166134ce17683b29a5b106423346d38b4e168c3694d2b8ffa1d5a651c41b1945349e11b82aa8cb71ffc32d4d23803a067268fc6b7202d0a0631a900e815702ac1404d1b99fa460a183c3070765345e123809d04dd344e2ba82029a1f0f741014d0d82ca07f2684c3ed076534160b78575040134061e8822b27c9339e31a94528cc7198c33385be99970f4c0fa4cb5845609c2658c57d096932b61e88237194b09dc15446658cca19a42df4c9b806e4ea264cc0512429325e1de94a0992b) (q (ReplayFast.packedGroup 6 0x263a006c5830dfa24dc976866b0d1a00341c0917722ae572c9774937a5da199c335868d001a160c49b89650afa49fc37e84430702455c8fa826e92cb160c37e92ed0cd61a2cadf83cb0702455cae99273127a07542ac83c9129e161c3f087e322be1d04a438c2f12ca1f9c4b082e307c6504aae9c573129d24de2c186fd25da1a34adf8381196a24da939c557127a0f24379881f0f9a24d44d648c187ba2302037c06f24e5521e3a087e701620f4415683a7185d457661787e7074e457249bc937129e57642b99486a5db4bb47d4800d0b064a6c25952ed8b06574c976522587ba4892976c58325da1bf2aecc961127a30f44d252eda5da09bc00683cb080a56e425952ed9f5200342c195d11026117caed95d9038e05440a485172b364bb2aedc5832ba657667d4800d2ba2117caebc5830a3d4bb620c8cb108864bb21f8c3f1076557562a0854b0969574e1c086fcaba31a3425955cf8afa1412ae6c07108891d2e3a58588a77b182c2df4fa99f524ef43468fe71c7a3fd422d899e9f534ef4335868d1f5211b4ad491572b97478413755c9996211129dec00d09663ea433995a907e60f2c7cbc4052b723e5a881d1031cd64ef474755c7878a079a6a5cd4b096157161cf8395063556fe2c0800d0b0645941f486fcab6f122c755555584325552006cfa9001a1a34ad491572b1f4ec413753558aae2cfcabc8ab8a4eb15042a584aea41f15f465149378ab2155449b4dcd88b2436a684c1dd1a1130ee1e28c3a9a771664a4b400d801a0f44ad48dcd24ea34ec08693550c9211dc90795bf00da16627b5c41d0b7616c436785029b9b3dac69d806d0b3256dc0358069021a0034ad486732b1e37349c0c68f04dd3736339958f0b064d949c091770a3e3732ac7c3f30b060e0428f8f969a770034ad48d3b06fe4bea854cdaf03e934ee69d800c9ed749d4ad44dcd9ff23a0c86d90a91ed640ec87b844d26490c2e1e882351b9a0c2c18c51a9877607a2881d1a921ce11348815555843a0aa29dec44b1cf146a6229845921a100362c1800d0706555437e83cb2352517c9ae9159277a563c13795b926a5570e318801aa63f133c98f55558b061bf400695b712d224f44d28961295330f43a48821072151e60c3932692d30e048bb814f2b061662006cfa92b6e160c4b484770dfa0f2c8ab9159073e0fa41f3800d2aaa51e4a5481572b1e36cc13785af00d647d2a3cd1cf0ad649a4adf806b04dd25a62c186fd22ae45641f3896900d647d430a947892d3160c28f8968a95352a493c55c18c2a47d2285c5db0a1619527fcc99f097626927d4c5832b693e5e7d48e3d1ff23e5c0288803857217c440155bf8d1e1262adbc61f2b6e11aaadec13d035956ee4b0897505a62662adbc61f0b0656dcad455b987ca0f9c8f055b786fe09bc1e5846f2536455ca2f91e0ab6b0dfc37e430b87a20c2aad9cbf9114556c65318a032b5f4ed45e955adaae62662ad5c5590aa624e2a6ec5a729b956a62c186fca63312142e593189aef0f4c6bb831d063608646d755a78ad61262ad2c1611b39566e10c959a905b20bc169882cab47534c06f55a1950618ec55e5483818e00929b6c5ab0b72195298fc2eb26d925be2d1931e83ff15cca4181fe92cb2594682896e801b00340058110ab3f07440e781490341380670090aaab3b1d040f44d838086360aacdc21b04d1184e30f826f0c2647d2accc35d07f101260a88048a69306fc0dc93488e971d2c1004d9d8ae6520c100430d87ba3672183c30d060d565e2b88586ab2b05440a4810a927f24fc4a255939fd23ee436f8feeab2321141c18c66ab1f1a3c24e558d8c3e1a42ac5c4450b5e134aac4c06900d64c9a4b4cfa91fce3fe47cb82b912d212ec4b5558792d60b4c4ad55858aae48daac1c1d1038e13e428b4f9b85760adc7cd5581a2f20ff2a54d4d329521a842ed85d70d2155fe2d7957d8b461ada6dbc219043e36da6cac6491b294f161de93c5246d2d9e1158b668fab032c3ea4db78b7a16ac6db501b8fd20ef48cb493f927e0b4c4a04ebd9d7a0a4c80d557b8ae60f7438c40ab87a6076c2da80ab1a6555e61f18bf8aaef0d9c53d55758186047aab9c57307ba521234ec31d0d3a36caab8c7cd0b1536cea1a8db2aadf0da44c24ad3878e2b4a691c0151a4555b607f948ca32b30f48ca9452aad7025c08e556987da2292ab3c3dd159d54a61f188c09bc30f243a091630fce37840589528912b16041f48894a86f091ca1b433b87660cec16455658d76549c84b556386d206c2ab0c5df0d71549e3589526aabf0de41bf82f4a5570184955809e875355541d45247845a491aaaec68120f9556e0679559829a07c2aabc1b909dd555600e80170221554e2568466aaa309ac134809d0c41553e1c18231012609a219cc3e106714f3e1e0855f279d55362ed86beaa8315ac0a69540a9db05e4a76554b877a0d7c9f99549a2f2205aaa3d3f317c90d0e1ea8342a9c70edca71554587d24d7aa8ac13b2a29472617291c8aa8718dc6bf4305876e0c123cec1610f39550606881f2aa7f4fcc587553d877a1bca9bec10b26fa0092a9dc4cf026a0eac2a746a38c0e1a8aa9cc6b10d76405aa9bc4cb083e135aa9ac3e1174135fe35886ee97b34704313950696372c6c31a8d7e96372f6458d4d4386d6350c6345533845a034a42dc24706fa) (ReplayFast.packedGroup 6 0x1b3cabe8dac98af0eac1d283510dd235f436f86cf2afa372a411c2b9165d201621a826119a61b7467d46d78466111c1308257074a0eac03188050ff60d4c36b84f910464c24aea46d784c208cc22388050ff61b5c21a4805846610d43eec7dd089e11546cb47dd9b72112c6cd46d7abf6361221ac26519d108ce130825704ca0e941d5960522d208cc6c38d451ad610d465d87dd1b7e1b5c1ac84611c160d4cb008f968fbb08cc132960504ae4cdc6a246d784ca08cc6f9443580b61f74194929f1b7e08f463a8e0684675814910916904c2095c6978233086a17ac36b8cb726e2361236bd2d70bd61b5c6558c57100a331419592ad047e32cc15c84ad198120161ac913d19651b5e2f59371253236441ac913d1af910d612b8ccc8467095c13096051a5e57e43f991d7086a178c2f582332c0510d612b82612c0a34bc8b486e9100a31c496b8243064a319421a86070a021b5a21ad22122d24a7c12183250dd210d436b8601227a371a21ac4e309f610d46dd4c65ac0a45a494f826118fe31946c684ad266e35f263fd60522d24a7c910808318fe3854256913d1b9d31c640282572c0a488463884331a7131c612b82611a6231c4afe423384ae106402086eb0dd208642df8d350bbe08cc6a78c59191606d49354c7186b23502402c26504ae0984b028d2f22d21ba44028dfd0c0e0d6428087fb0dae0c946a092d7047e0ae4638955319e537f612b95fe900b095c13088051bfa57f402f86dd1b9d57fe66d805f199937f66be805f1a61201612b82612bfe58241d283ab06a6208c6fe8804abc3164c37e4dfd904637f4af08d909bfb208c1958dfcac1357fc12b82612c0a34bc8b48ccd25ae31fc1958c64abff095c13096051a5e45a4b0495ff25ae31fc36e8c64ac13095cb0291692c1208fc666560984ae0984b028d2f2c12354c15c84ad1c2958261d583a504ae09841a988232bc31b746c24d2fa2d25784697482388c213e40dd8822ac0f356436e8d74abc335649628ca90dba35d46b3835909f63584af086d0ac0b098413296051ad6356436f8d730bbe1b748ed8d74ac0b1fc4130825704ca57e46744c75856e12b463a56019a8a0cac1d783a50c060b2c70382b9165611846f955f9abf258046988d790bd64c2c3438d80ac031064375854b0dd20ec42a085390432580435185bf0c06581436e8db0ac0b4b5436e8e14ac0317742ef96010bd61b7c6a75601900e1b7c70755f9abf2580cb0082b32c0a34e469a85c7191e34f2b02c4831b2e4c2c3438db8ac03580cb008d7d1af2171c6478d80ac0717a42f58d38ac031bac40396010c0219c4339930b1b4a317c6da56018dba36c46e785c7191e37aaaffcd312bfb1b746a955fb8dba37f2afcd5f91b8e4b546cb55f9abf236a42e38c8f1bc557e696a93571a6917162e385c51b5957de14782248483015c15b82409d730a3c75c55f5897e18d497655f38c6e18ec4d155f1879e07c2302c5f90c0a09b2af7c05d09d210da120c5eb048157b609e865726e957ae2b39284abd30d9ca6d55e7827a3b94af2d1d51269578e2bd83e909dd489e2e99226a52b00bc2f492952615578619292acabbf44248778449222d5776065849cabb7018404f55d9805a01f2927c5f7249d08a601d82289b4f369c8a955cd962218ec5e855cb933a12ec4d15227a44e10aaae4c4c1133556fe0b283e11b3956ce4059236ab3f0f3414e551d877a0b6431b941728a5546616c83f6a9df0fe4385858aa9db0d7c1fb549d876e53baa20d3f30d6a5102a43d5c90965345e1be8d1692a301644a8547586fa53b28e5c383239535ee2ab8d7a884b00dc212541387825272336c2f32a3909fe336827ea7270eb400d863107360ab29b5c02d1f050a161e38284a6ab00ec9c9531f8afa51d2158c06905614bb62ab936aa4e70eec976400dab520dfc006510383be5462236c0ff023900362c186fd001a11b498f810101f6440c30a942522ae47d28f8d3b51591440e65a846c846f175c11b446d88da1a34137931f0b061bf48ab93b09f2f13e4ae64e95a90e037a309c3db07b22cca236d5a90796184c347846d080a56e4137446d8c261a3c006931f0202038c44a927308da440c9aa4e8f9cd611547474969a22643b422b8e948c27184c1e583f324e619cc7cb46138b320c0c0068599263e03d407d80e3112a0f2c9398613282610148ab839f07ae534cad18ccb029647c46db8557004a15344b45583878e1bc2a43c01d02ad49cea43868f0c2649caa43c6910c26160c30f851ea90b0f140f45413823e0032309c6130d1a160c98f838304de4ec49d086fca7030e541aa531f823a0032024c235009137761de8ddc8c27160c30986fca5db4e240f4520f82924c7a4b4cfa9290a228a309c00d07960e0444a811f22ae047405280fb0c260744acf8db7241e360a309c3cb001a047c1c08405073e047407d80a522ae51542c1861308ee36dca0991f512d215f42898ca3095e360cac149698a2e4e0423b869108be166424c4613801a0e0408e80fb22ae51542c192ed0c2625a2976c3cb001a047c1c08405073e534c08e80fb07ae029444a855725da037a43fc6af10fd504e6db85af0b62360c6d952ed9b6e038c05295b31b0650aa7d4c5730ae22b32006c00d25da1a347d492738b06259694d846b0a3d24deae9894f0b0e1f848af892b241a))))) (q (q (q (ReplayFast.packedGroup 6 0x210c4818cd71fae335444ec5910b1e4632430c419083616046ae48438b5216ec35b86af1fa521060c985650832106c4218d530fc6161c42e856f0ae6144c430889d1082357607f84b0908735743f18843121935763a091631ab935861e5840a998b33144864d5980ea11aa662cd3911ee34bc3f188439086064c9da8cc50a2621aa662c565122e21766ac85869087064c28a8cc5276a21720c9c41908d2064c4218099121a21869da886a908716ec2d486b7198a210441e86af1a723f4a0c9c419032611a448193b5108602644304cc58ace3312492c4891f9d064e0c989250fc61d048b18d531abb1f9c8b78c39016218c424e86af11f1064e2b785731ab2528c20c8f6b0326228a6acc5711225354e1e48d458e82458c92287e69a73121c2428cb69a6346cc61c4d2f8e82458c77284d522dd334e35581371b89331620d9497093633063188cbb816232de6fb8c3899671354215463d88b6171c01784270f4232ba1a0c34125d51676173859d0c7932be026845b00f9329e0278ca6995717243084ca7805a06a403f4c91879e4f6263fc3c70c6e155c37944a1890e128201ac5cb006931e67fa8fe7089e3f6a638c5cd2bed314e2e48c8e983b189ca83864c983300ec2144c0f8792465c61c4b4985722d22606c5830df1300e2a085392bc1300662986dd186d101e02884069047208c21348dd8bd61a1c46e4bfd8a9615049164bf78db230641a48c0897e30ae43b048238f4252ea2efc6d91bd60d246eb405980b24b6a2e2c68d24e9150e99f91c50bd21a049854035806a208a25cc053005606ac03f43478dd218241a386ce886710cc228844d1b3510ce6038449180108ce2a0854b0971020e119808304aa096410c83170bbe33a467b86df19a508ce1198cda862f1bac3748419277908ce18b823301060964606825517fa1ba421986df0d6e305a219c08304b208cc18b8c0d04aa2ff42ef8caa862f0c5c041825919d10c5e22985e900a6020c12a83171af210cc2a1930a886700bc60743178b8a020c12a8317086637ec5f881a919861b7470b850589f614125f8c45300a64a5433988051c3110ce3748da0862f17146d68433034606ac0d48c91062e32ba219c4530bd2014c21994df0f65171604182550b8a1b7c6bc45c58106095422985e900a649bc2e245058dd214122e2c5e926161b7c2a1c673194d141630486cc86931ba463f408381063332191c7a9023d020e60e87f122d208cc04185c517f614145fb8c170db230646048543064a0d241918bf08a871ba42a191af18064da460a4c1d846617146008233010617145fd85050bd631c460b8c090dd21b6460c8c1d18f2112c6018c7f8c0e13dc3664c798dd24c2c96a8673182a1bec1bc91ae98e32fdc04148d78b8e116463c45c581062fdc46b91690fe21d8c39185050b8a31c422d84591b3531c62f5861118e235743438d9a98e30144017807c91af014428288d708b6114c6b292d7253e31966f18db9095a31b246bc0830dd2235c67b850519a2014463f87f323ae171494f85eb04860c9436c8c7118c931fe2e28051253e17ac12183250c221a1c6f386d918ca00bca5d871d23ae31c63578c7898cb1ba46d891af1b512fde37488d691bb184494694ba91af0c44ab048198c0636fa282c08304c633a2203c6790ebd020e6598ce919a608cc1d283ab010618542fd861706a614141ce83a5100a101c5c583671749141610c85d9196e20146388dd2810708642ec8cb717ee334c04182330dd61ba42df85051b2e00bc40c84571b71206637488190d9a13ec6dd48199a7201446e794c924a914161d283ab0a0a00bc22688dd06a620641d583a506a6319446b861f11ed235e4028d56903335d46a985f71032187c64593571c29206631088d706d2206470d82b90d1a385246ec505089a1ba436686cf09c613ec1928d41260e493a282c6e91a6a17dc46e8db10d9a1b3c27184fb064a141495692a72971237669a83a507561b0c195835311b92fde6598cd3010608cc10c8c0d0bb22fdc65d8c0097ef2fdc5fd83af074a0eac2fd85f906a630641658c7f182932ee65b8c0317ee1ba465d8c191982141427d86cc998317dc02f86e90d9a4cc43674cbb98062fdc19587af180611246034cb78dd61ba420c94f8996708cc306826e8d4710643514cab8dbe305a653c8051b25322e37586710566120a411c48b084d1b5e22c939a886b488496d408387560e941a882330a82151c13784350dae178c30a85f90bfa143404188051c35020e71383a507560d444118083075e0e941658d611a72371c63fc32b18eb0ae45994083875e0e941658083194e0cb42748b9e8107020c19587630f6257bc6608b33057232a2411c3af074a0b2c1d583511ab234c46558d7d1b1a0ccc274882298e336d42268c1c8daf08641d583a506a208cc13785d9086a1bac37485bf04de10641d583a506a21b5c47b8c7118ea30646e7844d1b6131d646e832b066632aa638cbf71a72113469a46d788320eac1d28351088e187c36b88051aae386c632c32b11b920161ce83a50fbf101437d46d79a6232ac6be87df1b2114166048dbb089a367a21ac6e9257d08ce37483a50756095c1308233086a1b5c1a888052752141262bcd9f08aa375a282cc5707560e941a885410a8e14143684c5786b20eac1d2835118ae112c6bc86e90dbe) (ReplayFast.packedGroup 6 0x18c400988f70036197446488c3092e46342be85169a63107420c935298a30f3c14e48c98832107420d84af0ade004c48b85571191240604c811e919331442c348c3883a106493a48b581063e0c1478d6490d722d4326441d883a004c48b48618aba132c09f9440908303f4477443586f64bea20ec851083a210434688c3086a24042aa866b10c221ac46483e31145244e08d80e317f121ae43088a30832106c235809910d62fe46ce80e302ce12c42be89129187107447b8435120212ec7f9868d1185210620e843512023fcc25d8851108223da48ec3cb1b2117be63c9412886b17bc240841d0ce6106420d81931bee569c34590e52202447c70d85e90b8e4c2c9bc87f1000210d2445c5c700764de2011c0fd004517be2f7888b1b52214247dc0b10235221624384851d6120f641e8885228e1b6c85f48858db21b7c866483da196453436e914490530e147054765816204622dbd55f076516c67e495b71fd516a606691f6883b10742d885b70ce2106420d885102024bbc258849b0afa15e405880cb019a245c48988b9111624d41e285592b3a1f8a20ec0130b6216dc338841d0df2245c2d4883d1fe516a6414841908360404258856f122e155c2c385a918a2103412e8800883b245c2d885b70ce220a420e883d0df216a41f391df032516ee04c811c8b53245c48e88e903262214451441d91f616dc2d88671083a106437c9101223e17a42dd85a9225d16ee20c9101056616c420d85bb0d9a1b3c271857d09f60c9421784b11ee61ecc163805d0eca091481f45a98b5216ec36c86b7225923ee48b88fb1a621be470dc41921ca4404225911e91f7130425d88fa9c33200412d92fa9c2f0f1414881e88327064c4454c518fc6458c628484b81060ebc1ce82a89053106420d8581021e12c220ec8291096107448b891d120212fc7f3484b8b6e16a420d87470c9e569a414c65d11ee1064234809b032620a241ec83d1095382e1e78404907b12fc41e4e07877a339a6fec3bd23a136164609161298d35f60b38f4a9187361420c8fc91afa3f62442c5570ae61c4c2db85a90c9a155c1de92810de6339c16b88851186371e1ea8dc69bf7572c25f95c89bef106c34495a69be71c2c1fc4dd78a323ffa6e7d3e90fc5372eab8881e9b8f03248d04dbf8abe1acc8c54dbba9ca503426d42b585ca0ad26d4c41b0ad6032c24d4da1a2f2531a6cfc37f0819364e2b580cb03f136461b9934a99eb0f2c67a4d878ad645ea6bac44d1c7d35763578d2a86730b941b186c5067134b61c0840c9a570ef4a0f4d1f8786464c9f94845908a319a67ac2e906e60c7266cc3bd2475328e61e8c79a3aa162a458c7e322c64fca20ec41d1162328c2cb441d883a165a628c901072222e245ac7470c9d22c632e8d2d11ed221644288fb0c7622d2442c6350c6e22c243fd1f504d921e61f493a690030f9c917465d90f2106463c888504be314432e903719b2577c33988850d1a1a3c43f880121d133be29981f499b333646988ff499b331e42258fca991757148ac4c7988323f6a628d0710892415a44ec28d1d95221644290db08964432442c44f0892439a43fd111089243aa43dc03b244d21e620c88791cd639e42248e8290f3106443c845108ae434243cc41921b6113487b474b8ae60f843a54543a64a3f0a20ec0130df1008e1f791648027064c2db85a9083231e42a18cd9083a004c2b385910ad2193443d8469110a18d47e78feb090e3ac4414811325dd004e0c98c790a86336420e85a90046004c2dd9213113a14541d5839d01061adc37d8cf710fe07d40ad837f0635107662888790ad2107420c8cdb113a484a20ecc510b6e16c420c841b083a15e42a79275096219c41638c8b1999336667f8c790b52106c2dd841d0d6e405c43f856919a9150e0c985a90b76150c66c856910fe347a66cd2850a8733640c98c790a86227420c846719471a346514cd998a223da651c5791945150e6288419083615040418cd719fe336c6648ce1095e00ec346868b19d2150c6774cd58af2153a63cc1db0b5216ec43f86b719e9314620c8cd518a231e46718cd9089235d2628c41919b6112c2248c5119d131e66958cd50836107432e858f0b22153a32ec4190cba314463c4d2b9aba35d47ff4cd599ae3f5c66a889d1f95064e2f78fc9032617bc6288d2b1afb112c7f44d2b8bde10647ec4c5188323f647f98fc9089a111c2d885a90c424c843478fed1c763e9c7f5826504be172c7c18f950076017c62895f68cbb11247ed45ef832636146ae84191afa19cc346868f0bde115c69c84491fbe38e47d28fe10b9609947c0803b051e34acafb45ef9b0a10647e38fa31fa23f3c22885ef0c4a38dc12f8f9100be0ae432e929e9b0b10646c28fc7089e3f326c2c44908aa3f726becd310325357620c8fd708923f92698c4470b6216a43104d2b9a564b02481cd311dc923e6174870d87a250aa10bc37728f1085610a82170e19210e16b91fe832723e46ae89031086064c95a89030b5216ec26a86b71fdd35760c98d5d1aeb337c670889d1fe535760c98fe69a5f0f2c662c2e906e630ba47cc1930b16331447c87e30e82458c3f38c39016218c424e4cc5908633143f1874122c61f9c2458c38998b064c2c548f98326162c42187e31a5e23e2421c1931f91210620c94ca832723dc66288410326)) (q (ReplayFast.packedGroup 6 0x9a224ccce9068e020c1ce83ab09323e6c18d4499893233a23b0c5d50c99126667f83470ec20e941ce84050df61a3c29c854b09321a342a087a3095d1f661b88dc88f47020c1d7839d19fe1bec34782a90d1a152c2fe8067290e4a4c1ad8ae68ec30e941ce84050dd20bdca6c87a30df6004c17b8761038200fc37586e90c2a186c2df802102b51e8e1d2839d080a300a3b0c0830ec2342c69282ff190d1d866c782fd060232322e5c5d50b950d6e041835b1a0e30cc1498d6e8c030f1c53f45dfa76a2f122e5c68f0c9d171618c86b88a8f0144aec449b813e00fc0fc448b86fe1aea1a3c34719a110ce9d191fd275d101e0418cc919e633a49cc8c2886b7020c1ad84071a390d6e147828d188d0d1e1ad8ce9068e33fc04186eb08663e0c6cd803b0ba6122c6f185e50cfa126c2a392d511161fcc24091fb0caa089c2ed86b11bcd151e3ee86e90bbe485c6f3449b8cfa020c7c18d9b00760a0c3ec875723f61dcc3f992d508b2301c12d8d3d05720b72245cd9b01063e0c375868b0916301c22c85470506194c5ec880f09020acc6f38c610f3e45a43b0849a8a8f116434580831f0600ec375816b0fb212043a98c1d0c9a45a415985db0ec2379c24dc6d90b95122e24d86eb074a122c2a385ab293e470432684ad050612043ee816a8937020c1d7854b073a14e424d4433868e33fc04183af0a960e7429c868719ae11542e284330d1623cc2a3849b893630122a3c601075e0e942458349002600f41d58547022602949a4809e8917122c5ec460180ce2ff2219ccf30ffa179422a86870dd612844458cab09021fcc8fd82bf050619542ed843326b25752219c5c7007610ca2e2ccff068e335c22a85c70d0e020c37583af0a960e7429c85c509360a9c32a86530bb61a2c300802f0f46179496a8c890fe630b4219c433189d1e8e0418d210942312a300c819182917160098cff06b60d1c66b84550d0e1bac2a586e90a8217143008819182a1a2c3d1934f182e0b1c5fb84b09033020c5fa803b0b8e1bac2f292d511161fcc24091d723f6306415f8227050619542ed86b3182d18061a38cd70c021ff60418cc88c0333fc1ad85c508aa1a1c5e58687005e11542e386eb0d1633cc2f292d511161fcc3fb848123ae47ec3918c19057e089c040807d050604fc02786550bb6004c10d854b0a8212d40528601193a330c02191668c03475c3598c188b8b020c136448b807a1bac2a083a50ce23074301927f019a018404f955724d10d2612d82c8868f335c29c854b09320d6c0418c09068e17841a4848b0b8a3e0c6f38c4d0bbe1f722e2c01309161a0c04186eb0dd2121422a8bc1189a23b43488d250b7e180436c8d288917004c04183af073a0aa437586e91a32376c14784850d0a2bec58488af08921a4440c85be8693004c29c854b0932020c1d7839d05521bac37485e30b7e0d2468c8ddb051e121445743498436179c2f583491a7a1214476434786b6302429c854b0932020c1d7839d0552171424585e70bd60d242e5848515f60a3c69483471a05172e6f583471a790d2622a87dd18ae0d246f545c581060ebc1ce82a906b634642e28dda8917172c29c854b0932020c1d7839d05521a0c68a844b08aa11647c188b5180e00ec3ec87530eae45a43fe8c65091630fc9498c6d05ce096c69e4c65916a4b0412d8c6505ce34f268ac6830b96020c6268f83090a020c9bc803927e2321a626c6830b9600ec14794b69813020c6ef8d1d1c061a1c01d85d308aa302468a930b0fe647ec62682269a2b179c2f5900d068e3522604c0131c06020c37586e90bc2383c60485e30bd616fc10d8d489813020c68e85d300764c2c3f98433a3ae47ec60c86b3044d0d6e12e835a880f0a44616435b99fe1bac1d783a508660d6c2fe84ad0d1a0b24338435b86b6150429c82671fa2359c6fc80831a2a350460484071be931d615c85f100a24dfcaec435b875e0e941a482cb19a20eac1d2881306b633347f08c7519f53f864098ca098eb33cc1998c748b8b0a3c2428b0a880f0a3c203443399fe17141338cdb0dd6152c2a084af0bf219c421982b3090633327e8c68f25753e6e37485d70d6d3cee2d186cc9dfb1aec19b8cf69d9704b48c7839503e93b261b58d848ea3004c15682a9014a1d42763c27710e60fac1d98c25003601a431881d30551375600983eb04ee0ba48c18dd503c24e4ca6980252b1253aa71ac3c9016a513248bc3a707320c62456c28d1159243600980bd2905228e00980c3252d107679d8e35034a3bf20e9c01303a601ea20dc00f2511106636d91228327064c20c8ec9090a3b1a20cc4890916436a0c9d10f1d96121c87440138326106c4518013122e107420c890d0aa655cc07184b29f030eecaf44f7381fa523a3dcc7c90f7137f63618c7c91d3155c6fe4193832623a27b5d33d0fc539e607e83ef23d1389e1db836b07f1386e1dc94c69bef0ef49404da98afe008a6c8c5390a82165247bc0e311ed106e20e84190836160425748c387ca230a69dc3e7237d34c61e6945e91ef3e6c97b485181920a9a3a5c1650e9519761e681708327214432e841d0832064c0648599239923261b786e691870dcc9c148b98d5e560a42ec1010599197645c841d0832166446483030c62106c32e92e70026245c2ab83c72682217232ec8c9083a106469d88c91a62) (q (ReplayFast.packedGroup 6 0x542ca6c88530b6616ac0088219003e23443108ce10136035a429c5bd2a16536430680110432007c9488d6710ea2204358855719c2560c06b881b012e1c5446488529acf234c0088219003e35e46a480d71ace33826bcc0110042055410c8d8110cd3386670829305224072670cebb051e3afa45dc803117635e420683cf079633826c0c13b1b0133862d58011004216f410c82df24ae1ae46708ce51f6a0a3c7c64ce18432425c8128ce11e69360677d828f1ded35e645d840a99c30a3c67048bb9006087410f88bb076622ec202821903b616ac00880210b7a331c667828f22b20b7c92b8ce50d7223366708f089177100cacd482581fa0b22401c01b2346209440148a99e2e3ccc17e8f0e904b0f3c1e585ab002200842de88a90806495c41286b91b0122a62dc821b002208742de8219003e542c2068d7929b2172c06b81131f5a3efc7c38f9920160b2476e82fd056e22ea412c3cf07960044010840304ce495c41288311152026c4668cb70b7216ac10c80b119ae193c08d8695095a360c1468fa71f56113c7d24d83a5963e0a412c5ab0b7a1ae410c928290070f3c1e583f30b56086c00880210b7a0864134826d05be100c92b86b91b0232dc95c8831100620926c0c219250621d2401c5b90b56086c10c8e3102763bec77c8f0500a2193c344867310063c1a16fc21b04320b7a6bcc5b9081a172c2de82191d623efc7c38cd729b222a417e900a9aef004400c801f03b6035c03d4d6f843a087c1e695552b860eca468c6b111a1359e35888309acb06f4625485990b2050c42940e7879a004410e8219003e039caaa487d827621f26afc5b90b561d1c1ea864d2aa921be31b886e9a93025cacd4d419bc2538269ec3dd113d34a69f991791c4d348609e813f10e9346668c8d211e4a115c78d4d21889a114478e4d199c42387c2248e229a2b0f04a874d0b851e3a9a683c63711a132ae3588caa99cb1ac44544ce19152215c09d886e861b0c341fe4cdb84360874a8586890595218e31b886299af33247c3828d1f59332614982911ef5330e1ca835099571abc4674ca1812608b41344c9d848e4802282d5f312b618d44af42cf859e14141644c93802a002c06c4c8d8afa10e493f46578cae3b92643c16f06c61b141f09172985730ac1004c6d85d20ddc18e4c658aba1dda62dc48f0a5a136262bc3db05a64652627c1671b39312e07f931098930fbc07e8206988f18ec60c4c0187de300261fc2d3102d30de2eb91da98670f9c8ac4c2d8a3e3ffa614c3cf0ad2393460f81f4984715c44794c1fabc62b946244c19877a505c1fd4c178872573a60ac1370e823b9239ec1b30e7a0fe2604c3bd298d3016080956a98070edca8d4c018af64a3c00984ee8e9f1d3c1004bfd86e22fde1de8d8497eb025c0e84bd987760dc45e0d38926e92dc62af81431b75090e01680511bda090a2fdc5fb0d4a08ca584c32d065240aa57dcf5f06563d3a411c02f08ae208a572c0a50086004a56fd16515bb0e540fb48d584ee23548df4a7f80ae4a7a4a8c6270c0608ca479c5530b0d002677280090fcd23b61de93df116b45e466c45c587560e7404185c4915f159c2ca48ad82f2060c48640138026459a40cc0132151201e0098d76900b004caca47fd8026360a3efc0131b5d1f7600994aa8cdf004c9be46658026357a331c0130cdd167e009859e8c7f004c9fd45e78026198a2e4c013242916fe0098dd88217004c08541038026040a076c01301d9141600994b28933004c60f4407802650f21d8c0130cc90ebe009949a86b7004c31f4347802650a2158c01305610c5e00992588467004c2df402580260092105c457277101961a3849900ca020c306826a80cb20643ee880519fe0d1c24c8ce5062e18341d883a500ca0ebc0dd809706b6101c1058232875f1f744028cff068e126467283170a0a0d6c0418cdb199233cc6708ca10b920174649435b874a1504032880519fe0d1c24c8ce5062e152c1d884b106b6044c105435b8026020c1d7839d19fe1bac402934f0d160aa437492490fba0d1c24c8ce5062e14e4974835b15f61ff43ef8c288a0b004c18b80830dd60ebc2a586e9073a150429c85050bce49249a7868b055212c447692e906b62bec3fe8c010fbf020c3ef8f831b72377c9d185e923fa201a3efc083073a0eac24384890fbe362468e831b1c1e0bf456e47fd9ade35942448c328bcf141418b9607115e179c45a867d115a1fcc3fe91fb11da0e7429c9399186e4844611803f03ee0382476c03d26ed22d670a86dd1b1922be2f3960719e619f445688af19b522b60418cab115922be3f89221257a316a203c40719a122b668586dd1a511f7667f834709321f746724805900a206624c860d068e020c138480599fe0d1c6728499100a19cc18b8083073a0e941d580650fba101437e881925920c6477e48198b060acc0418cd119b6332467088ad12a230a40898c5a8fbb0c5c3ee480f8996182e2ae9440862f01cc1d584f70c1a0c5c041839d0636203c77e431784360c5c2ed860b0d222012305c3ab00e613dc1d2860b1f2e0d548f0866b1009203e40786dd1af211546c0480f9b6211546f545e78bce179470a47df8bb636923d1c7a315be18d457247a38c7618dc5b8449999d2126467f8347073a0e943d1861b0fbd1e8e00980830dd61ba4acd85bf0bfe) (ReplayFast.packedGroup 6 0x87410c82a701620b7a010c8b7043a0864076955522aa0f5401041afa9d21f9a076c0b7116e2394076839507ae06bc10e8219054e02c431886490b6620ec1de85610de620843cd83f906ba0db46db88308b67087410c885105bf32dc44340ed8c62087410c80ed10a20b7c44340ed835e20bc07383d501d906be0d7882f05ae211a0d7c219043a20ca076c3db110e18c4607835d121e0082073c6310036468c10d8ccd19fe0ae43458bc0816f03b447282b3116e16e42d5821b1a76217c400884b00ca111c05b80e7035e1932073c85f1096086c69d80e70d16324205bc3cd10b602da0d7c481095a086c10c81af0906340c0b58d34835f34440b58d9681db22dc0d780ed06e2219a076c0ed03c6087410c85b30c620b7e61c881f07fe1f9c05882df054d16ce10e81e30432455401040ed8b7216cc2d5821b043a16f410f8219110e076c1ea9555054e03543268855059603b442dc68b19fd215644383d52aaa087410c82a701aa18c41f583ef10aa0ef442d485590aa225c4498cd90ac2229e6ee8794835f22dc0d78393114e34f447e835d1a9123f61dd821907f222ee6f08794914f086410e8851110d20ce42880b705bf0f4401041af84320b7c0d788870776229c1ae8d4106fa20ca453c5b30b56086c10c9550835f086c10c81af0c9222ea0d7c219043a53541538395035d0b7e1de82de913f0e0c6db42df843a08641ea82a701aa55542dc85ab0c9a087410c83d5054e0354aaa863105be06bc1f5885b06ba36dc453485ba98e1e5447e916318f50b7e60a821f113e216c46c82df121131ee2b0953c982b0d7444f83ef19b521461ea88508ebb0faca1b40b78b7216ac10e8219054e1d74aaa4033806602dc112482d91ee20b248ccedf05723b5a469c5d31045233e08982a6919b4c2493f48cb8ac649ca44dcd6f02a922461af82e50609217e1f38d6e905b3b5c76f82b91db11b3e1dd8da68d7f143c909429387b6231a010c8d3004200440ae8887195616ac2de86bf2a5e24220fec2930d9e07f4401c5ab002200842de821902ae36aa0fec29303fa221a367c35d119a221a149c2930d9e221c1c1835d19560eec401885f07ae0f74a45889a90070eec42f951107ae0f74a4588908d9f1b3c1498887105a200c46588cf2a22234a467c36d119d232e2b283bb04320fe442f8c0f24e61e541488de119c9229e1b683671195200e401882d87ae0f74a45889e9007159465593c48d9f1b3c10d82931b6e0e54a3c948b1006221c10c89188d9f229c1498db7072a0f44416821b1b6e0e54a3c83d10a2215dc2d985ab002216f410c801f0d9e4efc29a85670d6e141c06f831f036a047a48cc56507760fec48c93c4914f221c6db839504360a4ca3c948b1006229a5e0c21d043e33c467983b2961302c49e7490f87a2243a0feccab03fa371257dc375193924663558795182a0c7a453c56512325474453890e905b06bc416490f843e086418dc31b11a3334c18c48a787a222da149c887052616f42d986cd119a086c10f835d06da0d4c45388d2919b0eec42688cd0f2a531c1fc889f07b64f3446348cda2c64f7448442938b7a16cc36688870776087c10c890f11b223342b283d90d8a3e049398c0f10be1e5435586b10e82234c772813706420f4445b82931f1523361b388d8919303fc8cc48bb8cd62352455c55d0d5e56ca453c3951b6d22362ab888b877a0db46d091c29107155cac28881a3a6565a43ec50f0b2d21d666b8eb11992342c752486f9a520e3ca03486385ca501a42fd3bb07f121660b79384904b0eec412485787762f02412c5730ab20fe493987930162457c10180e30231200e1ee83d911251b962b9859b8aae161a160c2c1057640a21c9c21b043a0fbc41242df87b2406a145c557278907f60fe885910bd07f6690887d119d06be10d821d281d065e1fc940b0dc905562cd81fd02aa0f9c1f283e907ae0e542d98019004216f436788b7118e06bc1458197070236da145c21b06fe214a0d7c89f03ae09d410d821f043221341bf959b05be0c6403a880310ce04dc0b283691ea23d347b281af065e0a2c39d839290a7214c42b8afb1ead215e1998b09204d214e8278b091ebd200e00c8021036a065a2cdc15507ca23620fec15507d2227c0fe82df109907f60aa83e7118e22dc13a88d3077e0f9446c82e503ae0f5c43381650b36200c07181fc90070f9c46383e511b2219c0b2802100320fa40cb821b1e6e0adc767459b87ca23644338165004200641f481971e710b7e04b82de82ab16ac2de8155073a456435c88b70b36102c37c86731956019422385b9043608646928d4f1ae60a3c707936d0b9612047048dad0bd6222a2cdc155073a102c45b91590b5605542dc86f70c9e166c2d585bd0d7232ac707459b8b5616f435c82190c6e2344692828f1ae505562d585bd100622ec429859b10ae0f2c1e7840310ea1ae40aa8cab04ce18c434b88631e6a341c09d886f110521d61c2885290af166c401821d043e0ecc10c8cc7051e333a2cdc853043a0064010821f10ea0e048ab83cb10ae22ac1d981dd111a065c2cd487590a622ec2d5821b0022087400c85bd043e21d41d9807b1aee1ae408982c9114e33946b88d4d056e31ea43ac5ab0b7a0f3c35c8ce502aa0e144664155802200840df815490a722dc20288bb10060f2c1e786370b7a)))) (q (q (ReplayFast.packedGroup 6 0x475c3e093051d6a131c2c1896510e23f0c0e18f0b18b240540f784951f1501360268c7a80b301fc8038fd525aa40440008e470b8e1a0c30885e91fc63fc4242863d18f500ce7ea80011c8e00bc03f90070b8e3052000cff1000240347d980591f3a00cc7c58041043201fc80385eb1faa1a1c6448543190a3ad47f18ee1022602943d482a300ce4a4c93c84971031000603f900700b23e742f58fb31faa171c341861104821fcc3f88ee123ae4cdc7f18ff1267e000440680a080b301fc803803500b217a47f184611ff901667d9807f200e1c1426180351faa01fc80385c70c224de43f8848124423fc42428c89201a3ad47fe84611fc60164770935925260a8c7c544c39faa00ec12b8f8a862306ac7854035806a40620f7c3110f5100d601a8e471faa01fc803802f0986475c65c8ff1090e3ad499f900d0cbe07bc7f1848111ae171c36b90110bca18443f887f722d21c8c6578ee100da029436f8f8b04321ea402282a301be3ecc3ef8bf11e16208c7ce46dfa3f63f5403f90070b8e089c359849520291b5e7ea80351c8e00bc26191d700fe401c7f8933f201a197c0f78fe3095a1a2c08e899c8cbf01fc8038ff10d0e3eca0f7cfb300fe401c7ea80351c8e171c7fe81ef0bd2014c3f887f724421c8ca5c86d709c61cda261cfb30fe61c747ea80351c8e00bc03f90070b8e4b549ca90111dc212b47f181ef991e3fc201ac0351f3a07bc7f18fb300fe401c2f48fd504ae3e2c626900d04b63f0c36f9015092a1fcc3ac4495a3ae47ec63082bf09020a0c28541ef9ffa3ecc01a8f9d00e601fc8038fd519f233ec12b825b1f163f0c3b18eb51fe21a1c32f9011094a13d40f787bf0986121436f9019092a40320f7cfd5007601fc80385c723f648441138f0b05ee07040f781588cbf01fc80386871faa179496a93590fe23b843ff82bb0cbd1d8e7ea84a11fe11cd61779460806b3ecc01a8fe31fe2150e03f90071faa171c5e040359f66150c01a8ee08a873f5403f9007190a3fc201ac5431f1600d48068fb300fe401c2f58fd50b8e12b4808880d0cfa4b5400087f126f245a424089191d6a32247f840358a863e2c020807f200e17ac7ea85c70e6a18443f987f123ae45a401a8eb504c23ecc7e192d7258a3b847a4811315b91cd603f8c53200d01fe03f8e470e6a32747ce407f80fe3f0c63a82631f1501fe39a8f9d00a23f540178c6f130e1d8c39187b100fe3ff40d48f491026329a4c3c7351f3a3f540178cb31dc2261c7a48c991f65261e4c38a7f1fc532ce4c38fe30e6a3e742569011118a3eca4c3c7351f3a01447ea802f24621cd44c34ca7a27a3f8a63ac73518e931be6378fd48e6b3f5412f8e4718de3f5412f8e47005e09747e18fb304b23e2c39a871d23f631c415f9387201a0a0c65990148e6b1cd47858fd504be391c017825d1f863ecc12c8f8b04364e546538ee11e922b947f884a11d691cd67ea825f1c8e09747e182591f163fc422b87348973113425c4cb38eda406264ec2650a863e2a63ac5431f39314e3408ff0930f44f47ce48718dbe406424ac4952029208e22d8081035609547e1475998a63fc2382c6871fe11946638828f10e117c609187588a873ecc019cfd51fe200cc77089871fc602840198ee10e0a391c4c38fe30be219fc32884a11d6a00f40899359200e118c2a146518cfe00cc77089871fc61c147238cf919f6111c22a90071ffa17f498b8f9709e23d24255805b0ebe0a0c147828d201a3ad424b9292814312b480840338e0a391c0198eb5007a015c15b89871fc6019c7f88c85200e17f4231865110460afc3a987570e561dcc07582dd014219cc342900d0042175433089510cda0092411c9871fc61c1472384630bfa0a3c706900c8ca3261c7f187051c8e118c03393170afa17f47f8805701c64044a4392c30cfe11ec3af8283051e40342ea86510d1e4062019c5d3051a028c01984871fe11c167ea8c6f193a401c7ea85d300a23fc463a88230e0a4044240848505064b3c8064c9d9faa174c0168459182931ee2568ee098df115c7f84987930e3f542248ff0930f31bc4c38e4698df00b495b4c1591ba3fc24c3c9871fe12f0699c8c8e930f4c0c77089871d6a00f499b81130ea61e7c9aa8fd4930f12847ea4543930e150c56ed21d1ff9150e7f182670a863d224c3c23b04ce3f0c53f8f4906ae0ca44c34a7f90263ff23fcc67d0bca116c63787f90c223f8c02787f71e921c8c04081a3269a13e47fe491984ae0a8c7d98f9d252629fc770490f8aae1ac440591c290030dbc35893c7100123f61bd86d091ef0824103853315b90676007800b0339231e1e382d92b021bca45bc1df068e4e4a44bd5e52825224e13b887290bf0eec8e8485b86da039a42cc1ed255d171637485c490ab0f8442c4847876e3b2241dc5631c6920ce0a18dbe906307748c045fb807232ca10fc21f0bf5016622780588453174c114482f8106347219dc3eb0675036e69180da8c7f15f431f430b82a20c2a40cc3d3103120061df95428d530da49ea42378baa08da183c083060d16ce1c190b685bf0bc4354421d8afa52ba073cdf30b0d0356177817924ed02de34784012a15008645b80b700420f34aaa821d04320a9c07680c901aa16e42d5864d118e086c07383e92a560b7c34588f712310b7e7cf82b71dc503b61e695550c62) (ReplayFast.packedGroup 6 0x2032472d2ff22ee515c0a78535017e16fc10c839f026a171a46dc3e506f2382a46bc7951f010c6e1e8822b05d20c6a463c22b1bc122f61b887d2818303042df48b786e2039a459d3df23a623ca393c74122c610241e485651dca07a4673812300621c9a450c5650e7e205470b8c3891131bdc64848818cbe556243bc799097655c2385c70b2bd121b61dd923a90d318c4974484f86e652c2426c3bb02de15d461548498c6a20de16b8c188a630fa42bf853110f1083e2bf83af041d20d64538e2681a3030406880249047110cae747d38c6e231a3e5c0a5039242cc01e80248f73053c90794570cbe061404281c88ec704143b147b587aa4fda38bc153021514c638284ee8813102438b81d70ae620d2276c39105a65522275c4cf0316052c991418382f2060c32f445d91ee105e07b80f1004910561f78103040d104e07b94888823155c44091c288132454204845d0a6221dc48588890ad23d4c99580b1026e13ac2088417082a1ee2204c7cb0e2e15d4276840902ce21a2204c8770e2e15d4276816f11b60f940b0890b0abe075422e837b08120e5c209835489db242c2af81d509d91c5e4508877112a213a26fc51b0b2d117629884df10ee242c3e988f5111221b49ee87b508b9137e43b890b03c615a499581370f9622dc0eb857509bd14c643b890b0fa614c447a886d097a208c357884f11fe1f243bc881b22de2222298c5312509104e36184128a631f2c42685690e2e21dc485884f112a14c445047cb8f962442298c5750a611ed68b187b489d757ac47f4413882e104c2754827826e33d23e5c90b11ae222443b884f0f961de447f47cb917a21dc2bb87d30f96209c41b856910911f2e45e88770aee1f4c44485691ea64caca048595016204dc37b87cb11e212f448247cb8822105c20a855b09b21f2c3e487bb1036124c31a839111651ee62ad848f891e1ee426c48bd88223f2222ec41108261172424c8bd1091208e2088417104521de42688e690db1bdc48d471783aa075c4138877112a21b2276c417082613b235cc3d50e2e02fc0fa80cf0d711dde3598ffa89d71ddc27548d98da2000241bc4bd106d22b60a385c688bb183c22e48998a1e508a447c36510ad221e3598b7090cf1b441c947d38fa62136433890a907f0d9c80d454d88721534443923e905714d460b47d38fa620ac46b883e8fa7213444a88e689db1ddc3e984ec909b2134450482b909a239c2088415115a20ac4368569281247343bc888f016222642b083910c7620743dd8492915b22b447348d78aca104420b93dd0d5e48aa45bc8a1115b19bc44448a38ad2164a44fc3712035226e35793c489bf104420b84150aba1abc26f48878d1a554a438c099022d2136426891110e2242a442c635187121c620884170d5e157426b87c9103645bc35f85691111219e20884170d5e157491587e8909b15d40eb8835921614c62ae853090471abc2ae84d68a63104420b84150d5e4f6c29848198796493226ec4dd0a461382121c3330485203613b839705de0aa48d08045004920164da8a4314ba293c401c36d10dd1dde20a84170eed1ffe1e492ec8ffb4fcc305881f0a4e1f3447947f986ce0da41b189e08fef01b482044958cbe4cec057401f803e12523f9c1470cbd055e021943302ad1f7e2bd85c909dd1f761dc95188fab0bdc35886bb1f811efe2b98ac88ec7160423b856b02161d8c1d2839d09de004c0fa476383b63b2c2a7475987aa07da3a8c57925c508f615b805704791c7e2ed86290465004600888b68e0b004457246df802222b236bc01112a11ae60088c008d47004460f466f802230a2332c0111ba9198e00887508cbf0044451463f80222432009c011002518f600888188be3004440245e980221ff22f3c0110fbd172e00886a28b9300443ee45c7802219ba2dfc0110cc916f600886628b3f00442cf45b9802218fa2d5c0110bcd150e00885c8898700442df410b8022042a081c0110205101e0088406876300441d843af80220eba1adc01106b50d1e00883468933004424c42b180220ac2119c011046500960088024852719dc3409088843707c40f98395043314cc27741fd88c24bba01bc0370be103b62c19238816f187ca5e40218e06423a008c0ed016e008410d801106ea239443388d911da2422010c0ed0b5616f435c8cab016e16e42d582191f62405c7c48021051a0a3c14183c71d66402c37786550b96208414980cb2a161e6cacc883482ab15a49df40b782aa357c0aa828300420f34aaa8cd11f6a02dc44d40ed83fa03b40aa41fd910e130c0fe88e48987086437e8fb51f1a0084146828f196d0e4e36280008527239469e82930726213224bc3d30fa912564428ea8869b032c2b5858101fe2b7a1a5c635181d007e2d88885124900661b786b1218500462d58011003216f400f86b7100e200a188c55723ce4fca120c5152425086e1e9889e83df0db469540a18aae306203fc22f194901361a6834b076500d690280338db600067ea807f200e000422a8ff080033ecc0008e471faa00bc02687f70e464e5477087f323ae00cc7ce821b006a01fc80385c71fe211ac98284ad00fa020475a9011009e1fe47a48fc315ca0c4202cccef09dd013603f90070e0a01648068ffd00fe401c7ea92d520220004723802f0b8e18442f48fe31fe2013403e871d0e3e)) (q (ReplayFast.packedGroup 6 0xcfe2ab95be820f19ac473810724c50cf63188de886774bec13b83cd067e0cf419d83410a1212b469d48e7887215f41f38277079a19ac2cc92e724c634ec2a58545021a0ecc17891f31b9e1a9467742f185e209444734dcfa3e64e742864dc5a386488c54bc6af152d36fe18382a69b771754a734db9874e04d418b4db794062b0cadf8b929b6719f47f64db1922e464216fc4cd05bd362e8f08d8a855b0ab42ee864c9b1b10e49774735831a1cd26c5cd750bfa09ba16fc6c905bd35d61378d8d04d11816136860523e935ce117826c9adf15f4277818b021534964f789e72392282a68ec4410bf24b92640d1030465067e0cf8e3c982f168c9a246758cea2d5488c867d22412d5633c8683223504ae0ef812a928b4f0c15546298c5232c23d6c22b1b1646422eec2ad0bba0a9a321d2a30ce2190c6b7454b8a964b9c0324717804a32440574547830a06d45aa44a38a26305a157c73b271d08d65da8a57276a27e2114c8f323aa309a0ffc2351fad034e1418f8d04523f5a02ec05d03fe56ac69284a30c92034c4a2920f07a2522ca4683a1055e042a251c5472b52034c2898ff91fe508d68fd822881a707fcad58d1d19025254071871680bb07fcad5805d292a251202ec05d03fe56ac6928d1d128a483c1e8948b291a0e84085823501a501762a38d731a4a151c2c184a31aea111c94d8fe500ba1eb48fd8daf850608ac7c682bf1fad36b61ec8aa69b57149c4794da78b0641d26d2c5830a3e3f9a64bc489192d36866e593dc9b372de49ba89e69b2f15642a98a509b1f2ed45b294e514ad36362ec86209b1352546c1c3870ff23f126bccd79135136065648a9d19f22712252c4a509e935e649e9511130535d66fd8ff288a7114c6bc844b1ae935e67ee84591c71114e7e38fcd08a638da6b9c5131ae535de0ef94a09ae737ec2518ff29a932b248a88bb488632dac52d814317890176271842f086217cc02e8d4892530e1c3fc92328d7b1af449c8929027625f26b7c27b0559359e1ee949c9abf0f540128c91029a07e26a7c3712add35361ea81f48e3315cc38c4b55992207c24efc2f328c106ce03a81b28ff32d543fc89de832b06540c680249a93000427d8f4a9a7b1fa45464d35845645524efc37106da277a690c6af16d92d563fc89e906de2d52679c6b10d5e2d7a3d9c35f131d07fe0ff8c81291a574c2ab87b2995f14d49b74c818aae34744778945aba61ece2c387e30e4b458c325c9990fd226a20ffc64b087207fc2a3464b8b061bf43a3864a83ff038c2ab81ff195e1c5eae985870fc6458cad686f592921fa44a2464b9fae26944d4841f133d07feaeb81ff0a8f160c37e8ffe83ff160c37e81ff0d7634820ffc0e30aae1c5c0ff80bf0a26111c2c186fd07aa138c2a381f50c9614d429986f483ff058467981fe8a8f1c142f38fe51e9601840358e491f3e17dc9278c810f663f14392830f0a8e3e32694c92b13521ff64c1813f0ff91c5e38b8d258d76160c37e8d21a482405a3fec9a90ffa260a38bc3d503e2155c28980e30eb214d429987170c961b0c286816103ff07fc4a7471782961c5a325c999125626a435783712b65190e3258643046534764cc892b135223b44c74c659b661a74266850c871b0e346324d1194062eb444f8bd289b71abc26d430981060c22679c0bf19e5342e67d89ef06be279a683d46316c9340e08584cf19ff12acae74cfb86ca0dac5ad4cf9827e1ff2679c0cf075d33c629b80ae999f09dc6674cef89561432667c3d5248d0b4613b919105a24d4466742d1870608ac04582d099cb0edca914ce18fd61e6ca4e4c95830a3252648c0bf1921336e335951e99a3160c37e8ff2999f02fc0124ccd84ee0a9a664c6b51575331e0c29404881f12ec2074c9582f600923c8c4bf0aaa1abc31a92231036207440f87c90f761f342c285290a4e12443c88c94887f10fc2344cb9a7e6260a659c2a7055617549e0486386c2218a657cc291957522c1cf948d030204142e388ad28c11c461ea8df08b431c442d04ca7895a1a4264ec3e52a0132661f38e0a93970ff41b889ca9923033c0124c8fa3c62b32644c51921090c16359813f06091dfe1f5877e882b0d9c6a0410385ca0d8ca0d405987de09dc1ea8c2900b2105408185bf22fe459202cc177028e016263dc3c103d131d62d392fc98df018c0d04c6185ca506a62cc3cf28bd314e5be86b517c131368b189872b0925461ed895098530f54aad4c1fa30a49f43f74c1581a2473a3c7c0bf0a6a171c2df81348e1f1c3c3c74c01a3a60e425f8c74122b903062c095410ad61d8c98880c115bd2f061e388b2975f14cc6a34b718fc6458c1c88b18960b053c0e54ae58c6a18dc5824add829a033caf840d781ae47da53fc3d9173d26d63749202933b0f7456648cd86e2560235cc5690d7110264668c6280131024004478f88121e3a2d0c4090b411c3e204870e8e131024384433d87ce0f3413b833d25f516c606e86f71d6d007e00f85b0930f1abc5f048f587a623d24a8c3d9165d21be1b5886f17c124961ed8b4e922b0f1c48a491ba542000248cc6bb1ff5167e987859e922b22cc5d74911826e0dcc174890d8d3a230a485c8b3140924262ab89059b9e1b9247fc6af278e4f7247bc6b10d5e21ea0f7c6b103dd23d62b48e4d03ea010c478c3ed0fbe029494748e7880e) (q (ReplayFast.packedGroup 6 0x10bc25d889504ea15541e38391102a206c40f873b0e2a1f343d88439135627142c3852b15362a9c9e483690f7e1abc6e486e7066218346ac81b09537455c6c049ab8ae6161a3d8c6e515710186030805d12c1018603080a10daf225454989dd0aaa1b945a187e322c6518c688406180c210bc0508895097e1b5c58f8895097e155406495f10236038c07a80fb0bce55e44e18ac719f22a6a36bc4bf15a2382453b4061885e02842aa8061139e225454395bf0dca2bbc3f1915722c6518c57340618aaa22543d880c92be2046c08f80e300c255e436b8d808f631ec44afc9c510f347c451247b1897615542b985870fc6458c6a9946314b63b7c5238eb3123910be43c842f00ba14143d88dcb07211ec602e858b0fc6458c91186af12b917ce1c8895e885f3f9c050857d0ce621e402e84e30b06352c1f489ab079e4edc6a3851f253613bc29b844709f63fcc9738fd900021a3434585f3085e3fa47f587b10b864eb26a5cd4b1df136f61c889609a9702841e7857d10f201742c1929b1fe6352c6a38dbd0b321a2c00f4ef990f226ae02e89aa9de30e445434df387222a126d2c39115b10aee7d382bb1be521e60508da51de215542c587e322c63be477e887909d627145538ac907220da43578a871f723fbc06483132be121e677083e90afe21e407884ef013655d41d74efd81423694778858b0fc622548b18a2527ba2b2277cc58b0fc6458c2aa949522ae3b82778cef10ae607ec77bc5550b121f8c8b189dd1686470c6884ef18aaa0f8c38c80e31dd7026c08e45ef8bde2712773ca9d2a262b42693c6471a4d3b868e18a9c9dbf2934adf89ba9be7038c6f98fa695830e4451a42c195820b0477582b91dcd37ce15b8df29dbb3e9c7f682b91f29046604781188bdf28942f78a9c9db3293461e8aee9daf49c49904d11a2ae2c9a651ca87187a28924d5c93d19462582497c9ab125d2d0e59995bf15252b0683b903d056e3bc20fccebb1585028605081f91686344255bcac109822ada767c1a71ed51c5e18b87169d97077ca9d430586e20c12426c3e1109922060078880915b05344564b5580724b32050c481014109fe951827e862b1a145aa4309862a0c22582c38116093b261e894308e230e0c388481987ca20623efc3ed0fbd36b61ee8dac848315a41204ebf80ba26b257dc3eb15f517ee2e785fa9b7f4bec13b83e727260f346df4d4187763502142c36d050930ae1ee8c2a9d6b0da4371466587a2199246ec45b11b9235e1dd88b68143028446b81f919a23ad475dc5731c293ad6668837120362b22759c09b001933461ed83dd152532e65ec8ac8992f0f6c1ee8a908143235c66881f9192e017475480a0992f160c37e8cb901fe23bc3098371192e406c5354c9786e2155464b92729d632f645e24ea987b625d246bc1f911ae27141de85731d4b22cc50548d799a207e42c186fd125603fc65c88ef137627bc6a988d69c2b155c70a4e4d86e20f74723c5571c6b0ef40734e31877222da70ac3bd116d2d0e1ed8b428e1f15641dd80e683f32eb466881f909762e920fcc2350aae334470a8bad2902161c3f187c722c62ad459d8999176a341c1f183910d5e0f4c5fc8af92446038c06484851b1a1c3c0fc4e15846a160c37e8cb91331383e50d8e0da76a2ab2704c6e51a8b0f246a287e29bf318d4a9e470f826e1382211c3bb22a6069ca634421884610843874de387b6378a6fac79b1b112ba61c88ae8970b488c3578b849be704747f6924b1f2902864b095bb014137c61698a349bdb30f457c4deb86d256f45da4de7877248ea6f1c2d3014318ec0504ddf918e1f8a6eec3d117e137561de837129dd366e6348d9a9b130f6c169945299e30ee4af44cb989d636225afc13d16bd30fe07f88a518960e541d0818b0322197ca2c81f1075e00fc08a4adf877230fa276c3bd09d91b5e07a85e689d715fc27586d7018602e420b83af041114be35a836105ca04fc29746d78afe13ac0a9845d075e105c19e415387a6054c0f845478c6a2c7a19ed165074233c456f433ba3c247d433384b284ff49c436b424f84c21782083c3c315b5017602e8547020e4ff2125c277049d041e02e85471a6201746068547020e19241f383cd0afa19ac13f94af049634ea083c05d181a155c2a3833d0b0647bc0838065067624da19ec01b067a4e4a632c09d0c3e0bc2609cde112792fc68b18bf08a8f01742a38c131a5a017465c8c1380ba151ca8083e507d2155c49b48238bfa140a2a3c05d182637546ef91a707ae0e841cf8c432ba6155c00688390b0e1f848af857d241e01741c08c432ba60f344a78ddd0406208c2a3814f01c61c5c2218c649bbf01746ea8cb99886574c2ab89a90b0e1f8c8b18cb89bbb24f46edc9a91bb30f244594dd580ba304c1e68d2906fe08ac8ac915707425714154957f0d1e4ffa6e7cc452261357e1e48ca58ae622ca5f8d40317e1326e4c795bf1255320602781a51935304e02e8c0d279601746068d9f1a5109563649520848717d41214249982609dc12a8249199a32946489103080d2b763419124907b55fc41e48e78dd2101c42544a3992a128a411c47d0a6e151456e932b192a07040a388231abd142618b82a68683186c11942bd8c4e17e415e43218bb60c82178c38504dd092e13b91bb2a66092c64084c2849f093c17881d30765) (ReplayFast.packedGroup 6 0x1b446888b4292cb15548ab8ee118f236920d9c1b30a32066c79f816902ce2a9a36bcfa90aaa1b5c463cb7115751cae07d872a8daf3ea42c387e50e76302c0d9c0c92be204dc1f28e0b06ba06cc08f4235846a028436b8a57112a15545388a250822259236bc2350aaa028436b81dd07de03f446394930b0e1f8c3a08c691aa62d9413b91e9195a0f4469983b0918f225436bc2350aaa02847d486d70b0e1f843f1915f0e822ad45dc8c4f02ce0e249ba8d488daf02847d488c7126a1f8c3a091630aaa1b5c77889ab1a5e328a463c0a11f52155436b85870fc61d0461e8973150508d605082350da2231c53883931499231e05082350da215544638b852b2e1f8c3a083931db1231e2aa8d451a8e565c3f19163112a231c6834d47912a2ee26a2c6d10aaa2d0c6058d1198f20e4c5534c0b973e56fc5664235814208d46058555170a565c3f187411aa6455c4d54b85a9522c6211ac2351709302e5388a570822455c5234235912a08d25c2c55501422e145388a4118f228925c2c0a11f5215546058ab5186a161c1e68a9d170a1f8a605c0a11f5215546058d450b0d31e61f18c4e981702847d485550b121f848af8c0b177254a459d4c0b8aaa3ea42c487e30e8231a41e68ef707c6313c5be8b8586e62fc2050c0050142280a450c7931142514a53dc5572a3907e61ee8ac2814329ec0504153877615642b983dd0b0e039c7678d9c814301840028bad15860f740fc4061800a280c03091e300c2054c68880051586001405080610ae636dc5318c35109e2dca54dc6e523a631fa0a9cb8500c2054c6d48a9a970b2e1402e800516160f1c2c587e322c64f7c5e94b8580c236a40a9c00502a52a6e9978ff894f7478c030400580c2478c002488f946a2bbc58983d9111d24a630d86548e8b0ef4afa45dd8136047a002c5dd000a2712395c0890239177639585dd000a01842b98a1518821f8c8b185831a5222144dd45dd8bba1cae2b9800500c227e455d83dd0fc21f8c3f583bd22be458c3cd95e904060e444f780e31126273a2eec5dd000a24aa2eec061000a15cc55d87e322c60e444e783cd049246c44dd40d387d64932002c00501a60c26ae98aba81a700143f1916300ba36f2002c06101a600142ee89290b150016002872b0612034c3a28929897e2b423b9cba305b229ea3abc27710a11d166d68dd4800b1cac18480d3000a01843f5879b1b5a389c54e81010afa19aca2392f528f611f431e472b8e8a034c55a43098612034c39584bf0b151cae0308ad10bbb162c25d8a9a89230fac0ed83d504ee03248d085dd136a101c1d88e0486131f8c8b180d3000a0c240304423860a2b22184c5551de2076c1ea8277019221448d080830c62460c6e240eb81e603e401240d38aaa15cc2c380d301d60c243f191630ae61f848af920d174615546fc430981d615cc3f0915f241a1d145c442db8ae61f848af920d0fc6458c5c240eb83fe00143a280611ab21f8c8b180ea859f020c12540d381a607fe1ee8eba82c70fac0ed83d504ee03246e389b50bba0b3a069c74501a503ae1f581db1a0e0e4457c827718160c2442840d380c21554adf87431711001600281ff18f200143a284231ab100163a281ff00c2351c06985830e0224a41598daf0ea61cac00281011dc5034e13b858305661c044948d590fc21f8c8af87b707a20bdc7da82830aaa08ac8c882a9016218c406987530eae1cac3b982dd05b612fc8a8957b0922058c23a80ea9ab315cc55d4d4780c232e613b875c83ff351c3a28cb903fe351c6ac4cb9954e289455a83d9197107fe6a3874500c2160c37e81ff1b0535662b98ca3157507fe37e8fb505ee19cc159828304560b747c681ff0ee1351e3a1806088471f843f187eb22be1d043cd8d5322a2108c51a83711a8d354e6f68a569a9730f457c937b1625351e61e8e1b14ad1d0e08087429a230f9c6884d3b80ea0472694c3e719eb1be48ef474599ea01841f387451a2330348ef4cf580c20f9c3a28e0b020219ac08e825b059909261f38e0b23be0f3c6e382490d1634ea675c1010cd60b3412e869499471f843f1915f0e82483476c4c7995a2328c25f8c7895372a6c55c4abb8aaa161a54dc1010cd6384a4d5cc69187a2b9a4d0c7e10fc6457c3a0920d18d22d6a4b9d4d729522b9c1e494a90aaa1b94adf87e30e82458c0f3916f026e1aac67a8aee92cb3b7c4278a468f6302c46df474580c2160c3a286f927fa4f641e58653201e18d431d87a329ae28ca3a2c0610dae1cfe1f381010cd6526408d811d007a037a36bc3e704ee51ba30cd3c7238517ce3c88a0a8a572b441e787911591140e0b283690e9d13ee2d5869285f30f1c31d8c3d016a1cfc3a293130f121da417c442f811e09b2050c55914c50186050806113490cc64598aba865f22cc4d0429584ea0b5414a40a18142225403081538aae2b0c2b98db70b0e1f8c8b194630157455c5b940618142155421784bf00c20a0c19880ab1bf614144b986530be615f421c94a9078e09d440a881f12761f341e789ab129a0fa49db8d4709de5254675859917464ec47fb83df1f3213ec3c4832f000102ae1988061050610bc2aa80a10b0615f46de8ff92952207c21c893d0f9a0f3c4d5894f07d24edc6948d47292a35bc05585350b32054c8d785ab007a140c30c89648663028436b80a100c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c05083d717ae565c3f191630fd22f4a1ebc04b175a02840258bd72b2e1f9438a83d716e62f4c3578eb522ae2e4a1ebc0a100962f5c4308bd28717010c74a433581fe312c97a84b31a46332c03885e6862f20543c5881a82c70f540648163062d0c161ba9326855f15c445b423b8ae238520d9c36f12f1042613e80d2809708ec0258555014204240d982af0ae2161c3f087eb22be1e6c460830523c62a1c6f38aa6860b15c42c387eb0f36184c18282c995de362459942af973e2c641b283b9055e378c5a742af94fe2e7c1fc879322be251c64741b38aaa06cc16482af135a263c182c57106ca161c07387e107161e0c35442af87aa03241578571189e161c3f5879b060a0c5e97f8c5503e214cc0a5841703e50c1666c8aa6855f03241ea8b9f18160d9497f81f119b204dc0a58797055e11720d9c2c919f606ca164c3d707b2184c6d6898f04ee03f406482c90eae095c08a41b38aaa06cc2b88e34836721bc5be41098476012c2aa80a102120c140d983170ae2161c3f087e322be1f448b188c11b7a0cd4174837515f63094361816123122b2218bc9ad1632108418b833581fa008c2098c490a6614fc0c484950c790c5e1dc8555133a22da0d9c1090aaa0c5c2b885870fc21f8c3f5915f22c61e6c4608335036625846c489748367104c174958506ea47ac355880701e206ca18bc555135a2c6449284211c610c16050804b047604242aa83170ae2161c3f087e30fd6457c3bd879b1182108c4c18e27071e0c144d4442388e6108c07e81b288472a74713838f084511ceab48335950e36245494317821226b458c83172ad2267218bc4210772155445b41098aaa0f5419a85710b0e1f8c3e3810909b226a4174837504560c64a1f8c6682c703241ea92ff0eb207c4209853902960c5c6844109866a15542b885870fc2457c46087e322c611cc0b1894f13060edca8986f3021226c20b1c49102c603f47734473866a15542b885870fc2457c46087eb0f3611cc4c18ea91c4d11ce2398e2707b6200c5a54473aad22a7219ac9ad084211cc19a8b7d09b303241ba822b2322245c13c85e7010e0934a124473924a267407e8162884355a47d443359c4e1e643e688f317c108ee050804b0476155419a85710b0e1f8c8b18ac10096028411d83350aaa15c42c387e30e820fcc6a54335970a29c211dc555084211cc2b885870fc21fac8af87830f36230426c852b127a28945208a4d04ee0fbc07e836507b205a416494db04760cd2295c5870fc61d041dd937511ae0f645cd44d98ae2161c3f0878307b613641c583bb0d52293226cc3db116d11ce5388a7f173e0d9442b8be08843108423985550ae2161c3f0915f118214ac3f1916305d213645128a4110620ef43798631109513662aa85710b0e1f8c1e882e909b114ae1ed8e1489b30dd46174473935a29c40a98acd08e61b1c5a7447387b62f645f0442188e6155421085710b0e1f8c3a084d90d5a1f848af88c10dae39e42f784bf0a551b5e5128c69153917be23985550ae2161c3f1874109b21f848af88c10bde1b1e07e88928d5b260ca09893c8a5719ac5c0941314ed13665939413148110862aa8b7d14e210845a78c69133a1d24410951323de2faa239c55507b610842b885870fd61e6c71388d7148d10865be8d1514e10e3635595848497458c1de95850de6039c355863106ba2112084c63104ee0fb41ea81db23420aa442580bf04960ecc16481091019012e02585830dfa0e2605082db8b06375a093c7011bad012e0258126836321844d441278aaa028409381b1135907a64d68867131d06c62b885870fca1c54208898303620fa4705915713520d744c786c51ad9049e2aa80a1127a26b449a87e30e8230f409389608363253c49b8c79109e25d2093c93d126a1f8c3a08c69130608ac609404b814206c40f482db29262ef425f83890096482c57c404ba9262ee46258161114a0e54ab48b8901fe155425f85850fc6458c3e387e10fa2238c064838d03e22ed4296847308ea18d467386ed026e4c0463e84d907161ab402586c7024e10821c6d163176a339c265838c871302840d881e905b6524c5dc8555177a2ad462783892be90b6e44a80a10b0634a42aa82db0dae12fc3968b4318f214aa396cacd0e962e7a36bcba32b7e2b4216dc58305b50e4e384872c85b70f9467a41e983d20b6c44a8a57126a1f9439d9569171205a46f542db83d202846a341e9836215540508fa905b6161c0f487e314ae2ef48b1888483d33ea41c981e910ce2a9a0f4c5550b0e1f8c3a08c4f18f23b7c65189a107122d0c3d881e887273ea41c98ad1097e455c2f743938aaa161c3f191630e82313c1c48ce714ee31a48ab8b8085b73ea42aa8beb177229c45668c410fc21f8c8af8741241a31a45cf915716f907ce104872f022906ce1f69165040e14cc20981890cbe204408a803f03e506c60d991e303610926368823587262e220d8c555014208d40d981b12926161c3f1916312ca12446e3863105b62ad20d8c1b101fa008c624853326564734094865f00c604720d8c3e71c160d7412485551f521b5c2c387e10fc61f948af91630e763bc40b38c730362038c69d46d79f52092446341b38142160c0d986d692cb0e4457c46d78dfa375a0d9c235014222542aa85831f521b5c2c387e30fca458c39d81b312ca) (ReplayFast.packedGroup 6 0x3dc0b182af149a55b453886c50da20d9c16989a08587025c00642afaada1b44000821318ae0abc2ac83db058615c4acb824b84961f8a161cb9f06ce2c7a157cb190d8a2bba109cbd70d8a2e4a0bfd48f06ee05fc209871682c70b1402b40b385a6226a02bc0b300ae0f440b183d70426280c4dd85f31429084e0f1887082c702cc321805787e6160c37e8389092e0ef402b82c3146902ce05981630426155c1eb89bb0142283c6ef95968427033431740b387e6160c37e80b301420f5c10989bb0a3203fcab48335023a3bcc644924b056e410a109c1e30e5e280a059c497077a084c0598df1077a084c05983db07f61e643e68a710aae565a059c3db0ab202cc1698b19055e273a109c2131be20fcc2c186fd0b0603fc5b84213877a02cc169888e81670f6c07f80b304252c7e1158d4090e30f6c1eb80a11406283c4dd8a150aaa12fc2b883bb05ae4822321c0cd07a203fc2c092c324fe180c321876b819a192424e42c5aada03fc2c08c4b02ee05f416240f7a2ee515c06180b901ed0b1693f863f258621c498442c387b629ec53b40578b0203fc1ed81fb08ee12d432c803104260b5c58f40318ab20f6c16982751b121b3c3c987950ed630243a0927b2352028c018805684271b3c4e7813d162502ce2ac83db03f60b4c13a8c571b121b3c3c987950ed61d048d480310166302402b865927660f5c501405785860b14109805698130754092878885170a2c4ba4bf187ae27725c2c3bd12fb22cc5a547258d8a22aa145c725077a0a2c4a98ebf0ae222cc4be428b87b60b4c920828a91cb154c53547258e4a0f6c5c28ebf11ca15c470a892a970b0fccadd8b848e4b0ef4ad583db0e4a3afc1e885711166565c3f18e4706ba2fc449c472587e656ec1de83f307b60fec3928794970b0fcc0764b71991a147c842488fa92a223c4e74b4397e21f8a42fc55910bd1e1e065811a8dc7321c3c386e2958331d42694abb82f2541254fc5652a392a0e4ce811692cb15ac4b2406b80d612ca53fce8f1d050226048808900490e4ea9390ca81d304042de82cc80af015c1c980e8948717f4259443f810a144c21f45e98396071c2dfc0990a2d082630f8ca708d503de2df85350a6613bc104839f01ee105c2f4813493ff025c0e3485d8cd621724f9c397198527866bb863e840f0fb4209820713c2046a4f8c09722e11d9e16a876693c3062431f49c9823e14fc31f49b382ca0da4af6492181fe1604961827f24fd1e0641987811241246e368891b1741259606591ec928b25940468944935702646e849a18706413a38bc0f1012e05240e3445d8192105c22e817d0e2d267607d802492e704042dd4965914a312c1d0817702fa16fc1a39426928f04044634945989603fc0bb817d126f0d1c08a49278a2e073a490c3c129f5247e9e7940d1065243e62480fd02ee05f41a388c691a3091ca3a889306fa234246bc0850049234607c80f319420092448c1431121231e04b8114917f1e6c3eec36d0fb922de1b688be829305240a8802491231acc44848a786fa53ca444c22b070636c2437c279284d2186419940d27a1213621c85990d7d136e26584da8e7f0d1c9b3811e8d8f0f6c0f745b18162124a142c3dd03ae0b94142453f81f651da1a5c34b142614fc36385b08e5b1fdc25a46d78dee540a363d29106ba1bdca8083e527de26ec50586af1b3e34922d8c53f14260d2c39689270a7e284c1a586c711121cb436b85b08e5b1b1c444873e8d8f280c418929106fe1cb436389e713de26ec0818a0a8e5b4a4437b837f109a1cb44dd484d8ad2279c4f78595067215dc507483186f24a42396c1d7139e27744f3827507c60be229fc34b0a7e1cb44fc883114052116a928c08901b20346608d34906347bc4e2866b0ac2222c4f383bd04ee547c69a89ef0c62229caf4472d93f224ac509872d0a7d203690f87ad0c620d7460747ad845646443d68cd3122d1cb6a0489dd13760f6ca7883bd13ce0f441158de10f2a3e041fc89ef06ba0ba44688c668a7f284c29f892b140627e44e7872d0ac24f344e285691116279c63b880787a6332c0a5865f03ed14fe40389f11392274c16991ff0a7e1e52403c9dd139e17bc4fc416389d6058a2f7c5610bdd1ec61ae8bf08f170d7c426477b8ac646a23acc0ff02351d5e04d92b28e9719fc80146ad936627cc0a189e08697284c501834b142a1ab43978f5327ae02c409b83cf0c6a15844e783c7072220743b4944b13ba0f9c929835d11b645644f7941113cd1cbe4e7872da95226ea36bc91f016a2482363c66f13891ab64958a03142a18d4a0489bb110a32dc40f80b107fe3b9409b8a0b0286279c190c3d10456464490f8945074e0c82354c123001117be16983db188d14fe8b183bd27be27fa1a5c34b142627e45018a15077a339c410879b1086277429f83dd138a4f34495453f8ac254744959409139d14ae37d900e86970d2c4fc8a031376285444294a91042273c495879b108632e44ee434b94060d2c50989f9137627bc50a83d90ac618d44958c19279a0b5c4ee434b940627141a589ef07c215844fc89bb142a52a431a89cf183232dc16b80b1238e27721a5c9f9137628546d68d0b0695125621085232b7d1246362890e88e705a40b38a9e8847108c521813f14b9108e09d813d16d90f5e2ab83d688430f84362815e87af)) (q (ReplayFast.packedGroup 6 0x24197859f0d2e0f442ab83bd07c615cc2c380e70fc61ec453146978aae0ef494082d316150cbe050814f07c615cc90783bd0aae0cbca2b865f01ce02140c2835d038d19161e4857317f236742c391d50c8902ce004859f0b8e1a5c2ab857301421f941f1857303ae068c5fc8d9d0b0e1f8c3a08a57079202cc10a86448fcb2e9c6ec8a4e8d2f028434b876398363afa34bc14f0ae6483c34b872592ae2f044c945c78062167c00485c70e4a1d8c56142c38e1e0d741614763959202cc51247258142483c353805d127e47fc3ca86f5a2c61bd2059d3dd10361f2435783c90aaa36844598d3927cd002600480b30ec61c922f9c3e30ae617cc72382d306ba29c41618b188ec7155c2b98587189a1f8a392c00917711986ac78694801302cc004859f00621c9433086430aae0f8c2b988e90b0e0b4c3f18a3528d22c4a392c59f016615cc392935d0ec61d964798bb48ec71f8c8b18bb527ba295a392c55707c6160c37e8bf901c6323461640b38012167c01880b28ccf025c4e440b38166190e3b58ebe8167155c32183db0cce1efc0598a868ccf0f6c47482d3150d19864b284770afa15ac1e981db0b0648d40fb854f0f8a1334333835b0605190e3218a1b07922ab4a4088b28c874d744df8e0f155a520445983c71b2a29f22bfcc7f142d0ff6abf866081cb0334155400980122fac2cf857f00620ff4321800917720b5c2b983e310be29c202ac55907c615cc6ce8bf90b0e015407287e322c61c92004c59f0c8600c42bf83fd00121c9c2b98a770ab255cc2c380e30e5f1f8c3a088fb23511c9e16b85f2801315cc0048a55079222cc5d944b181ea12c2004c5830e06167c1f1857314ae15646ce8bf90b0e015407180e50fc61c9c02a85730ab2161c3f180a103461d0400481231dc900262ac85870fc61d046ec88e100111c9e646872709823fca393d16311be1c968c287268c8700c456680310b3e15fc1fe864315a2160c38bc70305ae3ed2321ca1b0c862acc5568da109822aa432cc513013247e2321ca1b1c1a26fa2e3c03115690ff62e385730cb2190c24b8c1b07ae280450689f518820b5c3f5879b07fa0d9c26c89ea8d5315f4a2e46598b8e160c32c87030e2e1aa49ae8653201e2b9458b8de317a91aa61f185730d52385450646a987c615cc16b86a915362c3238bc573122a2bca354c55311e647443f583b90f36272a32cc659241e1a9e0a78697a8ae030c05c865f192a02141c181c68b8f369c2e38c1b156a0b5c1ed89c3113e2b1a321cc1b0c8519664b280a08c87125c05045c78b8e0b5c1698a848b8f2acc16a8a7c8aff160c4d6805d0afd167e02b8b2682db04dc32140a387c215cc2ab85871b3a2fe43f1816d0e821c9c05187e685870f445a1859a83ff053ca2b818313fd049e1c082c30819015e02b859f00622a4c093857327420e240ff8a41079225f20ffc381029e57c44ff80b901863252093c59f024e00c40ff8a928b3f00c45498573170a00c402b8a930ae6155c2c387e322c6171c2cf8c1b12cd191602a86a903cd190e1c0820102c227fa2d5c0970ec9015e02b8b26892b18c4aee40578062015c4ee83d712ea1de41e58a410ab22a4c2b995bf0b0e1f8c6628b3283ff15cc56c83c712f9054e0b38494824f01748ab838880af00c40938bf100ae190c0ff815303fe28649da8a8c83ff0f4c6c9813703fe2a3469e8557077a0cd6357881b11661f24a214057866a16ac02b45c794724f7459b45ab8ed6167a19ac3350142015c1eb89d713b6274c2b88744866b16ac2e3864282a715cc0a983bd0669190e4de89d50ae618be1de88b28b8f07fc54945ab93a22a2c37287e322c616ac0668b37276a1abc51c92230ad621a22d5c59f0b5615cc1ee8e1513b629ec4e345ab937a2a4453c85571179167e54585730b8d049e01881270b3e01742c186fd05b5167e2cf8583246a1bf416d8fff19fa3ed428f893f0c3e15cc34a86970b8e19146688477191a15f42d580e3099a2fe42a8854e8be7155c6fb45c7966e2b4c459459f87ae248a093c59f0b060174093459f8b0615fe65f907480af27440258b348063015c44a803080af015c4c142f58d4e0bd2018c05700622d92157c581079e1f5c3b193b680af015c157805700624e5c4cc45318d8a263a22ecae91705015e018805708ba22544fc83d7092e295a22ec0570062266422e892a80c3104c030445d87ae117402e8747135a155cacb87e514d61c543578eb522ae293222ec3d7079611742b889ad082624f222ec3e90b3e0fee1fd8a34882715ac995853103ed0fee5e08a6a80af015c01883fb112a27e21fdc03100ae22549da8bb485170f5c495417f827a26a202bc92b276a26a2018c03100ae2c9a0bec3670e4900c614582af00ae0a2c018817f02f900c602b803102fb0f5c4f3417781fe16044528c4b072a05dc0be865f11020cf42e3434d8f6a315461481470a6e1172157c0ff2ad507ee066947082ff0d34523403180620eec2ac805713ce2df4acb91d51b3500c62bf83bb00ae0a2c0fd80ff258619640188ae7019a1dac490849c80af0a2c02b82af17e205fcab68388855f0b1415743898da2000459986c5169d0abe24b82af14810cd64598a3a855f27749da8b4a82c737743f1405780ae0a2a07bc08f023d015e02b817f01ee058c1578335128a28d219ac05702fe) (q (ReplayFast.packedGroup 6 0x27e41de87130de5049e184833505ee01bc16d80b304ee0f449fa80a11f520cbc1a189c50b8e27e42748127101a26da274c34313dd0cbe19a82f700de0c241a183d104ee0cbc9fa85228907000479e84e91fb10c2619a805d05ee01bc2c18483246a0c248c185830a32338a184c3351d7e0d0c1844483866a3afc1a182f700de213c184434387ae0cd417b806f04ee0d0c3248d3486870cd41e882f700de09dc05985830df24ff435384831d7e017491a834319fa034a241c2f700de0cd424183d68d4f160c17b806f01660cd41eb86f927fa0f4413b86a71d7e15c491a8cfd01a62ad46d68e148d4f0bdc0378335090709dc0669190866b0cd405080b307ae3ea42414335866a02cc4e285730907273c5e08a0a866b0cd42b98e4d066a1b943f191630aae120c30bcaf911722ed219ac0b30906185c9ad81370d4e0ef42ab8ac9066a1822353c0b31569190e0b08dfc8907455c24185572b7e15cc5cd8bc115dd120e24187790166253a304cac928022a1a241c6090ae6155c2c387e322c60f2c24182e906e630bc316940114d5120e2b985572b7e120c1148b9a890715cc2ab85870fc6458cadf8a490d5e120a30bc0b312bd182605988788b8f0f741f089e885b70b6c1eb8523814211e61848a0e817b09f40798479017a02ba241c5572b7e560c51444218c7e12721a8c10119190d0e0cd8d7d06110b6e2c1832f0e020bdc03782b31ffe147c223834305b60d447cf42db8b060cbc38082db05ee01bc163934686a34a6c2418fe48687160c28f832f0e02323416d432f85ee01bc1f383cb181a102a110c7850fc5083e07e83ef27c606440c5820f0c7e0882184c4e30da2497c00042bb9e1a06ac724424b86ea53ca11dc6170c3a08ca118c231299a245a110c27d262902ce17b91e300df02cc8ab806f0012138c018819b138a138c2c185191e7e05bc4f7415f9a0a05bc8af87e12b2e148c210406f801202cc2cf803100dd054e5638c7f150101be0af8c7902a60f9403785530ab215449958a6a82a7057c63c855302a62e6a0afc3d70aae565c3f187c70ae2257c56488b309b60f1c09b8343150d049e1e883bd1a0a05bc4dd874d0f6230aa059c0090166049c2b883bd1d49049e4fc80b38012167c01880b307b608ea059c0b307ae049c556857104521d1c50d412794fa0f1c2b888b3155902ce2ab8c7880df04dc1f1857109c631e40b385230e9e057c1ae86c3270601bc90040098096001400480b3024e26b2059c031000a02cc110824b0ae6155c2c387e322c6261c8b7424b800a02cc5384221944227047d48229158902ce0048005135a1de41eb8a0e8097167c0188009000a160c059804b03cf0e04999416d85761c62025cacd0ae60f2c0b684810096283425f86350ffe26dc3c88a0482db2b3412585571d7e03341f189128167167c0188009000a2b341f181d7079605b424081e70702194c1108b1704ea52a4537814f28ae02c40594221963212fc90c41e78902171a0b6c0310b3e00240028acd03ce2f5c58c83e30ae608842ac89ad02da161a0f3c0310b3e00240028acd04962c64110855903ce0dcc50795bf173d079e1e283e30ab215cc50785871b3a56fc3f18161173e1d041f282e906a2230c0f3860925a2209a110c9ad0ef229c2002c00904421204002832f024e0c22316c6a714690c2601883090c5a01744b0805d0ae652a42d5462d80ba25842cf8031061212040029457016201740a783e303ae0e041e582750c5902ce05983908c5b36f4059c3c70c7602ca184c481000a049c02e83090fc6458c77843fbaba6161a197c00904421204321800484430024197838104420fec31687630ae6298c6ec8bd28ec7483c3334697823a046c042863e87f70cbc11083fb00ba15cc5858bc117a50fee9ae869707f51a9e6ec8b128d2f15cc6ed43fb80ba15cc1fd45ab8b5624e2321c3810b064cca0b6c7e30e821f848af83c502da079a316d20f029e515c05c80c30cbe325404281c68b572f04496432f84420cbc05080090b561de42cf83e30142155c2b985871b3a1f8c0b091630c8618b450593dd137518b62b985570b0e1f8c3a095bf07960fec1148ee512222e6a2d5c59f014215f43bc85ab01c64d8c646927f24e2110413f86710c5a1a5c50a89bb10ca015234bc5570b0656fc032851f0df2188489c91171bfe44d440c8681174516ae1f1855717f10cbe197800889fb0d6c974432f814201742cf83e30ae615f423b832f0aae36745fc858702c2038c3f18c8d24fe1d0403289a91256326c61388c3127a15ac27e4221801200c42d582208c03023446b45ab8b562b0c1c0920f079617cc6968405074200340468085004a18fca1345f38b061be49e545ef8e0a073a2d5c5ab15850cc630083308b574d7451283c905c515fe2bf8a22844300240188220865f570c24f42e392920a5eae988b28443253c4e291f101421de451240b3902a20743c4876905c6088414b4009816626b4004859f00620cbc2d585c7159a17cc60d85ef1631171e0258a0e8b5702cc5dc432f816600240188abd175215cc1de88b31799092e1eb8a008167171c059859f00120cbc35385ab0aaa15cc1f1824b0b0d16ae05086970ae615542c387eb0f3636243f1874107c62fe40718a350b561dea353c0a10ec6028490786a70d2f15541de95bb25010cbe2e380b30b3e) (ReplayFast.packedGroup 6 0x167a2c4c54701c6015c2c485ab0ae60f74101915f0f26171c1dc94c706da24c22c4c5470b5615cc07183dd0406457c3c98057020216242e3d49d144d16266c48a408a8f151c4cc854712c219242a386450c5e15cc321855900ae260c2e3858900ae260c1ee8697134a3fe4add8c3b1a2e1eca34bc3dd232a2692322c62f0c86151c324805713061914add866b043a51f44d6878b131d19161ee86448c9318bc321854712c2015c4c183dd13620b64322c6cf028626a2317c6430a8e18ba321c547127918be0bb862d80ae250c1a889488c2f015c57346098ae6216a2e3c3dd19c1148e0bb85c70a4517a65d3814316b9151e0bb80570c12151c2e385730bd2151c2e388e507ba15cc1db885a8b5705dc512454782ee148c2b985470ab216aa304cd972902161c3f187411b1d17a62ac85870fc615fe3a0857e8b8f05dc5128351159116ae39785868aff23ec63d454780ae291a291c057153912460ae81df25bd1176708803085f309d40ea82f885c7225452b427d85c62e320bbc17704fa26a210dc00f029a1f2c10d427d82ee09f42918177135a478c01893a505c6263a13ec17723c60fcc01893a512ea56ecaa5898e82ef05dc13e4351a9ca1d043f18dab110d09f61a8827d13510d4613e83510922015c22e87410fc6308c4d6852398862662248c35104fa478c018814307e63aa4add86ce88bb53944c1435184fa24f2164c37d28d909f6ab4827d23c60b2444a8031058a2ed45898b9b17a60f641af8c3a8593478c018827d29ca1d043ca87e3058a0d4461180310aa60b2422e916d0ade161a164d49500623394164445d99ca2cbc6c48aec84fb22548f1956d2ad209f45384351912a0d441fdd56d17710d4602b8bad15f221845b243318d8a293213ec27d1896058451a8a4d14ae29041af8adf28421e4a171c36309210b6e1b1941c850f0b9414341fd94e2293435a83630d8a07f2143c3630f0109f68f1803083fb202cac140f9817a1a5c07c80ed8c7e50ec012405785ee03b401880b3001215c4143805703fa4d742ab85870fc6458c778833083fb287c5e08a1680af155c13e81fd05ee03b402b83e3050e00242b880b30b0e36743f187eb02de458c3cd82db029e361c0ff845d1b120d4216dc2db1b12185a16dca2f0fd228aa13ec2f7016603b402b800903fa09f41bb82e9050e15c42d5872518d61aac44141fd83fa0bdc059855701da015c1f18287001215c427185830b0e36743f1816102de1f1c1718137029e4e8426d8a4883fb155c17b80b3070203b402b83e3050e00242b884e30b062fe46ce80e30b5605840a79177160a0b6c0fe851684fb09f42a9815f131509f61f185711b3a161c13e816f0fd637d44c2428785ee03b40048031050e24d43f191630c110a1e1fd82f701da015c1f182870ab2002427180b30b0624d46ce87e30fd605843a091630f36571c6c4813705c6185a1fdc1e305ee03b400485710c590b8e1c085e8850f0a1c17b80ed0062253a143c55905ee03b4004857100ae02cc1f1828705d20ddc17189351b3a1f8c3f581610e821e6cae38d89026e1c941e5890c85c7078c29187e328d22572143c3e30ab224d46ce87e302de458c9ee898a84fb0f8c6ce816f12a903ce1c182e9048e51d49b9954f004a03cc13e887282130f4c1c18109010603ba0a9c7e322c60e4456140ed81da02cc17191770a6614dca2380b301da0b8c0a78d87050e0fcc0a991e30b061c0c329900f07f607fc1c18fc51f6a55dc678877287f702cc0a78d870f2a1e648b187cd07f61ee4289858b156e12fc6f943fb8aae565cad042e3a3c6054c14382e30aae0fea171c3f30dea1f8a084c38307a60ba4a3a810926e647ac012428782a6478c0599455050d0b6ead281c682a702cc076815305b651cc8bb41538aae0b8c1ee80b301da30cc1c18153029e160c37e8d9d1ffe058428b809d038d0b8e6198153135a15cc2c387e122be1f4468280b307062e242bf8bb482a7155c16d82e30a8e15cc2c3957301c61f8c8b180b302a60ee433593630e160e444c44547816603b46f28c330ae6161c3f191630c2d13a62a38b0a86a31fa457541ff86ee07fa16dc2e305b613a42ab835089d315cc2ab85870fc6458c63f8bbc86a30f741dc85732ae6367494080e701c6058416c824a85c715cc16d82e315f10c9e2b982e38c5e2c4a125c36704962e8a0a9c3eb0b8d03b68f180ed150e03b451a80ed1abe2c4a076d1e301da289407691e302a60b8c1938ac9295235443f188f3158615bc19ac477288d0c9e059945501da478c14342e3878a03b48f182e282a7478c076894f2952054c7d48ad115860d4455c84c11b421efa0a9c5570b0e474c0a94287a9020cd2076c557016603b4a2a83c70ae60a1c4598a50850f15cc2c387e322c60f1c37995830fc2457c0eb83dd250255cc7239151050e038c0b0878904960c9c27440ed816651542ab83c50ae6161c3f1874122c61bcc70b80ec8b8f091c10b42158ae6161c3f181d7079222cc10a86448aff0ba457d86431849148e49a8c23145d13a63578a48866b2ab45e08a7c82a7054c9ee857e865f1bf485c4309a3c6253a16dd455016504260f08108824f17ec8ee8b5481670cd417b806f0b0602cc42786fd109e48d468d40b386120d0c19a83d105ee01bc13b80b3065e0b6c9fa80a10aae3ea40938dc70c62)))) (q (q (ReplayFast.packedGroup 6 0x2ef456895730ae60f746ce80e30e1e05841b6824b17010016102816305b6001cacf83fb0afe15640fe84c10b161f843f1915f0e8200142b983e30e3208040718161012e045405881e5026e0e140e34005954e161454e804b000a219a2c2c103159107f61028ad11746057c00481fd170115fe2cf835116950fee44a82db82c6081400381a305b60fec59d8bbd11c6015455a43fb8ab233441fd821505850fee66882c485b7160c3808007052e0b6c20883fa85b73ffc003829706da35947e24163980a058c10282db157215cc1e488b317890b6e44a8163040a15640d182db174a2ae4668888d042912ee1a88bc485b725140034163980a001c3b589450afe0b6c2cf82050ab2068c0b183e30429058e0038ac3153a12ec1c081630b150b6e102855905b615cc2c391ad0fc515fe2bf8007128a08142ac81a30586151c10a42c3953a0b0c2b880088aff001c3b58945040a15642c285730a8e161c5fc87e301c615fa2c2cab5158621dc2c242c3956a2a7466882c28b0b3344a4e42db800e567c4a282050ab20b6a102c007062208122aac3db058b52748bc9462840b08140038099023e03341628a62801b003469642c5800e0b1410280990c3e155463291e52b7211aa2aac007128a08142dd80e30aaa295cab98a24891f0e0c0a48ec8840b296c00382c50ed6298c0038c05128a155425d8a41144a0f8c2b985850fc2457c04b956b28e2038c058957b040a295c0b08385038e04dc2478a6a8c2f1a7c336460b822a051c2f9c43f13390b162f982c48947133c25142c5858a001c188c0c907aa07c40a38c29012e10fc54142c594ae29dc30b888d144a0b14ab4956d0c1612fc188461794ee185c31685730e8918b630b862d0e4e167a316c00714c603349784617800e0a5c512434d92021cac1a34311800e0a5c1a6890f0c16155453885710b0a1fac3cd83108c17001c1a68a6289c3157427045ef87d64be226dc55d09b516ae2ae941c8213053c0844061879e01822a9c3b7116d151e1ee85aa800b138c0024413879e104a297c0fb0d5114a62cf8b2489930a0c003434383460d0a037c2f700dd002617b800885eb04cc17a443f817621ba1ebc1a307ad0f161e1852e83bb077468143278afa33ba188ca57076e290452682d70c5d0a5e4878030817309a4ae08270800f001c5898007017215cc193861682ef0f0421f40b98a52001e05c89a902ee015c00386bb052e0c44289877686230f1c6528a9c852f02e44d685711781001e05c8007052e05dc02b894f130615cc1e28ff906210f161e781db00ca15ac0fa81370c16203c23b84c924ce26b214bc0b902ee24f41e28296887f154c0a18220852310fc75e82911d7110fe811889d20fd09f62f781d082a7026428985bb023e02940618c95039210fc3f940b9800e09f41e78153105214fca38839f1102197c05c87f3192a5182110c5730442161a13ec54704fa0efc2b985570d621c4c378427d8a8e15cc02b83c704f9151e04b8007070a155c0a9817700ae2a741df8547030e071c09b8a2528c6207c1ff92b903d5151e2ab8177144a0b6e5648aa702860b6a207c3ff161251c213ec8b316f107f61a88be682a707f42aa862d03fa155424081771f52054c2c341fd800e05dc02b81fd0ef231445b98ac317ae09f42df8b9283fb05dc02b85570a8e07f41a88411120a2b120feca6b14e2015c0bb80070a8e07f41bd8a63101e04dc04b840f28e107f62ab81fc8a8f291c1e286490a8e2de2324ca990ae619222a3c5711165103e36f81c6864f0f0c4594007800e2be4003817700ae155c2a386bb19e63fec1938513081e18b62b9862c881f103c5544327800e151c2ab8177064e18b660085868c13458c1c84547800e151c0bb805715562d745d38573077e22ca207c391103a1eec40f87cd0c76103c25d920b0ae62ab22dfc6b306c61b8a2cdc6b32a6d0c9e2b88573155d001e2cd8007064d166e003852982ee2a1a003c5290c96155400380570c12260a294c0070c5912360c39170800f192c24680068a47038cab5448d8ae6166a003c5230c9616fc27181770346015c54e83911bc6207c41087cd0f36339429486bb012e001c5468aa10202229a003c6af091a3d1c72280810e42001a294c17b030e0614544865f128d123625d858a881f12ec2aa841f081e14a4246448f8aaa12ec20f86970fc616142948527091d1a5e3db87c718b5192e02b81770a8e2b0c2b983b9111a22cc5b6459b8722207c3e6859a8c9322cc5ba464586ba53ca304c3b907ba1822317c3d929d916fe2df817700ae19244a745bf80ae05dc2a3862f1f520ee42c185570dfa160c32285bf1ffd19161ee85832ae6367407380e302c20d742dd89268c5f3ea42ab85870fc6458c1c8958519922a522a3c05702ee151ca4087650fc6458c68345478c5e151c02b83dd0c9620843cd86448c9326b44d48c230fd61e6c1ee8645a93a260a321c8b1184518be2a3862d82ee253a2a3c9650a45138635a93f324521382291c5470a46015c5b285c786a22ed22d5c3e316751626a3a80f88a8f295c291c5890b5615cc2a380e307ba080c8af87930a46015ca4e89528b1316ac2c485730a8e038c1ee820322be22822d5c1770a4618b42c445238a8e148c2b980e307ba080c8af8793020216aca4e915f0fc215cc02b88f315c116ae1ee8d89293a) (ReplayFast.packedGroup 6 0x470c407881d026e1da494381f501620f5465f895704ea1fba02bc005132a252c4d385bf18a2263202ac00516a500c600289ae80474fcc35a8316800f04042be852f08ee278408d4005804602cc02a803100ae0f4400291b10fc624d2002c02301660014003893c8047008c07380610062034407e81af02be2df410780c70231057e00289e72bce2de2068c06101ce001401189e7153a15cc10a40618046001c523402381a2039c01880610ab2057ca0987410fc6161c2b7802308f1018606880e7000e2894171800700c229341ec82c482bf039c0688005006227140b68da9141d03462b9806101ce001400380d10ab20f04110858702761f8c8b1828a81a326ec19f8a4c80c303441e0855901ce06bc002803100c2057c09d8221040211e20afc0051416283c0bb88411389039e0038d7881a3001c5358cf90c8601544dd4061912e0b0c5054007800e0f5c0af80310aae03440fe815f067a001c1a1806115b6058c0188a9d0ae60f74ab98d9d01ce05bc07181610c8905be0b18061000e0d0c0d18a9d1a1615cc723416382be0cf4030800706862d920afc061000e0d0c4c140d388ee499a030c031000e0f5c0308e1101a50186003806106d60f5c0af8be70e8e155c3e98b1282bf33e4003405d83b619ac02e40d1871a001a030c0d1067a10444d6806101a7001c67c8909159103460038cf91769016613b83eb136a0ec402c406f8cd6016613b83eb136a46fc12882cf080e0aa2003c007000a02cc4f3833d000a00c40f389f9141e22346d489c4800f24ac0188163000e51544c140078062001c02c827707aa01540ed8983133201bc0a788830756020c6ad406f8062260c4a780d302be263a02ec57d26c604340684055800e001475f4031806201740b740318406017402a806f0061080e02e805508ba2772068d2e30ad611dc2a58d770882153c06884cd09f90186621806080bb080c02a803100ba33e4a6b8a6a8407015402e83d7055e0154018805d19f215545da405d840601744dd8055097e00c2101c0550062058e00380050711017602a803100ba0fec505864327e6283c41080610f3627e46c48747139d017602a8031035e017420889ac80ab01540b18005091d015602a859f02c600144ee806f99f22d2a02ac163000a01bc02a84c90ae608a42b98c3516f101560b1805507c6001403782030982155c0d7833d1b2a577431884bb16ca1254573420387c600144dd8005067a27e42ab8203035d12561698c1880ab058c002806f092a13242b98229120e01545f344c9800a279c25fd511141512561f18163000a01bc24a84bf0983291c67c8a6a897f06bc19e95dd0c6212ec2ab8b65106e2e0225dc55719f220d45da44958aae0f8c0d780051376285419e95dd13f218c441b448f80de360223cccf91591058e0b1894e871b1d1c1eb428ba8c6279a0b7c57f1481058e0b78d7912ea24f417b834302c505be0b789a907f601bc3fe892a82df01744d68557051626a44ba80070c86308c1f183d513061f8c6ce814f22c605bc4c78c5118da0e344cc416387c6058a22ec015000d0fee3a38006814304b40ad405d81420174003438988223afa19ec779035d05362ff8356802b0cf40a388ad029a0054648433d9852150c1cf83d503e21e3c0fa414d8b0205340a388ad02160cf210dd48d1956060410d4331866229c21a8c3030f5247b210ec10104390b6e1cb93808587132c443424b8d5a092c5af42978d8a2e22125c13b027e2942103c53303ed081642e81010cd612cc2dd807282db0bdc44a816c840303f4103416d8402138c002816c840308042088205035e092c3bc85710aae161c3f0915f06862d941a188c11539092e10084110ae20d0c523821584522de2102c1af08221172100c005016608044f342039b2a273c16984951831080600281e683fb03f43c341af800a06bc2b981fd01420f5c05989e30786242a0fec00501660f5c4f3800507ae079e3218a0a835f00141eb89c5000a02841eb956908f105b62c195690e020e1c3fc925f2985028e8b18741079230e40f5863101624d92004cb3b07be2e22002c00512e60022006c01d091d002600280a30b3e00241f182050ab22fe407185ba8013028c0038297001200342c181e71539028e00380092b3e003400282050ab2028c0d7843f069a240400780cd09462f5c5f58389097e0f8c0b641af814600240038005087e22541a68acd001e128a051c205000e0024acf80a306a2057c5cd40a3800e0024acf8205112a2a9c1438ac8801300240518547040a068c0b140a381460022006c005013208142ac800d0ae6047c08e80b101c606bc2cf83e304061d343a087e682c7156410a40a38a8e081400280990b8e0db4412400d800a001c04c82050012047c05880a3052e003454e40a38ab206ba004c205000e002414b82c28013001c1028351128a2b22002c205000a00240b194550145058e0038009121e00141028ba515720f7404b88d1104a0d9c5c54009800a081400382db2b3e2e2c44a8ab902be0024051c4bb16d5012e3439008800b058c0038583000a05d40b18007000a243c10284c9009613040fe858b0fc61fac3a0879b0402092c7c088e30145092e2ac8b8907ba46a48a9949d016204dc4448b5a84030014468800683fb001c4878205156a162c3f5879b1f022344553404b8ab2)) (q (ReplayFast.packedGroup 6 0x906a3a84c280ff40247f98fe5089e3e348048eb71f6a3e7c2198ff280df39240d28f0c80b3224c052805903b60f5403783eb00b20f5413b81db199e03241208893014a547c123832500fe236c37d83050b9201a40cc82ef095a0ecc6f78dd31b6a355c22487ae860b091c1f58305000a016446d80c900fe26b4120834b00621ae44cc8983108e253a125c6fb27ae1be203fc005048e016444983d501920904a7e807f049609b461892d9113226ba125c05907d60f5413b81db136a547c11785bc80ff01641ea83eb04ee076c4da951f067e01fc2de405991260404002889300b20f341e8829f048e0364136826919b6092c1be834b06ba183405883b10fce1d2441083b5110a535c4bd43b5a9ae2e021d8c00512620d2c35883b1076a200c53443b58c6a20121d8c3b5278e1bba125c93324b6010c1be86fb049633cc35d8f3481b30294089950880b3224c052951f04ee0fac1eb8059055201fc02283b101b2440c07540598c62191c00d805887af547c449824704ee04040528c932a2e496ca848663045a0ede96985d504d90e4e13b952d234108a62b4917704510e3e34a869308f624a2162c50f05890d0e850947f215d0cfe2ea92d2867b1ba43758232862f0eec1fa937a8617019c22242ed87a20e0ca86830b0b661854176840685a300145d0836316fd0906120871105d60b42186c073056b129c27a424980460342102d3f3081e207a0b7c5f90bdd008e002802302de08145bd8a6d06da467440a88210f061e6c9128adf15962d347b98c49173a039c3ce420582de008c1028a71279a4fb4124836d03aa25441dc834305a609d456f879327a6347c5ca4249a79a4fb44a88b5716460d9c169856518a634aa102c16f076e2df20ebc005154653c20b7c00502de008c37e81d7023208147b9891a840b0db4102837d0491081600280e70da242641698b5283af001408c8a75000a559ca78416f840a008c0b793cd27da184c0eb94e3279a0b4c19e416f82de08160118205056a0db418b830d159220cc3c087cf071e22fa186c2d906da15d4291830c862f0db451283dd0fba1e5c38a8a6b0d661b9c903860d14b6025c28a846e856b08140118a47153a0b641ee857528a61e4c3ca915f0e82343c0718b790abe23eca424205856a0db41c98023056a29dc51283dd062e0814520431786da0b4c68f8a6a856b291c54e83dd0711008e00282b517d20c5c01182b5076e4f349f6895106da0cfc2b281ef05ae0d0a19fca3d05ae0cfa1dbc36d14e24674410879b244a2b3219fc36d1a3e299215ac005004619cc18b82b50e060cfc1c6919d10421e6c2a98b1d121e2d4a1c6c00514e90cfe002836d067e4674410879b244a2b3a19fc0051462299c02b817d05ae292c4688a3e856b0c5c1b6833f03aa467440a881b10421f243cd8833244a0ad4564433f871a28d40118317144a0f741b68a6b067e347c16b8a4080470c5c011800517d229c41b6919d10421e6c912881b0efa2b349f68b9f11222f82011c3170046467440d87c910660edc0f343c1811a0ce21dbc023233a206c3e4883310421e6c40a81d507820ad69e693ed0f060db41db8b4b1736184c40b86c505690f061b6802307274674410879b244a206c3e488331591008e0028a7500460e369f681d794d605f452640238d7628d4512857503ae1ac453b8a6b0ed61574265880f0fd2298c011881b22261f2428a859b08610c5e5be8005062e2dfa1c4d4712ad602c407187e72562344a18bca47062e05be9f6816e862f15941dd81d515ce2a740fd857516e62de435d86af09964f7c18b8fee86872d146308b2e867f289453585bf11a2293219ecb33050e2d2a19cc347023d0b8e00282e286130014aa38b7e85c754fc57142cf8d622a5a162c57728590b0e6e786ab0fb63114899428b800a2f22128ca7f04a2443422b90e684a3116c6e64249800a1aec1c9406ba3c201ac8fa4241845200544d680310a22331c24c42358d622de2114c1090ad2088600a93bf1359085659e8b210b562caa0afc979132616ac4c24109800a1aeca9386fd202d015e0029564802b00548f1815f289200540848056841f05b4a00420d8df6513a0afc15f130508062ae951c82bf057c62c801482bf0054184815f04020f741b6833920362e6a0afc15f040308041b6837d0fa908061008031002a0fac2b48bb5101e04dc0fa8399048e503a101c6a50cd21b32100c6fb2a7107f6002891a83cf00145f241af800a2c720bbc24729e905be5bc817d16b500560189449002a260a0b6d22909b5015e02b80fc823300145bf40fd800a269a060c005176102e60028b7680c300144bf4057800a252c42a898c802b005407e8b4a802b015c06081190d6a005417b86bb0ad219bc9f6857b101e018409b9213250e07d4a628395041a150c84d9293008a02e207ec0fd1351058eae686370c6a2c0a07ec0fd002a015c08c80c1048215749f9881b0f92058c16995870b3625620b1c55d0d8d03f602b80fd0231057e27182488233001402b84e3274a246a07ed3ed09c61b443378234802b005402bc0310ad2015c668836d07e626a44078d1f026e3534add4057933203f49f7805681fb034400284e318a2246a073c00529a103460028bba816718dc31a8af080c332fc7d8405792ea015c03093d7026e203c4d4406180ae264c2ae89970ad2) (q (ReplayFast.packedGroup 6 0x343c8d480e311f5060e1398ad082fb09f453b810d05520abca048b8106da259432985690d760a14407817d115604dc5d186c3250e07d40c18397072a0df41aa42858d620db45e88b1102c60a14861837d17450abe1548b810696361c09b880f14110aa6a248497069509f613e8bfd15a10a5e5c0813f14d109f64d8827397ce55a40be8ba284a7133c0ad424184820f5c16b855684830b5416c82408493423caae908a846f0a5c5dc4215a1261a14894420d8ce60832103c3bb2bd90676071819c83ef044c13e41b78d621abc570419d88ee15e48d2827f0969063e2d185ac8313159c181416989d204be31b863b17b904ae31b8a2c820b28cc31d8a6081fb059c0b48aa481b7320c5f981a5193d033e03d81d3075a0e6c00d86311bd20aa424f40bfa78e1bb2030c66f07d2018462184130696525427e81e710c6456408c4061912a26b400a81052a8a348c0308189079e0abc2c080db042a07c2030c105112a26b400a83e9079e01840ce80cf040e13ba030c3e9079e10141f4935f079e0fa4082812f017e22544d680150e8e0d2c8f1866f230e1c14034932b192215442b78559025603f41ef8273078a0dfc0304189820a22544d6801507d20f3c0ce87d726522ebc277412f83ee06dc299930c820b0fa49af8895135a00540c4818f233222544d680150312063c60a834b0cde0414af88c91252604ba10ccfbf1c8206ac782412f8a32067c1b9812e820b063c44a89ad002a19bc08285e7025d06de0f881f7036e086210ac3e9276e004c277412f8a3216f448c412b87d20f3c0ed812b276e13bc0978013076614e4995412b87d20f3c299854102564caa0fdc205006203cc0fd4205837210420fdc36d0231053e1748015029e0f4c4d680ef0d3a061c1ab8257038d06e61b880d0830b0d6c210417b87620aec11f8d7b1091028e051817b0622092404b81b9030a32d45b382370bfe1884176811d0a7e00342f9418587a2251404b80a3037210fc2dd872b069a2404080814900220bac0e3831d063250d40bc85c505320fc2024c0c5009105ee04b843f037205ec05181c7023a03ec0a4810882f710fc0bd40a3887e0b44051817b830a32540bd83c081470b441e681b9080a0e7c21f80a328c218040e340a383f60c4421f82d1037215b41e68405135615f41d283a324a6567c09b8097023a047c07d80c5068e052424884cf0b7a1aec25384a9064e1b0c129826f0c1a028c102836320620d0c82682150572431a102ca4d040a1322051c39308f21b842b180a310110b460dc83f32b3e039c368840d0df219cc1708097023a03ec19c800d05a10b86141904f21620b843ba87c3098e428c22b84550892399c85e9317214d06e61c181b9012e0e141248c2901920f5430581f085670c5433a867f0d0e450210fc2b30c6a0bfa0dcc21f030a06e40bd8338843f025c2be81fb023e047417980c50192040407d83390022133c2f781c328c21cd42b683ab1d960c9c23d84a904a6087c34882630bd5087e32382a3043e09b22f7c097023a03ec1798339099e004408f80c903f60724ae785ef0882239a251c0651aed0bce04b81fb087e047c08e80c5019203ec0128011241e128c42585ef28c217ac17983850e0655842de90168bdf133c0e1856d19fd17ae26794611b720e5c15444a3812e047c062843f023a03ec01284a3020207ec60b82a306fa47d48ba826c8b8f15942ae83528b87115c98c4005800a2a3a2dfc0052a290d2e002834a8b7b0014a93459f800a559a2cdc0052a69162e0028b1a8b0f0014a7f4585800a4bca2c1c005272115fe0028aa28ae7001469b4571800a27322b7c0051319156600289708aaf001456b4555800a2762263c005098d154e0028b308a9700145254547800a2d622a1c0051721148e0028b8689fb00145d044cd800a2f3a265c005140d13260028b96898b00145a344c1800a2c5225fc00517d112ee0028abe894300145584499800a27da24ac0051755123e0028ae288f300145b7445d800a2792219c00516c510c600289ec88230014509440f800a28421fdc00513710fd60028b0687af001457a43b7800a2c3a1dac00514a50ec60028a5e872700145224353800a299a182c00509890bfe0028b408577001451f42b3800a2d42120c005167108fe0028a7282d700145f1410f800a2b3a086c00517d902560028bda80ff001457f40598a2a073a014c893021e01fc22380592a3e336c1c983d5079a09dc8c8824705060acc19280950052099c130809b021a05ac7558f831f4e3e549d185eb22d608fa0b5c44704823a9c7d18f7b090e05aa120c687127625344c089a3132e158c445410d9f0a3eac7f48eaf09423f32014c095048e547c02c8cdb07260f341d882a104c61bec8048e491fe63adc7da8f9f201e170c01488dc812b01fc123810d045a0254134410d848e0164a8f8cdb07260e5c93b807f07aa0f3413b91911126043419f82ab0df60994120800506961b0415d8fc4821b0fac123839706a649dc1ea83cd04ee4644137826b013a026c150822f0d821b5437d8fc520123ed480b900f1e1a1a0c17f898080ff016466d951f072601fc449951f095a091c13b810d0eba130ca3a809f060a09b4150801f08a6266a03fc8932a3e12b402c8cdb07260f34123822d05564b4c2ea86fb00fd0ec61db82aa860b547c2fc8dbb0c41) (ReplayFast.packedGroup 6 0x18455c819d054e0a2c1af8577285a14445c593d7026e0f844fe8bc50d5e15741b481650a0606b4293938b0e710676153828b27de2f2c145819d063619cc4cf94090ca60d020cecbc3041a06747a980b127ae0c6c339899f178a5024357865316020e2480583c7103a0c4c3b48c9928b50e261c886ed0d5e2bf21a0c6bb066e402a18dc63517850a9e5d2805d933e0a9c02e8b3f178a0f6c6aa42a780ba0a2c59f83db05a60ef4580940914b653c45b58183045610545c5405d82760c6c1ee828b00ba296c1538567277e3ac44fe42a7854e017452d94a91785017618d828b00ba2f0c2b0888b133e0e945b5405d86822f2c02e813a86830c6c1ee82a705b235545e2431b82762ae41f7948b13fa52545c588ed17890a9e8f1899f16022ae4145940914b601941ee94f116d60f44422835d06ce19945c5419d8aba15845df418386ea0c6a09dc19d13fa2f1c1538a5b02762e940c18ab9074e267a09dc2a714b62f1c0ce89fd07122dac09d836f06822ae40b38656868306744fe838916d60dbc1538a5b02760a2c1a095e28713455c1af419d87120a2c1538a5b178e0d7c9f6837b15720eb45e5899f2b3e06e45808b3f230a18dca5483e3102a32dc5e1915f0162159c974819d1a250eb6948828a87132e941458bc7054e296c1af93ed15720f741c4899e854f0d7c15388db17490a9e5e3828b0ad20eb44fe917706fa0a9c5b543ad85162ff455c88f516d6200c5e243a7aad20d7a1d2c3a107ba406c5e243a186e20aa20a5c14b07423c7422d8f1e8743116422b8f2687270bac1a5410b82160fec22e81430995042e2df810b07250d8e343914286bf23645e386c5171505de1f5817686a7123ca6b85708317062c08f4349814600c21a0c1610cad0c863588b80862f0ed424a94a907ad0bce1e488bb07ed0bb61de83c707ad0b961998ed285770d9c56f4021804207f2153c36d0fa9053e1bb814e832306441a54261a5664bec13b83cd1c32098446742978cee3e9a11fc38517e903de04793aa817b02f463b863f01ee009210ad00d042a19e433b907a84370f9c2058399081a04041a492b283e70bb42398b8e83bb169c79d41b987ce0de420283990eb906460ac819e813314544808099031707dc08e404b9fe6012c7da41818ace11dc66a417b970204ec14b416b8c2a0d020afc6bd24823cd20a8c6bb02b21af49208f18821704f405c40bb85ca1d9a010c031187e042c018889501a203fc4778021020602ec0a883fb08620d7c172941b09950546601854b10c60d4a085c031112a034407f88ef0b0d02ee1c9854708ba0d941ec88570171008601880bb00620084081810b02a215541a5821d081d054601888950372042c01880ff11de2254068858709d600840a8815f1c220bcc15d415f847e215c0b54151806203fc477889501a2161c275802102a208fc2c58c0e82a300c407f811b0062042c27580ff00aa0fbca37866b29320e9c1cc95a32b6a33aa085c03109d6225406880ff11de040c2c3838d082213f40d7836505a60c5c0f3410382061444ab680308207060408593ed020646dc13c41038206057c085815118425234a4583a1072a086cab6817a8207522c1cf948d0302040a0bdd26527da17c40bd899f248225a20bdc0d9037e05ec13287ec82f70a9c0bd90b50d62258c4bd84ed12a505ee1b6836712ed057e0858181188622642a6887c82a30604a46948b073e0544081c1c928c2040a0a8c10b27da310ca4685f1030205440e7835d026e55b40af4151821652342f8948b074a4fb4ab68181188606fc01f81dd195e53dc67989851f820d8c4bc410b988604240858181291a17c40e4410ba91a483c081c0930215031621983b50a46040c06040af8aba15842664021804222548f180af048219cc37f8921211e18dc0d74021815e225433991e30482162c3298020815f478c44a83c503e602bc06280d100460eb41a540c5815e0f140f98d7b112a478c051834b075a125421983b5110a0f0c09d881f07fe07ac62580b101fe10fc1e040af815e02ee21f80ff114a312c1d0818b03220ebc41c8936815f22548f183c503e6034433986ff015e02c405d80c5189617242b9817b196e3ed416b821e815f19cc1e28c4b06420f4409480af0016054446440af882e02bc08a8063004907ce0f980c901fe10fc62583c1822a023c1d741f398aa14cc06487b52ad203fc0f943ad8ce635ec1e983c1043e18d416b83ac87a70ef46bd82bb07620e4c16b83db0c6a0daca0c43c5819a1d621e0c565077a1bcc48183c1104204dc3cd884310da154c1ba88f8878315941de86f31206208409d879b108614a21d6cd4308f10eae16a86b121190e6e807843d202d0e5e29a853c86873d0c1a18e40869b317406d4343834a3c1218ecf41034a3c0a18ccf45034a3c1a18ac3151f12173c7bf43158ba617447e9414b9c3e388c22a8e24822f4bfc1e880c903e2052c2f981168623427485584871d890bfe27a958a85db11cc0b28abc822f0bb408b42f390ae1312176c3d1087e31540f885e700ce4bba175cf011c7a069479f42e182fa2f7a168c6d101ce452a0e6c37703990abe29b932c855b008c67942858a6e4c6a13cccaf277d02be13c80bb015e11fc15642738a2207d652a817d14dd060e1dd8da282fb060c0be8be7030615d42af83bb27be205440f915f07fe))))) (q (q (q (ReplayFast.packedGroup 6 0xd2c0ea845d078a4ed45d343c580c22ed21b1cff3082639220c6c363030a06342c883bb9fae3fcc1f78fe486c706142b3818d0b2207341a584f709f20dd41ab83631e963f140d48e4886c7097c174cfd72012103c7f9418d839a0754174818d03b23f9c7e5841307de38f47ed93f904ca1fec1ba80ef072a097c90042e9830a07340ea85330a6a141c36182e922ae508c2cb8567069607641b1868f077604dc1758113003e56c21ddc9031fce3f2c24295b086c7295c53583bd0fb10ba68ab94230b2e46d434681d885bf117426e8a50842f415c83884131cb107360c28511030e14d4299850706ee073c0e681d9887e3fd20e6c37704be30dc13295c5042d0616018818505be061c907837705d214dc22181d9196203d43008149004a07342d984f7072a4e0a0ecc18508860b7c90781d5095a15b431f88c6830b0b7c0c3920f03b2075429985350a1a1b2c364856d0a5e061216fc2df22ae1bf216fc37505bd0cbe1b1832f1f9a0fbc7ee432f881e0fec7e342df923a0a220ecc3750df224740ec8289840a52fa0ecc6f9123a483c0798097014627240c141d586ea15a48ab808d040a147c1974183878a0432057d1570192365469380af077a48dc37986ab0c620b7c37e84fa824b00c41ed859f05ee0e341dd8183153e228408681250f2a36243a180548307060c0d7412583aa52a42b283250e82458c77287e722de1bcc1448e170f12049434d81d90f3e1ef42fd830520a9060e0c183dbaad200c20c1c38d0b3e060c01880a30aca03c468a81188307060c1c643c58b16194c120908e876b1de40648cb286db32ec3d6410b821616f40ac86bb1e110d9e35d810b02b23cba1b1cfd91f920fc47f440d7803a003c06b42a980da0eb2110c567023a047c034863f0af211dc0ef953084031a141b140f1925602f60788411040227141a591e313ba02f44fc83b5139e0b4c1ed80cb018e23c44dd89ef0aca0d9c1b640f18402271408d811f01e208842088201138a02f44fc836713de023c3ef422184022714208822113ce0aa44dd856523c627741da89cf017a27e416983db06db35745054221840227148f189dd017a27e41da89cf05a60f6c1b68220876b08044e283c5069508062088201090e273a110cd1f1415080605e89f907ba088450a8201141508864958a0b017a27e41ee822113ba0b4c6aa4221882208841a54295869657ac20840bd817a277449584110af20ed44dd834b115e1bdc2b28295142909d613a82d5183d0a561a584110ace282c35791ed0162033414a40bd869611dc20885790ace24aca168757017a128c28d4295852a273a243c34b0b5224aa1dfc283077e2b6a23fce5907ee415a239c395258d11be342802e88bb29440308a4e88b733341ca91e888b31aec16142f180023eec36e8ff4802b00544d6420384060bc222bce7307de39fa22ad0e321fe0fdc74544539fd201747e444519cfa0fbc744444f8da646f2164c26f040701cc09d417782ee0b241018c24868f0d641a343d18d8a2e8a122c24500f90d1e0398356848b1c1c38d416da2d20912024c703203d00361e8822b001a01241a3413d827a05b2226d2f5250905b60b693de889712fc08780552a521042224c5110045111e06c84b4886310c47fa443f9f96103c7f344319fb60fc47e544299056484a213cd8d242510862bc84b085c70d24171407d888e01f220fc4470c21107622384c6882f111c2144415888e109a040c4470101017622c805c8827115c02e440f88aa017203bc07700b9102e228805c87f7113c02e43f7889a01721f8c44b00b90fbe224805c87bf116c02e43d78c1e017213cc51104f10f4e3468ed6829f11549a1408d83fe053a017c02f0b850126046804880470fcc011433f8d120cfa006c017001900263098008865315a4943803f10210b961e982e51daa0ca477642e586560b921e9ced11dd10f0e14785cd056e0b743b8876f096e45a42ce43c184ee0f341f383b2876b0d2c7a980cb12550ebe09d84ad0d290eb62fe83a7856a11120d9c37103650cde1b889908633023c043802485170c64721407f85160cdc03f4347868e14221d2c6850cfe43021c4c1c706961fe420e4373847609c2128c25108de01721afc2b52b150d0625e805c82fb08dc0be8bea85c30b845d943378d0e36ca159c4891c010a9e00f8bdd054e3eb47f5868720010a9e18d82a6852f3eb414b8fae85270acc33a82931f590cd615a851a86371a043418fa6854f3f347d58fe90d0a12145ee428b9f561d2c7f44199a642290c3104085810a1eaa0a5c05d0296410468c400b8016003c464819884a70f7439e42358d5e08d211fc531135908862bc8334835b147c35d81590b7a042c797419d86223b042428ec2827711ac229805c80c3107c02ec05d00c22e9203fcfa70cf63eba030c07f13fa018452d813b184e2f1209dc13b00c2177c52d413b8e92208403f806113f6296a03fc07f1a5a01fc35d8337202d01fe03f86f7051501fe03f86f902760d7c2bb8511285a2f0a03fc06114b652a403f813b06be14445e586351206267c09b823e80ff0d2403f413b82762f0c0ce959f1601067603094a914b504ee1458567277e04ea030c19d0ad60a9c3bc828b04420184153828b033a0194932851b0aee0f941e787d727ae15ac0ed8477030235dc98f8253182a0dccac44061854e) (ReplayFast.packedGroup 6 0x4192179c1a51ee1006600c80030baa186c7f5863513610ade30e800304ce084a09cce5707ee418a00cc0190c360bcc1bf85d50272000c38182b685e704e430e8267000617542eb80190b7a41e489182310cf248f48934019800604e430e82670baa006431a82168033000c09c861d04ce175400c811d095a0b1e7f68679052d00661338019042d0ade31a9124842f43e41fb8e84842738ec1fb8fd883e714fc820418b8d6218620c2c383004504e630d861d00c22f9a01ac32104610066676806504ce449409c910e800717542eb861b0c3a168c0328019021a03945ee89b10006121420983ef19da3f7c01a82671d223a8409cc591023a14fc1d64035821a26c424283ef1fbe018409c809704be03c401a90c3226e0da4409835906ae2e6209ccced082601947488ea11aea1644186811c806b021c7fb80351f7d00ce04b816280071874019800304ce058a001c61d0066000c12f81628007006430d80e517ba17642ea80330006175400f40039f9e3e444d8826902263e8c7e38f7f1db617dc15b813900061942019c0190c3618744d8810d00ca17642ea85d7030a023c043826704be0bec7e993171f96204c27b8033213a411c852902d20423d842c8828f00b612943af909e830b006430d861d136204342eb818501e2047407a87f70a22062c87641858c3600644d8811d0c3a186c00c81f3030a006430d89b1023e204c30d8019021a18743fb89b101f6019410982b50b223f5a109c2fb0086036a0f9c9b1021a01945ff8e75023a1fdc73585910569062e086851107a20c820b1ce3708163f1a0a1c4131c81039630d80190772043200cc61d0bb217542eb843700321274aee80e50162050c1c68cb70c6e1a141db86af2102417c28f8413012e39820a1c5d503120062055c6850cee0e8200cc61d0682025400c84370c3a0d042ec85d50156050c58581630696025c08e820d095a1fdc2888311042e19fc74f416386821834400816305b20dc482d904b0826099c72e416396ba14fc1f58a4f02c6335c13a4163949e2cd465d92f0828702ac30e83410bb217542eb82831f0e402c47b8fce8157006421b861d068217642ea85d70c6e1a147bd8b0b11d6502445280ab149e050c1a594d7276a21ec7d14143a812293c04b9591042e2d745d385110286203c5d440ab82c60d2ca0480aa82c7502404b95910892085a055c37103f20bcc6aa8a5c803310dc30e834100ca17642ea85d70c362254055809503e60064342867702c61abc84b90811ae2417c848859107de129483640198aee33b40c5856902aa228c1a5801904ce047415a820c8033322c00c8b728317084c64582c7012e14440c542c7869605642118f3311523482109c26706fe0de41c2811f023a05641a580a506864a2c06f41f3886e18741a085d90baa186c2d285a311d60984a04915923ca19c40ac834b052e108c342867f1e6102ae21b88950c3a0d042ec85d50c3602ac10983b108ba0f3c46d83b5069614740f9819b0b163dd2109c0ab086e18741a085d50bae186c2d285a30b4e1b3416384df0426403410a86370d0a49741e9909522b209840db421394c6236c109445d8692025c042858b20820832055c4370baa186c30e85a30b4e1b3405582c7a796025c1c28d75023a01cc1d582c707a502ae1a0834b0002084ca6b80aa886f18741a089a500620ee62ea818887570834342867720ba104c72f43a1a0ba0fbc835420d841a0fbc2058e6e841b434c2098e7a83df10dc2fb8e4f07ee40d2097c569041a07bc22e867318aa194c1dc83a10d762d3c58c8b7d025e0eaa1d0d45128920e841f54487810651ac255813a877351442b4932b256604040e08eeb0a3507be065811f03de1de424b8d8708ba19cc2b48c55284607041dc420d841a11760f78beb27de2ee2229c4ad027510fe04d94ce87732bcc5b089f5100217741eb43a18e56146a0f7c56918aa2c641dc8acd23c624945a782d317c215740f78d5d07422df21dcc3b9023a10fc5be808707d510fe1dc843f0f0e2f5c1ee856918aa2c6471386090f2910feab580bc877310fc5be8d67087e2df4071856918aa2c641dc87930f2a457c8b18d0f0a42466a21fc0fb07d5065e0cb843f1c6e103c71f443f87be10fa228c3f7082643ea21fcfcd0826114a1f5c569100d0f46a228383285e05221e2c3c507de102c73a43c59d02104c86c4231846243f474483f721c10e56288848c86c739247eb83f71fc90cde74890e907ee4412188c41321d10bae03680f5094e0524012814709210ace2e685d321b900ee7c1936b007639a2118c23121aa102c7384231882611420eac3211e11067e46c819d87a22faa095c31105660672082c105146a18e409540b3816604bc57b419788a638ea0c6d10f21f23e5c7b741859f96104c7f340e1830a07340c680e10b22055c1dd80ef86ea13dc27c80672552027c9c18041072a03ba0abc3631fad0386a4a8185039a06341e283f303b2038412f81570b2e1a34a11415786ea46d495595db07d608c416540e18a6a06140c683c507e6165c0ea8567039a0d2c0ec843f292a14cc07082eb0a0e055c36186fb0d1e007c0fc83bd066e065a070c185031a0f141f981d50ace07340ec83750b2e0d2c0cf815701c2011ca11868f10ea007c155895a878b06141e2845d0b223f2a22ecfd7078b455c0c28567039a)) (q (ReplayFast.packedGroup 6 0x304018852f011a06b40ac8c8d0e6a03d4044408d8062196404640c191b6015a057c0af22ae015e02b80d0815f0d2405788db021502be1a48057040a126437e80570866535c1c683d500620324358867318aa07c406086bb0aa204dc2708ecd225a053c0c54057806202bc051812500ae02bc1f9803101721bf40d7809503f618ec079837d218a16f4a6e954d2195049602b80af07e600c42c480b880af02bc1f98021000a02e437e81af00aa0b4c02b838d29e2049408c4057806207fc02b40af87e602ba0b2c3af023905760f1916e815f02e4208816500aa008408783bd006202bc22584bf22be36143c982e71b12049426c81ae815f05a41de815d015e20843cd820507f102be18480b9006204944b280af01cd05a605c816500aa1c5c086416582ba00c40808743112604340d7951d0aba079a05cc0b901a103961208fb48173039427e80b9006202f40c383650062079c42b89650719039e0d783910129039605c834b01ca0bb404a83a1035d039605c834b004202542b0810f017203441de8205030e0fe43ca879722c61cec37992370c621aac27e85bd02ca45f468040b98062028c37e80e50172043407386530b16034484782d9035d039e0188097021a028c297865901ce0d742c2920f0c7e2fbc1208d8b20fa398c205906e81cf00c405180e7180a0902073d0510706015a05cc0e50afa1bf401880a30172039c0688095035e0e44410879b09fa0aec02a40e7806219ac1c79446817300c404b8021043a259429780b9241e0e0c31f88c701ea198401293e52a9d039637e80310346039c36880e50ce644bc04b8ea302d2145c89f4169883a4e3404040e581ce00c437e86d101460394329858b2019039608680e70da2426489781690d0e03948a3418780420daa0b4c0e70da24264086867f0d0a0b448e0900c80430f6c010415d8b3e0f6c2c3404784d209bc023946a8127159c23b85790a5e1afc251863e80b305740b481930126061c04e805883270dec37d41698df20576049851302d2024c01885130b2d040e1a089b081270234288809328ce499432e86530326484c0e686bb2482141489b4093811a0e54049851106fa49440458193020608a42cb921303ca07340f5815d003a51d408891b524820f4c80241eb811a07ac2888fca83cb023428881e5242507ae207860d011a0df4288921324da07960e686ba832702342888169830e27c2084c87502d1038614881931615023604680d3812e00c2046c08d06f612340c393a1053a1aec2de82db09ee08c2046c03101460df424686fd00ca061c018808d021203849c183a3023a0ad41b1408d8212123427986fd00ca03840468cfd024a034c18b414d86fa000c0a641e3a36607920a6c17f029a18820bfc003237902d61a5817f03c602d44c789a906d216ac11e8982816b26c44d28885103e0ffc1e4856312c202d40bf81ea83c7078c4d280310dee0a1c1c083e90dae35844b086bd248220ea1c0c28706960f244a7898f136626a2143c03125220e0437b85970a2226b44c78983050e26a21dcc6bd1e550ec61f08d0c875b0594ab143a1872213f4410879b247603421b5c59b0b3e12821b3c1e700c20252192c813240a0b6a188d2d909350b9e078836b0231022604482e6861b145407841d78b7a14641b340c589ba135c09b852d0b6207c205cc38d0172075c06240b98b0a10cc05c857f20350bce2098e3c85cf18fc08f42b780064c82121c5050ca6403211ec3cb06fe456411595c5087a4f82106c9a9134a156c01893ef13624f5c09b85690d5e18d4376881b0f92136c26e89ad0d7e018203bc20d00ed085e39887550971084e08984ad093a1a4415341ef805a01f200cc01903de442c1f7911883df103c1f890f8803343c486983fb21b9000e00c80031fe500662ea80031fd6186c00c86fa82d3007c58540198032175430d86f903120f340b4418d8cf2017a00cc5d50c361be40c480190bb21bec9f081688273084c7e44079861a3a1a02fc13920a900ee1fb910880331874001826704ba0c442ec8f83003200ec2ea807718e21d4c8b49221056e39a481a90cf00a24ab419281ef09c61b4c36284548033085c02f85d900063e0c13385d71026006473490e11e3a32047b34019842e10b402f85d900063e0c2ea85d70c3a168c11e80192246063401b8f288033000c12e8217102608f4160805f0bb2099c01d8f830622175c30e85c118e20a3c3ad87230f4e01e40d180190856146c27b824309aa0bca121cf111dea090c79642c180a2013c7aa423d842e017c2ec800304ce3e0c18885d50bae3a147448e23051e0c0426a801910f5085e2ec800304ce00ec7c1831104ba175430e85a71d06085c81d910f18e21d4c8b488c5222212b4777823d05ce0c942fa91af2229085e86d8e8307ee43da02fc1c305820e842ec80031f060c44133803b0c3a175403b8c710ea648841a5805f0a3501de10b90dc80bf138c12e82670006187403b8e771c9e017c0f7407789c61874001826704ba01dc0f78fd8874317540e1861d0312147a186c45121bd0b06001861d061a1754181861d00ca0b040018cde861b070c28f85911fe50b060e1800304ce0c4412e85d50c361874154830d05820b3408e8feb074226c433c90de8743099c08e801912d50c460018fa6861b129428d403789aa069401b42fb88fe) (q (ReplayFast.packedGroup 6 0xa6e39b827a850f0cbc277828707da07a2144ce2d1c52103c7174287a62211041304281a0c60fc482a406b80d6305c024832e84ff453c3b0813a80d7305c035865284c301b41d3406b8df6012413d815d020618c40328b6900d609840c1801b04fe0a0408e84b5061605541ac871f069608f40ac828705123c0c2078f230db23c82144c17b0682108a143c15900fe0a0e190817b1e550a0607d83a680d72da41e6804904f6040c31880650cba006c141806b00e61114136826f002e0a6c20085b680d718c400d82b5094a0a04931806b1ae50a0e01883cd04f6040c033830b02aa4b24188843d047a49041dc427b84f60762075c0eb07250a0632692d30c5109ee347872884f31a3c8de421d87ee3a4a0aac153013a07640a9810f02d2025c0fe818b045a027410e803102aa0994346844701c108760a98fe681c30aac07040c5818a3e8c2428fac82130aac08440af88d202ba0e5c1cb0092151468e41cb82d201240bf8822837f0f6441f41b5949e240c1b685e88317054c087818b01da06d41428278836b072c0a98251037e06d410e92dd02a61fb20e5c18b01da054c087827b050a072c0a9827b05024b7417841cb84f60a040a981cb031603b408782850506119c21842858d1e305c04e804885071404161428182a6027413381d884f7054c087818b01da094413cc68f0baa305c8fc8620825f3f2c7ed83ef1fcd0016097800484ef0fac0024275861a0012139c4290009035e06b8004849b11340024249884e0012121c42100090886110800484830b140024239865200120c4c189000908b699a800484534984002415582aa001210fd243000906060c0800481330264002421d84f2001210bc8f500090816451800484030abc00241ff872e00120fec285000907eea11800483ef09cc00241f1909a00120f5c8310009079e3a8800483cb50b400241e38d7e00120ebc6a300090736af58004839322bc00241af9b2200120d6d3d70009064ea24800483174efc0024187a52200120c1d409000905e6943800482eb40bc002416fa3ee00120b4c577000905762c7800482a71444002412b8a1e0012092c5790009046628a8004822f15ec00241158dee0012087c597000904362ca80048217164c00241038b220012079c569000903b62b3800481d7025c0e440e78492080456e911e81cb3eb418d8faa81c7172c30b40d3a4ca0012068d4c10f4207ba062cf7b1f4e3e8c71988d31f1d02f606480670179024e002847701260312064c00523ee02f408980c8800f001403285790ace0404003840881934c2463140c5a3b20012060c461017b00142b391ed0226469202ec0bd00ba3a2c2078e9a80bb0174209911c817b43d473983df21c502ee24e82a68173127400f842281473c5c095842281430dfc37d4095847e090a040c0a10a9d0166909800480af4a140024055a89e0012025d451000900c608189a4800b001402b810d0df2012a002c031000a097404a4031800a097414480050bfe015c0518049048e00c2024c0030c4100c60518031009231441c6837b07ca10149d0805700b2001412c80d3049a01547bd8eeb120207dc05883250b7a1aec82f80b9209a398410b906c80ab01541a48057021a0b54260848f05c6206c3e48833076d012602b810d00920d241204049800a015c381825901a6068c0248e63005a020438e91d723f6418402b85d3082a0afc2408283030502e61c685c702b9028e06093cb0171023631986370449001600280310136025c133800300ae18842fc86f90146023402a80e3081a0812051c0570df2103405c408d800a015c018800304ce026c310817f02dd00861f2915b0539001630680570062028c05e800500aa02341e78263076a015c01887790b160dfc1bc810d004203142a885250ac247341fa84bb08f2150c05883c707c602ea062c37f06ba015c01887790b1616f405f408d800a028c05e808d06920dfc085408d871a01540468057021a00c495c8274811b0dfc1c28352800b02f402b810d0dfa039405180bd06ba023431880c5071a03440108005181d03162ea82630189023637e8031282a032402b810d201e3ed416b808c8193015c0868281092902f60518031017a098c06488eb287103260d780bd00ae043431b80c1201d02f62ea8057017a2964327862b28ca032205ec057017a05d405c40bd84ee1d7401840a3806202f41348083012a028c07382a3054208b408a80b901d60bbc76340e780ae4faca56862b01931dfc05c40a3812a02f415e80570dfe00c4064805501c6028c10240e3a192414415c90328193025402b810d048241d2062c057006221ac13d88508183015c37c40bd80ae02543818057021a3ed480786851fe502be71e8fdb07ee3f2a04ac0572665023602b821e81130c8c136405780ae02e401884fd01120e343bc81fd011a205440d881d22be1cec3e487bb012a02bc208409580621de404a8561079e0d240a981af03ce0d9c31d86af018902be010810f00620ec4071811d00ea0eb2046c0950ac200c48e180e7022e0462044c08d01621f9c3a488210111023601881e7276a51c405e4089a7ba079a02bc05722ae015c01881b900aa02bc060838d023202240108583035e0be404a4089818202240eb805707ca00c4057837b010a55ac07a80ed001e05e455d81dd13e208e421f85168113) (ReplayFast.packedGroup 6 0x10547d1408d805e023408e811f02320364078812b00860ac402880b303523e9c7d080e504ba0312059c11902560ac435d8f5c809f05742548080805f023408e811f01b201540958119005e010c15880510d0a1a0c7c180e1009e014c7b6845f1ed1014608c81590196060c095800503da03c402a827d0d7602cc0b881d701fa06743688f78805f046406c80f100aa014407d812b023203c405d86bb050600bc79040bb800a06b40c18d8704fa02ca028c051170205ec09f81831b0e5732028c11d0d0a1a0c05d8f83058e3fa4070825d095a01440298f92811b047408f811901b20154095808d01de0c843428f83058e038425680531fb103ee08e86851f060b1c07084ad00a63c92077c0d900aa3dec0778b8106023bea077c02d023a0a5c2568fa500a601f438e91d723f6109478a820b1e2502360ac80430562056c09681db01e6060c06587a3064203bc7bd802d011a1d6c391807d009e014c7ac8ca9095503be34286831f060bf4070804f05823d8c12e8f6c81c300b4638875503dd032677f80bb83563ee202ac1190192056407980570192015404d80bb0df5015608c81590136047c021811d00aa56340ae8673023205640798ced095a1a3425480811822370c701939f105d032613a809b023e032407780e10a5503be070809b0256046405d8895035a04741a181af044202940cd8c9d01bd038604d80d984120472064c09b02560464236841b068502ee35d811901e204ac44a900b06420b3c05d82190686100c0b8819a8177047408f8ced02060574021815924d600147f58167197a3d6c040867f09523dda05ccfcf0172050c74240b99f9e104c7f540a980ce0322051c4550143115c209840b21ad01de140907280770764097803b009717f4024403f890a0f0a01dc1d9021e1a3c01d8fe705e63f2a01dc1fd021e1a34114822d00ce17f4132948700960364070403585f600d403583370cf200ea01ec5f9009100ee883821d21d500d6877803b1d2d004e242840f210d000e00980350006066201ac013023a057425a811b015200f4035803501be00fc04b834a807f12cc08e806702ba12d408d80a9007a00940d1803f00ee08bc28d84f913be16e203bc15d11d6052c8b284f90336197437d403f834600fc47586fb22b2056201fc1a30456056201ac06b0526004c259811d00ce057425a811b015200f4012835904ee092c35d8b81038204a4336834b0a360c842dc85e1049e095c1ab8ba310a60d8417290a1206242bc64290ba802700fc1978013049601242ff80f5020200d401f80ff00d601dc08280a10162044c06f814101de01145ee826906ba0dfc0598c971195028608f801f04ca2f7443a80ab1dba2b5203bc01302fe092c07a8035007e02841a5806b00ee4034089826504ce0ff418f80b901461b6c79940a1812e01ac08f813b028203bc1fe824b2396037a01fc01301ea03ec0ae810300ca129c01f84ab03be05cc0e98025013e054c039872d085d027e1a6834a807f004c01a80f5020601ac0328549055200fc007824b01be084c08f403f820601942a480fb06bd004e07d815d0206019400985450a9204b417f84ae802700d407a815d020601ac032809f007e05cc08981c1002612ac0bc80ba813f03d407d811f0e0a010c01280df03be051c255851b027605fc193403581ea03ec081806b00ca00440508025013e054409a812d095604ec024814103160524abf803483170574096813b02f305fc90d4141875601e403b83ab031904d603580fb02a2028404f80f5004a00440ae810300ca05040a58335095e04ec2a2931d026a08ac131839f23560e220a5c5eb0a35050603581510022068c0a981c70296050447591e50df50506131811f053e0a640c1810300d60194149813b17ba01cc2558133076610040fa82e1028201840bc8fc907be38da0bcce6d21e640e427f905882a3044c155826501750286007873e813f03ec00880f5020601ac0328013004a04c4255809f027601dc05080ef0756017c33c80788143028476440efa37200d204fc11305560994197406b80d61a3c197827b013e4b84347809f04f6062c0dd81bd0591027e13d806b0d1e027c1a580ef065e062c0e281c102a201cc185826b12de08ac11a810682a3176c35086bb0e1a142a077c06b013e0d2c077818b0d1e04ec03994a50da208fc02e410782a23f4a077c09f069601ac0c5868f01de01cc042844512de025c08f82a304d903be04f834b00d61a3c04b813a813f027c035811504f6040c347829b065e18c400d806509ee13d4238847d08860ad42208c4b023604740588075063203bc0c184070cda277c355813727e2041c0bc8cb70ac21bb440d87c906e20b7a0bccfb91f7a103c7db4107996e06d450e83bd06e2094a077c11d023600f405886310a16037c31e80ef16160efc0bc8cf302a2041a0bcc1f902f2227c5b641799c4e1e548b18d7e81df03bc11a81519fde103c8024107974e2d7409f84e081df158424987bb103a041c379409f834601ac345868f022a09ec0ae81030542146c032863100360a1c19781a30886065c96492d9013e01040bc80ef08b651f4166850b1a9e096c18f815081df03bc41682a681df110c0d192d9259213c419d825b01de4c7411c81b302a10a9e4a0896712da0f7444f42a180ca09ec081806b0d1e18c400d832f056a)))) (q (q (ReplayFast.packedGroup 6 0x73c069803500c634c400e4035812a003401e803480e30034234817e808f026403888fd0da207440e7834f2b3e455c0234071813a043c04c800d070a073c06980710ca64becacf801c80e302741c281cf00e20744094810f012a029414e915700420f3442c8259003d029604c81a123c6007204ec5fd001a012201ac0351361026604c800d013a054c0e5409d813a054c8fc409982aa054c1284095813200ea00ec119013200741d4811707d2079420283cd00c7045404a401d80c604648c3801d03a204a40d0807102e9018e08c806300e202948c381a102521632052c09902320ea49cb845880c70464233401d8336026408c806318de0074088846302e9028e267851a8117146c01d40798a3613e409d40599c7e016408a816480b3022c0ac81db01e6047c08e8705024a016403c84a70275022e08f808504e209b41c38345063902163d4802d04a101e613a807902b20c7203cc0f3018633a4040831c801b003430f8119013a094201cd01b1351007e155801e801b003401d401f85222582006c03902a6003400a811900aa065c82087f7003e073415b80a0803f065c0928c93134a007c0358689040212d202ac055027100be017832e80d30c2c98b957f2b2500e601c800d023201a41ac832f02a61b449d28359023205740e281bb056e05dc04580ac80d304640a9800d038a06ec0348001065e097c1ab823e80d326b41858347262e55fc08380ab000100e60e2811902a600e41ac830b262e20f201cc1190775003604b811f001a031c08c80ed023a01940a980690fee0494333847705d6077c2a78131038e00e41c1835080d30464006813b005f073415b81e6801b047408c815300d207cc05482310bae30dc35b80850202028c2da86990d7604640a981f3005e047408f80a50026064c1b1800d07a6195406f80790172009c02286250bda3e0c10882b30b4231c2054c0a90232054c03481f3005e047c0098363022a1a3c15680b90306030ca358f83051e06da054c153023201a40f9836303261aac08c8069023a047c052868f2396564406f40a188ee049439681e6800b00144d64073840202ea030c3cd0136099413393e100d6103202fc125095d00be017805e80ab058c1f7805480671a440014023893a0422009c11902a6008c0f980130065008e04b802280bb02a498480610165008e011811902a60b22011c153023207140de811f023a02c402e8385017a01cc0a68377004501ce05e8385023201740e2811f016204740a983830142008e09d8073095a02240928003003201dc01140a1817a0e1408c805d038a054c0f9844f0092028460b801902f902f608c81c500ba054c03481f30026058a055c6af0d8a2e6a034c11d02760594256806180d61a4202ec385038a047c02e818907061ea202ec1c5023e03340e18d8701da04740de811900ca054c0c4863100360174030813b031e0982030c1f3029a113c0c28237014101760c4811902a600e40f9868903cd00e60e2811902a604ec039826c8047054c01182e103ee2e0448f8bb6802704641f7803902a6004c04b80548027103c0f98073010a062498484450d220a4c2d785a317ba03a4009848500c241145a4914080730464207841300ca054c318801b0156120407680bd023e047401c81f300e601b498484450956396c728863f1d32178c30382b9026219fc02e8289060a0ccc02d816d0f7900e605e811f0156120408c841307de068c06282310196388401c85fb09aa1e943998069037a38ac091814505ee0c043d48e4a80d3388408e811f0902068c0e38e6500d2049c090863e8197046405e80c5046202ac20983ef0386399409d85d5039a09e436d80a0818b02f409d80ab023e03343b681cc817b02ac08c8153017902ee089821e81674c5c984869481570464035840f0826054c04b8e9d03e60f1203bc0f3021901562098e38805f00bc1f784131ca900be729840b20a5006600c802f0526013e229811c805f00b400c8673007a01242fe8140803319cc016802f009e0064133817f009242ac80694910831006667680190526019c98480552249013e0178ced005a013c00c829300ce4c24073805582060194252404f805e19cc016826702fe00f4024900d0bfa5244027906907de416a027c67f074a1b6c8a4402f805a1aec0178293009e1a143408d6b20b2039c6b483ef02060144833404f805a1aec0178065009e1a0c7f4405180ce1294984404f852601dc6b180672612039c08184a4805f19cc133817f007a012410a85fd015600bc33c90490db641e2017d0ad0db6449a016c09b023a047c06c805502560464016802f02b2010c15881db01e6013c1908050809f02cc342867717f6398c0278e5e8167395c60386791d1a013c743402f80aa036401680b3005e38ea059c11901e204ac05d817b1c3900be3428e32805b046406c80f100aa00b407b808d005e02cc131946b0192060c34280c481670464095802d01ee0234017811d01b203c402a80b3027604640788055095a0a4c062c17b0d760a0c190846f1e4102ce08e80bb08d612b4149408d823a05640ad812d296a03cc0c18486805f00b408c80d901e201540958efb03563e8413180e5017605ea016c11901b203c402a812b005e3dec046802d017605ec77d402d8b9a00b408e8297095a3e94029807d0e3a475c8fd82250c72) (ReplayFast.packedGroup 6 0x19cc00c80210696000c18a828b0bca107c32d87f08037077c20386470c82038a008c0030136013a000c001000604ac21c81f104e609240ff81fd015e4d841218101012206549524001803200841a58125000200c403b811d023e03d4008801b0716037c00580348037000c0928021006201dc08f811d01ea006c08080570a7606bc100810f00320d2c3958015003a05640168035054a029c026819a803b32d411583750c0a478402f401b800609b4022801b0109004601080010062043c001845f0022007c009ce491f6a3f5c237900e80031bec00c8021002a00040cd80130cba194a009c003002a0064000819b22ae00ac010802d00260de40c840018006026c01580210006006408e80270002194c00e801f00fe117c075823d02b1000608f80b10032008401991570da200bc00040338042000c00c8159005a03aa017c331069632dc31a95ae804f00ac01386bb22ae067a015c02100061cac09280f30306081440386530059009e00c819f22ae056401781d48043000c092872b01da00840f28241039247b431f8027023a0404015845f08760c0c053803306b600ec09881330d9a1bec01e826d04de02242008306807b4784adc837906a900ee001802b087603b409281e506061cac01091ed0c7e00cc1ad8027023a117c08081c903020e7404186fb02e221fa019c6e909a20602015c12500060794013811d02021cac07691ed0c7e033423b81c900be03b4181846b0d164a7462f86270cda08ea013c0c10005008e018800308be0eba00dcd3f01bd0056001809b08d900460088e3b0027026c00140119fb201d4008813b04ba098c7ca85f700a6000c9b582448023006407880111e7a01d408e811f0e0a0322008c011002606a47dc40118022009c9b5802b00ea006477f830f011900460088013803203c2008cfe700ea047c0d28fd91dfe02c4001812b00a601f438e91fb23ae00640218011005a05640ad86310f5200140908cdd1f923e0c27384e50ba6034410884170ab61c2423a878c80230bdc189830f1f06089c2e985d121c10026a6e86908007006401d801b002200c4043810300ca004c18c81df014601440c0800903e601740014009802200c403280130632077c00c803b01460604035834b020600fc2a7847b00360cd408d805106b2023c27c803301be000c348825f04ca099c0b588eb04aa2354030802300120004416801516522cb45ec8a368047006401d8033002200c403280130632077c051818100d6021c00d84f9011e040c19a811b01be0144001869104ca052c0ac82f704ce097c339882d1f7e3e840118f7c80670044018806500260c640ef80190076028c0c0806b020600fc2a7847b003601441ac8087100e1aec001866d02d61a42009c0110062019401d8103003600fc0f080f508fa014425a4011803600ec00c801103b603cc03283350239004600d811d00da019401d8019002203b401083348023004400d811d095a00ec009805700d600ca009c0110076006408180790025004600d811d00ca00ec00882a9020600f2008c01b03e6047403680930076047c00c80110716027a01ec01b0076204c00940238b9a0a3c16e8dc10445006e020832f0092006c60b803d0966015413281130045006e020801b065d01061978055008e010402a8265008e1a3c011404780620d8a020c1132ba100fe00c8169011500c60878ff3007e1184039803f08ca402475b8fd700623ed201fc01307760064970401382ae004c14a803f02ae3d2c08783bb05d2019c13392c91f8a069c786403f82ae3d2c1dd803f095a044c02086730d2a099412f8fb520263e7c75b8f8d00b60a343af404180820eea01fc157077600fc020c04b05d100fe174824d0ce6099412f86891fae3fcc7cf900f1dc63ed401f8f8c806b01bc7a540318d0e053a017c17b01e100860ef807b0c7e033a00fc12504fd007619f8452803700f40f340198032005e08c800d0026005a00cc00d000e07ea00ac32d06563cda009c007001a1bec04b81cd001a043c08c80311fe5001e1c2840d003200540ae8013000e046404c800d002e06ecaa2801b061611dc0b786030f89006e00a8119005e006604c8013135a00541c28119001a00c400b81bb00d2120c0bf832e802f0154025819680270e1400a8119000e0264006840d012e080c1e980a10005001e00a8007035a070c64c4007802e005408c8065000e004c1f38099001a469c0c486310036060417a83c101ae2b0200bc37b002e0054a53945f048e06ec4f9401787ce005408c800d009200f42ff919f28bd001e0098015023203e400b80068027005408c8099001a007400981b90436515403586bb0da200640ce83212255007604c801d086a07a200ec00d002a046401886530a0a3faa00ac099003a025c00a800d003e008414e83cd12c226c406989a50ca603742828ead20fe0b544974021803e003400e8097136202641c2840d0da208fc06989a52106008489d8c1d0c6a4032010c67d0cf244cc142900c803f00741c2809725f602642068047003e034c01a401f87ce00741c2840507320b2c23992fb0132025c00a800d004203540ee91c101a6130c020801e808f007404b838525f6026420680d3048e00d63688062803f037400f401d84a200340238071003a0dec01085ff08d2012200ec04700e202640878385012a)) (q (ReplayFast.packedGroup 4 0x260008015131e00340f58009000203c44cc894f06e20f74009400980020034a4a89ad01e2002410b81b1130500260928001001a03c40f5899906e20fb42778161001100560928001002a04540c3810d09160034079837f02b2057a00ac001135206fc0054013800200e2008c3790cba194c861400f800207a2005c00113310026000893d0002081c4d44005816a24f2001c00112da0b5c4c94001800a00040018031021e3fcc08e83af0026008c34485988007001400181030012026c12840098006187c00040058002000c30f812502160054000800303c60064010834b0e560014007809100160ce408f804f0022002402280430d22134c06d850b0a9e33a418a801e802b049400180f508fa366408e40058006001404d801180060474253846a800b000c395802503be0004092810b03c60084008805f0d22118421d811f0036037c4038005003a17042d281250216000c02f8461023e021400086910042142c004843b288e043408a801906961cac00a80b706e601648fa835d068a007c0408cf719e62fdc167401f800219cc00c80210696000c14585e5083e1fd43e0841d1f063f2477f8e3b1fde00dc79e401d824a042c001805f08c2047c04280010d22008421d801b0a1600240ef801906960cf4119854f0102188c09880590002) (q (ReplayFast.packedGroup 3 0x18d44d486af000e0d2c4c186bb06de218c008898e800700044cc80090002002c4d289b1001e0d2c00a8001001226c416c896100160fcc4d286fb0c6a004c00186af0019004e0008013131d000e0048001001626c40148002802b2334703401380120004005800f069626c44d288b51c0d003e004801707e607ea005c00b07e6049400480ed0df60432005c00100162664007824122ae00044d4800701e2260c1b78014801f00044d6800701e226a4009893d035a1d1c09b820f12c1002e0058001000e03c44c78369001e09044d48015801200044d883d70d5e157447f80bf127a18dc3a3896080270f2409e400d8736) (ReplayFast.packedGroup 0 0x8003000e002c004820d22ae0012004c0010012000c00589a51362)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33963 : (runProg 6 (evenMask 217) (s33963,get4 s33963 0) p33963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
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
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h63 h64 h80 h84 h88 h98 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s33963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R (R Z7474 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z5023,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1639,(R Z5992 u98 98),Z1639,Z1639⟩,⟨(R u113 Z2612 113),Z6654,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4170,(R (R Z7670 u44 44) u88 88),(R (R Z166 u8 8) u20 20)⟩,⟨Z1091,(R Z5215 u106 106),Z1091,Z1091⟩,⟨Z1924,Z6170,Z1924,Z1924⟩,⟨Z2852,(R Z6855 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4620 u63 63) u127 127),(R (R Z7775 u64 64) u104 104),(R u103 Z336 103)⟩,⟨Z1327,(R (R Z5472 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2235,Z6350,Z2235,Z2235⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7195 u16 16) u44 44) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z545,(R Z4834 u8 8),Z545,Z545⟩,⟨Z1451,(R (R Z5649 u63 63) u127 127),Z1451,Z1451⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3570,(R (R Z7402 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R Z7512 u98 98),(R u65 Z31 65)⟩,⟨Z883,Z5067,Z883,Z883⟩,⟨Z1729,Z6034,Z1729,Z1729⟩,⟨(R Z2675 u124 124),Z6755,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z194,(R (R Z4251 u63 63) u127 127),(R Z7694 u98 98),Z194⟩,⟨Z1139,(R Z5251 u106 106),Z1139,Z1139⟩,⟨(R Z1975 u98 98),(R (R Z6236 u16 16) u80 80),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2928 113),(R Z6877 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R Z4736 u8 8),(R Z7808 u104 104),Z406⟩,⟨Z1358,Z5511,Z1358,Z1358⟩,⟨(R u45 Z2297 45),Z6388,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3355,(R Z7254 u98 98),Z3355,Z3355⟩⟩,⟨⟨Z564,(R (R Z4869 u8 8) u106 106),Z564,Z564⟩,⟨(R u93 Z1490 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R Z6546 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4024 u8 8) u106 106),(R Z7616 u44 44),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),(R (R Z5114 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z1808 103),(R Z6074 u44 44),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2764,(R (R Z6788 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z282,Z4386,Z7723,Z282⟩,⟨Z1167,Z5281,Z1167,Z1167⟩,⟨Z2047,Z6280,Z2047,Z2047⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6982 u98 98),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z477,(R Z4770 u8 8),Z7833,Z477⟩,⟨Z1391,Z5554,Z1391,Z1391⟩,⟨(R u109 Z2320 109),(R Z6424 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R (R Z7301 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z606,Z4931,Z606,Z606⟩,⟨(R u29 Z1506 29),Z5757,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,Z6582,Z2522,Z2522⟩,⟨Z3691,(R (R Z7441 u16 16) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u65 Z115 65)⟩,⟨(R u84 Z1029 84),Z5161,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1853,(R Z6122 u88 88),Z1853,Z1853⟩,⟨(R (R Z2812 u39 39) u63 63),(R Z6826 u88 88),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z299,(R Z4525 u106 106),(R (R Z7745 u98 98) u104 104),Z299⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z5436 u106 106),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2162 u44 44),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7080 u16 16) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z512,(R (R (R Z4812 u8 8) u63 63) u127 127),Z512,Z512⟩,⟨Z1416,Z5602,Z1416,Z1416⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6460 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3501,(R Z7343 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4980,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2574 u98 98),(R Z6614 u104 104),(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3758,(R (R Z7457 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),(R Z5038 u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),(R Z6004 u44 44),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),Z6664,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z174,(R (R Z4187 u63 63) u127 127),(R Z7674 u88 88),Z174⟩,⟨Z1105,Z5223,Z1105,Z1105⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨Z2867,(R Z6860 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z343,(R (R (R Z4670 u63 63) u106 106) u127 127),(R (R Z7781 u44 44) u64 64),Z343⟩,⟨Z1341,Z5477,Z1341,Z1341⟩,⟨Z2239,Z6358,Z2239,Z2239⟩,⟨Z3319,(R (R Z7199 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z550,(R Z4840 u8 8),Z550,Z550⟩,⟨(R u29 Z1468 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6516,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3589,(R (R Z7408 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3980 u8 8),(R (R Z7570 u88 88) u104 104),(R u1 Z36 1)⟩,⟨Z908,Z5090,Z908,Z908⟩,⟨Z1736,(R (R Z6044 u16 16) u80 80),Z1736,Z1736⟩,⟨(R u113 Z2713 113),(R Z6769 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4318,(R (R Z7705 u44 44) u104 104),(R u65 Z227 65)⟩,⟨(R Z1143 u88 88),Z5258,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),(R Z6248 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2942,(R (R (R Z6936 u16 16) u80 80) u98 98),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4744 u8 8) u106 106),(R Z7813 u104 104),(R u65 Z434 65)⟩,⟨Z1368,Z5521,Z1368,Z1368⟩,⟨(R u45 Z2303 45),Z6396,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3375,(R Z7267 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z573,(R (R (R (R Z4888 u8 8) u63 63) u106 106) u127 127),Z573,Z573⟩,⟨(R u93 Z1494 93),Z5719,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R Z6556 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3641,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4035 u8 8),(R (R Z7635 u88 88) u104 104),(R Z87 u98 98)⟩,⟨(R u84 Z968 84),(R Z5131 u106 106),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1819,Z6086,Z1819,Z1819⟩,⟨Z2776,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z287,(R (R Z4420 u63 63) u127 127),(R Z7729 u64 64),Z287⟩,⟨(R Z1195 u88 88),(R (R (R Z5297 u63 63) u106 106) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,(R (R Z6296 u16 16) u80 80),Z2083,Z2083⟩,⟨Z3041,(R (R Z7009 u44 44) u104 104),Z3041,Z3041⟩⟩,⟨⟨Z488,(R (R Z4777 u8 8) u106 106),Z7843,Z488⟩,⟨Z1396,(R Z5568 u106 106),Z1396,Z1396⟩,⟨(R u109 Z2324 109),Z6432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R Z7305 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R Z613 u80 80),Z4957,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5782 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2526 49),Z6590,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3710,(R (R (R (R Z7445 u16 16) u80 80) u98 98) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4119 u63 63) u127 127),(R Z7655 u88 88),(R u65 Z125 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5174 u106 106),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6134,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2820,(R (R Z6840 u98 98) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4552 u63 63) u127 127),(R (R Z7749 u44 44) u98 98),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),Z5443,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z6328 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7105,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z522,(R Z4816 u8 8),Z522,Z522⟩,⟨(R u60 Z1423 60),(R Z5610 u106 106),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2359 109),(R Z6470 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3531,(R Z7362 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z695 u16 16),Z4991,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2578 49),(R Z6622 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3763,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R (R Z7484 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5047,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6012,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2651 u20 20),Z6690,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z180,Z4202,(R Z7682 u88 88),Z180⟩,⟨Z1111,Z5231,Z1111,Z1111⟩,⟨Z1948,(R Z6196 u98 98),Z1948,Z1948⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6864 u44 44),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z347,(R (R Z4691 u63 63) u127 127),(R (R Z7799 u44 44) u104 104),Z347⟩,⟨Z1348,(R Z5490 u106 106),Z1348,Z1348⟩,⟨Z2275,Z6368,Z2275,Z2275⟩,⟨Z3328,(R Z7219 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z556,(R Z4850 u8 8),Z556,Z556⟩,⟨(R u29 Z1477 29),Z5675,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2473,Z6528,Z2473,Z2473⟩,⟨Z3613,(R (R (R Z7413 u16 16) u80 80) u98 98),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u8 8),Z7585,(R u1 Z40 1)⟩,⟨(R u84 Z923 84),Z5097,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1787 u39 39),(R Z6054 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2734,(R (R Z6779 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z247,Z4336,(R Z7710 u104 104),Z247⟩,⟨(R Z1147 u88 88),Z5263,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6258,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6941 u16 16) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4755 u8 8),(R Z7820 u44 44),(R u65 Z447 65)⟩,⟨Z1376,Z5527,Z1376,Z1376⟩,⟨(R (R u45 Z2312 45) u61 61),Z6408,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3403,Z7283,Z3403,Z3403⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4900 u8 8) u63 63) u127 127),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),(R Z5733 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),(R Z6564 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3649,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4048 u8 8) u63 63) u127 127),(R (R Z7642 u64 64) u88 88),(R u1 Z91 1)⟩,⟨Z980,(R Z5141 u106 106),Z980,Z980⟩,⟨Z1825,Z6094,Z1825,Z1825⟩,⟨Z2783,Z6812,Z2783,Z2783⟩⟩,⟨⟨Z291,Z4454,(R (R Z7734 u44 44) u98 98),Z291⟩,⟨(R Z1199 u88 88),(R (R Z5309 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7055,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z499,(R Z4799 u8 8),Z499,Z499⟩,⟨Z1407,Z5577,Z1407,Z1407⟩,⟨Z2329,Z6442,Z2329,Z2329⟩,⟨Z3467,Z7321,Z3467,Z3467⟩⟩,⟨⟨(R Z617 u80 80),Z4968,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5798 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2531 49),(R Z6598 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3716,(R (R (R Z7449 u16 16) u80 80) u98 98),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u65 Z129 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5182 u63 63) u127 127),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1871,(R Z6144 u44 44),Z1871,Z1871⟩,⟨(R Z2835 u127 127),(R Z6845 u98 98),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z328,(R Z4563 u106 106),(R Z7754 u98 98),Z328⟩,⟨(R u93 Z1293 93),Z5455,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2217,(R (R Z6334 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7148 u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z535,(R Z4821 u8 8),Z535,Z535⟩,⟨(R u60 Z1432 60),Z5621,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2383 45),(R Z6482 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3546,(R Z7374 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R Z718 u80 80),Z5003,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1604 u127 127),Z5968,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2588 49),(R Z6630 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3793,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5059,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6024,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R Z6708 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z185,Z4219,(R (R Z7687 u64 64) u88 88),Z185⟩,⟨Z1127,Z5241,Z1127,Z1127⟩,⟨(R (R Z1971 u98 98) u104 104),Z6210,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2893,Z6870,Z2893,Z2893⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4718 u63 63) u127 127),(R Z7803 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1354,(R (R Z5498 u63 63) u127 127),Z1354,Z1354⟩,⟨(R (R Z2291 u106 106) u124 124),Z6380,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3339,Z7245,Z3339,Z3339⟩⟩,⟨⟨Z560,(R (R (R Z4858 u8 8) u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1486 93),(R Z5689 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6538 u98 98) u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3618,(R (R Z7418 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4013 u8 8),(R Z7591 u98 98),(R u1 Z44 1)⟩,⟨Z934,Z5104,Z934,Z934⟩,⟨(R u103 Z1796 103),(R Z6062 u98 98),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2750,(R (R Z6784 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z275,(R (R Z4368 u63 63) u127 127),(R (R Z7717 u44 44) u64 64),Z275⟩,⟨Z1155,(R (R Z5276 u63 63) u127 127),Z1155,Z1155⟩,⟨(R u103 Z2029 103),Z6270,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6952 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z466,(R (R Z4761 u8 8) u106 106),(R (R Z7826 u44 44) u64 64),Z466⟩,⟨Z1383,Z5537,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6416,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3433,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4916,Z599,Z599⟩,⟨(R u29 Z1502 29),(R (R Z5742 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z6572 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3674,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4070,(R (R Z7646 u88 88) u98 98),(R u1 Z101 1)⟩,⟨(R u84 Z1019 84),Z5148,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,(R (R Z6110 u16 16) u80 80),Z1834,Z1834⟩,⟨Z2787,(R (R Z6822 u44 44) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z295,(R (R Z4510 u63 63) u127 127),(R (R Z7740 u64 64) u98 98),Z295⟩,⟨Z1216,(R (R Z5430 u63 63) u127 127),Z1216,Z1216⟩,⟨(R Z2158 u44 44),(R (R Z6314 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u60 Z3054 60),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4803 u8 8),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u45 Z2333 45),(R Z6452 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,(R Z7334 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4974,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z5807,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),(R Z6606 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4152,(R (R Z7664 u88 88) u104 104),(R (R Z162 u8 8) u20 20)⟩,⟨(R u93 Z1076 93),Z5208,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6156,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2844,(R Z6849 u44 44),Z2844,Z2844⟩⟩,⟨⟨Z332,(R Z4596 u106 106),(R Z7771 u104 104),Z332⟩,⟨Z1316,(R (R Z5463 u63 63) u127 127),Z1316,Z1316⟩,⟨Z2224,(R (R Z6342 u16 16) u80 80),Z2224,Z2224⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7189 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z541,(R Z4827 u8 8),Z541,Z541⟩,⟨(R u84 Z1444 84),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6496 u98 98),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3563,Z7395,Z3563,Z3563⟩⟩,⟨⟨Z722,(R (R Z5011 u63 63) u127 127),Z722,Z722⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5982 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6640 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3800,(R (R (R Z7470 u16 16) u44 44) u80 80),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R (R Z7475 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),(R (R Z5028 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1645,Z5996,Z1645,Z1645⟩,⟨(R u113 Z2613 113),Z6656,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4174,(R (R Z7671 u44 44) u88 88),(R (R Z167 u8 8) u20 20)⟩,⟨Z1095,Z5216,Z1095,Z1095⟩,⟨Z1925,(R (R Z6174 u16 16) u80 80),Z1925,Z1925⟩,⟨Z2853,(R (R Z6856 u44 44) u104 104),Z2853,Z2853⟩⟩,⟨⟨Z340,(R Z4656 u106 106),(R Z7776 u44 44),Z340⟩,⟨Z1329,(R Z5474 u106 106),Z1329,Z1329⟩,⟨Z2236,Z6352,Z2236,Z2236⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7196 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z546,(R (R (R Z4837 u8 8) u63 63) u127 127),Z546,Z546⟩,⟨(R u84 Z1453 84),Z5654,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2435,(R Z6506 u44 44),Z2435,Z2435⟩,⟨Z3572,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R Z7547 u44 44),(R u65 Z32 65)⟩,⟨(R Z905 u20 20),Z5069,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1730,Z6036,Z1730,Z1730⟩,⟨Z2681,(R Z6756 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4252 u63 63) u127 127),(R Z7695 u98 98),(R u1 Z195 1)⟩,⟨Z1140,Z5253,Z1140,Z1140⟩,⟨(R (R Z1976 u98 98) u104 104),Z6238,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2933 113),(R Z6883 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4737 u8 8),(R Z7809 u104 104),(R u1 Z408 1)⟩,⟨Z1359,Z5515,Z1359,Z1359⟩,⟨(R u45 Z2298 45),Z6390,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3357,(R Z7255 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z565,(R Z4872 u8 8),Z565,Z565⟩,⟨(R u93 Z1491 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z6550 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R (R (R (R Z7424 u16 16) u80 80) u88 88) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4032 u8 8),(R (R Z7617 u44 44) u64 64),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),Z5118,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z1809 103),Z6078,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2770,(R (R Z6789 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z284,Z4388,Z7724,Z284⟩,⟨Z1170,(R (R Z5284 u63 63) u127 127),Z1170,Z1170⟩,⟨(R (R Z2053 u8 8) u39 39),Z6284,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2999,(R Z6984 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z478,(R Z4771 u8 8),(R Z7836 u64 64),Z478⟩,⟨Z1393,(R (R Z5558 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R (R Z7302 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z607,Z4933,Z607,Z607⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5760 u63 63) u127 127),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2523 49),Z6584,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3694,(R (R Z7442 u16 16) u80 80),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4106,(R (R Z7652 u88 88) u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z1030 84),(R (R Z5164 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1854,Z6126,Z1854,Z1854⟩,⟨(R u103 Z2816 103),(R (R Z6828 u64 64) u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z300,(R (R Z4549 u63 63) u127 127),(R (R Z7746 u98 98) u104 104),Z300⟩,⟨Z1254,Z5438,Z1254,Z1254⟩,⟨Z2189,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2189,Z2189⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z517,(R Z4813 u8 8),Z517,Z517⟩,⟨(R u60 Z1417 60),Z5603,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2338 45),(R (R Z6462 u88 88) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3505,(R Z7345 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z671,Z4985,Z671,Z671⟩,⟨(R u29 Z1567 29),(R Z5843 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,(R Z6616 u104 104),Z2575,Z2575⟩,⟨Z3759,(R (R Z7459 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R (R Z7480 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),(R (R (R Z5041 u63 63) u106 106) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6006,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),Z6668,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4188 u63 63) u127 127),(R (R Z7677 u64 64) u88 88),(R u84 Z175 84)⟩,⟨Z1106,Z5224,Z1106,Z1106⟩,⟨Z1943,Z6184,Z1943,Z1943⟩,⟨Z2868,(R Z6861 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4671 u63 63) u106 106) u127 127),Z7782,(R u103 Z344 103)⟩,⟨Z1342,(R (R Z5480 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2240,Z6360,Z2240,Z2240⟩,⟨Z3320,(R (R Z7200 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z551,(R (R Z4842 u8 8) u106 106),Z551,Z551⟩,⟨(R u29 Z1469 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6518,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3591,(R (R Z7409 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u8 8),(R Z7576 u88 88),(R u1 Z37 1)⟩,⟨(R u84 Z920 84),Z5091,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1737,Z6046,Z1737,Z1737⟩,⟨(R u113 Z2714 113),Z6770,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4322,(R Z7707 u104 104),(R u65 Z232 65)⟩,⟨(R Z1144 u88 88),Z5259,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2021 103),Z6252,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2946,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4750 u8 8) u63 63) u127 127),(R Z7815 u104 104),(R u65 Z440 65)⟩,⟨Z1369,Z5522,Z1369,Z1369⟩,⟨(R u45 Z2305 45),(R Z6398 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3382,(R Z7269 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z579,(R Z4890 u8 8),Z579,Z579⟩,⟨(R u93 Z1495 93),Z5720,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z6558 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3642,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,(R Z4036 u8 8),(R Z7638 u88 88),Z88⟩,⟨(R u84 Z969 84),Z5133,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1821,Z6088,Z1821,Z1821⟩,⟨Z2779,Z6797,Z2779,Z2779⟩⟩,⟨⟨Z288,Z4422,(R Z7731 u64 64),Z288⟩,⟨(R Z1196 u88 88),Z5298,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3045,(R Z7017 u44 44),Z3045,Z3045⟩⟩,⟨⟨Z491,(R Z4779 u8 8),(R Z7851 u64 64),Z491⟩,⟨Z1400,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1400,Z1400⟩,⟨(R u109 Z2325 109),Z6434,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z614 u80 80),Z4960,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5785 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3712,(R (R (R (R Z7446 u16 16) u44 44) u80 80) u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4120 u63 63) u127 127),(R Z7656 u88 88),(R u65 Z126 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z5177 u63 63) u106 106) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6138 u104 104),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z6841 u44 44) u98 98),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4553,(R (R Z7750 u44 44) u98 98),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R Z5447 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2210 u44 44),(R (R Z6329 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7110 u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z524,(R Z4817 u8 8),Z524,Z524⟩,⟨Z1425,(R (R Z5616 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u109 Z2364 109),(R Z6472 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3536,(R (R Z7370 u44 44) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z696,Z4996,Z696,Z696⟩,⟨(R u93 Z1590 93),(R (R Z5859 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),(R Z6624 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3764,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5050 u63 63) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6014,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,Z6694,Z2660,Z2660⟩⟩,⟨⟨(R u84 Z181 84),Z4206,(R Z7683 u88 88),(R u84 Z181 84)⟩,⟨Z1114,(R (R Z5234 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1949,Z6198,Z1949,Z1949⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6865 u44 44),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z380,(R (R Z4692 u63 63) u127 127),(R (R Z7800 u44 44) u104 104),Z380⟩,⟨Z1349,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1349,Z1349⟩,⟨Z2277,(R Z6374 u44 44),Z2277,Z2277⟩,⟨Z3331,(R (R Z7228 u88 88) u98 98),Z3331,Z3331⟩⟩,⟨⟨Z557,(R (R Z4852 u8 8) u106 106),Z557,Z557⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5679 u63 63) u127 127),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6532 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3614,(R (R Z7414 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4002 u8 8),(R Z7587 u64 64),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),Z5098,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1788 u39 39),(R Z6056 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u62 Z2745 62),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z255,Z4355,(R Z7712 u44 44),Z255⟩,⟨Z1148,Z5264,Z1148,Z1148⟩,⟨(R (R u103 Z2026 103) u104 104),Z6260,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z2962 60),(R (R Z6943 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4757 u8 8),(R Z7821 u44 44),(R u65 Z452 65)⟩,⟨Z1380,(R (R Z5531 u63 63) u127 127),Z1380,Z1380⟩,⟨(R u109 Z2313 109),(R Z6410 u98 98),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z7284,Z3417,Z3417⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4910,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1499 93),(R Z5734 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),(R (R Z6566 u64 64) u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3651,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4050,(R (R Z7643 u88 88) u98 98),(R u1 Z92 1)⟩,⟨Z988,Z5143,Z988,Z988⟩,⟨Z1828,Z6096,Z1828,Z1828⟩,⟨(R Z2784 u126 126),(R (R Z6819 u88 88) u98 98),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z292,(R (R Z4466 u63 63) u127 127),(R Z7736 u98 98),Z292⟩,⟨Z1203,Z5420,Z1203,Z1203⟩,⟨(R Z2133 u106 106),(R (R Z6308 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),Z7057,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z502,(R Z4800 u8 8),Z502,Z502⟩,⟨Z1408,(R (R Z5580 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z6444,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,Z7323,Z3488,Z3488⟩⟩,⟨⟨Z618,Z4970,Z618,Z618⟩,⟨(R u93 Z1532 93),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2532 49),(R Z6600 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3718,(R (R (R Z7450 u16 16) u80 80) u98 98),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R (R Z7661 u88 88) u104 104),(R u65 Z130 65)⟩,⟨Z1042,Z5183,Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z6146,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2840,(R Z6846 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z329,Z4574,(R Z7755 u98 98),Z329⟩,⟨(R u93 Z1299 93),Z5458,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2218,(R (R Z6336 u16 16) u80 80),Z2218,Z2218⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7157 u44 44) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z536,(R Z4822 u8 8),Z536,Z536⟩,⟨Z1440,(R (R Z5624 u63 63) u127 127),Z1440,Z1440⟩,⟨(R u45 Z2386 45),(R Z6484 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3547,(R (R Z7376 u64 64) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z719 u80 80),(R Z5005 u106 106),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,(R (R Z5970 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u49 Z2589 49),(R Z6632 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3794,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R (R Z7505 u44 44) u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5062,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6026 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2667 84),(R Z6712 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4226 u106 106),(R (R Z7689 u98 98) u104 104),(R u84 Z186 84)⟩,⟨Z1128,Z5243,Z1128,Z1128⟩,⟨(R (R Z1972 u98 98) u104 104),Z6218,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u49 Z2902 49),Z6872,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4719 u63 63) u127 127),(R Z7804 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨(R (R Z2292 u106 106) u124 124),Z6382,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3351,(R Z7248 u98 98),Z3351,Z3351⟩⟩,⟨⟨Z561,(R Z4859 u8 8),Z561,Z561⟩,⟨(R u93 Z1487 93),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),(R (R Z6540 u98 98) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,(R (R Z7419 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4014 u8 8),(R (R Z7605 u44 44) u104 104),(R u1 Z45 1)⟩,⟨Z936,(R Z5108 u106 106),Z936,Z936⟩,⟨(R u103 Z1797 103),Z6066,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u62 Z2754 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z276,Z4370,Z7720,Z276⟩,⟨Z1158,(R Z5278 u106 106),Z1158,Z1158⟩,⟨Z2041,Z6272,Z2041,Z2041⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6956,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z471,(R Z4764 u8 8),(R Z7828 u44 44),Z471⟩,⟨Z1388,(R (R Z5541 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2317 109),(R Z6418 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3434,(R (R Z7296 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z600,(R (R Z4920 u63 63) u127 127),Z600,Z600⟩,⟨(R u29 Z1503 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2518 113),(R Z6576 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3675,(R (R (R Z7437 u16 16) u44 44) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4082,(R (R Z7647 u88 88) u98 98),(R u1 Z102 1)⟩,⟨(R u84 Z1023 84),(R (R Z5156 u63 63) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1837,(R (R Z6112 u16 16) u80 80),Z1837,Z1837⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6823 u88 88),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z296,(R (R Z4511 u63 63) u127 127),(R (R (R Z7741 u44 44) u98 98) u104 104),Z296⟩,⟨(R (R Z1222 u8 8) u20 20),Z5432,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R Z2159 u44 44),(R (R Z6316 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3056 60),(R (R (R Z7072 u16 16) u80 80) u98 98),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4804 u8 8),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1412,(R (R Z5597 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u45 Z2334 45),(R (R Z6454 u88 88) u98 98),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7338 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4975,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),(R Z6608 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3737,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4156,(R (R Z7665 u88 88) u104 104),(R Z163 u8 8)⟩,⟨(R u93 Z1077 93),Z5210,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6158,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2846,Z6851,Z2846,Z2846⟩⟩,⟨⟨(R u103 Z333 103),Z4608,(R Z7772 u104 104),(R u103 Z333 103)⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨Z2225,(R (R Z6344 u16 16) u80 80),Z2225,Z2225⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z542,(R Z4829 u8 8),Z542,Z542⟩,⟨Z1445,Z5638,Z1445,Z1445⟩,⟨(R u109 Z2412 109),Z6498,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3564,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z724,(R Z5014 u106 106),Z724,Z724⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5984 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6644 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3811,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R (R Z7476 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z750,(R Z5036 u106 106),Z750,Z750⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5998 u104 104),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z6658,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z172,Z4176,(R (R (R Z7672 u44 44) u64 64) u88 88),Z172⟩,⟨Z1096,Z5218,Z1096,Z1096⟩,⟨Z1936,Z6178,Z1936,Z1936⟩,⟨Z2856,(R Z6858 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u103 Z341 103),(R Z4659 u106 106),(R Z7777 u44 44),(R u103 Z341 103)⟩,⟨Z1330,Z5475,Z1330,Z1330⟩,⟨Z2237,(R Z6354 u88 88),Z2237,Z2237⟩,⟨Z3317,(R (R Z7197 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4838 u8 8),Z547,Z547⟩,⟨(R u84 Z1456 84),(R Z5656 u106 106),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6508 u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3575,(R (R Z7405 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u8 8),(R Z7565 u64 64),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),(R (R Z5072 u63 63) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1734,Z6038,Z1734,Z1734⟩,⟨(R u49 Z2682 49),Z6758,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4314,(R (R Z7696 u64 64) u98 98),(R u65 Z221 65)⟩,⟨Z1141,Z5254,Z1141,Z1141⟩,⟨(R u103 Z2015 103),Z6242,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2934 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4738 u8 8),(R (R Z7811 u64 64) u104 104),(R u1 Z414 1)⟩,⟨Z1360,Z5516,Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z6392,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3359,(R Z7257 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z567,(R (R (R Z4875 u8 8) u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1492 93),(R (R Z5716 u63 63) u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R Z6552 u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4033 u8 8),Z7618,(R u65 Z67 65)⟩,⟨Z962,Z5122,Z962,Z962⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨Z2772,(R (R Z6790 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z285,Z4408,(R Z7726 u64 64),Z285⟩,⟨Z1172,(R Z5292 u106 106),Z1172,Z1172⟩,⟨(R (R Z2054 u8 8) u39 39),Z6288,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u60 Z3009 60),Z6987,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z483,(R Z4773 u8 8),(R Z7841 u64 64),Z483⟩,⟨Z1394,(R Z5566 u106 106),Z1394,Z1394⟩,⟨(R u109 Z2322 109),Z6428,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R (R Z7303 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z611,(R (R Z4936 u63 63) u127 127),Z611,Z611⟩,⟨(R u29 Z1508 29),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z6586,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3707,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4117 u63 63) u127 127),(R (R Z7653 u44 44) u88 88),(R u65 Z117 65)⟩,⟨(R u84 Z1031 84),(R Z5172 u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1864,Z6128,Z1864,Z1864⟩,⟨Z2817,Z6830,Z2817,Z2817⟩⟩,⟨⟨Z314,(R (R Z4550 u63 63) u127 127),(R (R (R Z7747 u64 64) u98 98) u104 104),Z314⟩,⟨(R u29 Z1255 29),Z5439,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2204,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2204,Z2204⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7096,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z518,(R Z4814 u8 8),Z518,Z518⟩,⟨Z1419,(R (R Z5607 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6464 u88 88) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3506,Z7351,Z3506,Z3506⟩⟩,⟨⟨(R Z693 u16 16),Z4986,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2576 49),(R Z6618 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3760,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7481 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z5043,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6008,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2628,Z6674,Z2628,Z2628⟩⟩,⟨⟨Z178,Z4194,(R Z7679 u88 88),Z178⟩,⟨Z1107,(R Z5228 u106 106),Z1107,Z1107⟩,⟨Z1945,Z6192,Z1945,Z1945⟩,⟨Z2871,(R (R Z6862 u64 64) u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4672 u63 63) u106 106) u127 127),(R (R Z7797 u44 44) u104 104),(R u103 Z345 103)⟩,⟨Z1344,(R Z5488 u106 106),Z1344,Z1344⟩,⟨Z2241,(R Z6362 u98 98),Z2241,Z2241⟩,⟨Z3323,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z554,(R Z4844 u8 8),Z554,Z554⟩,⟨(R u29 Z1471 29),(R Z5673 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6520,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3593,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3990 u8 8),(R Z7578 u98 98),(R u1 Z38 1)⟩,⟨(R u84 Z921 84),Z5093,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,⟨(R u113 Z2720 113),(R Z6771 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4330,(R Z7708 u104 104),(R u65 Z233 65)⟩,⟨(R Z1145 u88 88),(R Z5261 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2022 103),(R Z6254 u98 98),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u62 Z2952 62),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4753 u8 8),(R (R Z7816 u64 64) u104 104),(R u65 Z441 65)⟩,⟨Z1370,(R Z5525 u106 106),Z1370,Z1370⟩,⟨(R u45 Z2306 45),(R Z6402 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3384,(R Z7270 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z4893 u8 8) u63 63) u127 127),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),(R (R Z5724 u63 63) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z6560 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3644,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4046 u8 8) u63 63) u127 127),(R Z7640 u88 88),(R u1 Z89 1)⟩,⟨(R u84 Z970 84),(R (R Z5137 u63 63) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1822,Z6090,Z1822,Z1822⟩,⟨(R Z2781 u126 126),Z6809,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z289,Z4430,(R Z7732 u64 64),Z289⟩,⟨(R Z1197 u88 88),(R (R Z5302 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7035 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z496,(R Z4780 u8 8),(R Z7852 u64 64),Z496⟩,⟨Z1403,Z5572,Z1403,Z1403⟩,⟨(R u109 Z2326 109),Z6438,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7309,Z3462,Z3462⟩⟩,⟨⟨Z615,Z4961,Z615,Z615⟩,⟨(R u93 Z1528 93),(R Z5796 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2529 49),Z6594,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3713,(R (R (R Z7447 u16 16) u80 80) u98 98),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4123,(R Z7657 u88 88),(R u65 Z127 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5178,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1869 u104 104),(R Z6140 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2829 103),(R Z6842 u98 98),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4554,(R (R Z7751 u44 44) u98 98),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),Z5448,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2211 u44 44),(R (R Z6330 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7126,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4819 u8 8) u106 106),Z529,Z529⟩,⟨(R u60 Z1426 60),(R Z5618 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6474 u88 88),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3540,(R Z7371 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z714,Z4997,Z714,Z714⟩,⟨(R u93 Z1591 93),(R (R Z5865 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3773,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R (R Z7486 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5053 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6016,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2661 84),Z6696,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 Z183 84),Z4214,(R Z7685 u88 88),(R u84 Z183 84)⟩,⟨Z1119,Z5238,Z1119,Z1119⟩,⟨Z1960,(R Z6202 u104 104),Z1960,Z1960⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6866 u44 44),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4707 u63 63) u127 127),(R (R Z7801 u44 44) u104 104),(R (R Z400 u80 80) u88 88)⟩,⟨Z1350,Z5494,Z1350,Z1350⟩,⟨Z2286,(R Z6376 u44 44),Z2286,Z2286⟩,⟨Z3333,(R (R Z7230 u88 88) u104 104),Z3333,Z3333⟩⟩,⟨⟨Z558,(R Z4854 u8 8),Z558,Z558⟩,⟨(R u93 Z1484 93),(R Z5687 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6534 u98 98),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3615,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4006 u8 8),(R (R Z7589 u98 98) u104 104),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5101 u63 63) u127 127),Z926,Z926⟩,⟨Z1789,Z6058,Z1789,Z1789⟩,⟨(R u62 Z2748 62),(R (R Z6782 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z267,Z4356,(R Z7715 u44 44),Z267⟩,⟨Z1149,(R (R Z5267 u63 63) u127 127),Z1149,Z1149⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6262 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u62 Z2965 62),(R (R Z6944 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z455,(R Z4758 u8 8),(R (R Z7822 u44 44) u64 64),Z455⟩,⟨Z1381,Z5533,Z1381,Z1381⟩,⟨(R u109 Z2314 109),(R Z6412 u98 98),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,(R Z7291 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z593,Z4912,Z593,Z593⟩,⟨Z1500,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1500,Z1500⟩,⟨(R u113 Z2515 113),(R (R Z6568 u64 64) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3653,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R (R (R Z7644 u88 88) u98 98) u104 104),(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),Z5144,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1830,Z6106,Z1830,Z1830⟩,⟨(R Z2785 u126 126),(R Z6820 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z293,Z4474,(R Z7738 u98 98),Z293⟩,⟨Z1205,Z5422,Z1205,Z1205⟩,⟨Z2156,(R (R (R Z6310 u16 16) u80 80) u98 98),Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),Z7066,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z506,(R Z4801 u8 8),Z506,Z506⟩,⟨Z1409,Z5587,Z1409,Z1409⟩,⟨(R u45 Z2331 45),(R Z6446 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7324 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4972 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5803,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R (R Z6602 u44 44) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3719,(R (R (R Z7451 u16 16) u80 80) u98 98),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z141,Z4138,(R (R Z7662 u88 88) u104 104),Z141⟩,⟨(R u29 Z1044 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),Z6148,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2841,(R (R Z6847 u64 64) u98 98),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4587 u63 63) u127 127),(R Z7757 u98 98),(R u103 Z330 103)⟩,⟨Z1304,Z5459,Z1304,Z1304⟩,⟨Z2220,(R (R Z6338 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7180 u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z537,(R (R (R Z4825 u8 8) u63 63) u127 127),Z537,Z537⟩,⟨(R u84 Z1441 84),(R Z5632 u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2395 45),(R Z6488 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3550,(R Z7378 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R Z720 u80 80),Z5006,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1627 u16 16),Z5976,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2590 49),(R Z6636 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3795,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R Z7509 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5064,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6028 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2670 84),(R (R Z6749 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4228 u106 106),(R Z7692 u98 98),(R u84 Z187 84)⟩,⟨Z1131,(R (R Z5246 u63 63) u127 127),Z1131,Z1131⟩,⟨(R (R Z1973 u98 98) u104 104),Z6224,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u113 Z2921 113),(R Z6873 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4720 u63 63) u127 127),(R Z7806 u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R (R Z5502 u63 63) u127 127),Z1356,Z1356⟩,⟨(R Z2293 u124 124),Z6384,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3352,(R (R Z7249 u98 98) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z562,(R Z4864 u8 8),Z562,Z562⟩,⟨(R u93 Z1488 93),Z5693,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),(R (R Z6542 u44 44) u98 98),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3620,(R (R Z7421 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4016 u8 8),(R Z7608 u104 104),(R u65 Z62 65)⟩,⟨(R Z957 u20 20),Z5109,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1798 103),(R Z6070 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2757,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z277,Z4382,Z7721,Z277⟩,⟨Z1160,Z5279,Z1160,Z1160⟩,⟨Z2042,Z6276,Z2042,Z2042⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6975 u44 44) u88 88),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z472,(R (R (R Z4767 u8 8) u63 63) u127 127),(R Z7830 u44 44),Z472⟩,⟨Z1389,(R Z5544 u106 106),Z1389,Z1389⟩,⟨(R u109 Z2318 109),(R Z6420 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3437,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z601,Z4923,Z601,Z601⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5749 u63 63) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3689,(R (R Z7438 u16 16) u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4088,(R (R Z7648 u88 88) u98 98),(R u1 Z103 1)⟩,⟨(R u84 Z1024 84),(R Z5158 u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1839 u44 44),Z6114,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2810 u39 39),(R Z6824 u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z297,(R (R Z4512 u63 63) u127 127),(R (R Z7743 u98 98) u104 104),Z297⟩,⟨(R (R Z1224 u8 8) u20 20),Z5433,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2160 u44 44),(R (R (R Z6317 u16 16) u80 80) u104 104),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3061 60),(R (R Z7077 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4806 u8 8) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1413,Z5599,Z1413,Z1413⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6456 u88 88) u98 98),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3496,(R Z7340 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4978 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2555 113),(R Z6610 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3738,(R (R Z7455 u16 16) u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4162 u106 106),(R (R (R Z7666 u64 64) u88 88) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1082 93),Z5211,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6162,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2847,Z6853,Z2847,Z2847⟩⟩,⟨⟨Z334,(R (R Z4618 u63 63) u127 127),(R Z7773 u104 104),Z334⟩,⟨Z1322,(R Z5466 u106 106),Z1322,Z1322⟩,⟨Z2229,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2229,Z2229⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7191 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z543,(R (R Z4831 u8 8) u106 106),Z543,Z543⟩,⟨(R u84 Z1447 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6500,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3566,(R (R Z7400 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5020 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5988,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6648 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3813,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R (R Z7477 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z771 u80 80),(R Z5037 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),(R Z6000 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),Z6660,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4186 u63 63) u127 127),(R Z7673 u88 88),(R u84 Z173 84)⟩,⟨Z1099,(R (R Z5221 u63 63) u127 127),Z1099,Z1099⟩,⟨Z1937,Z6180,Z1937,Z1937⟩,⟨Z2859,(R Z6859 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4669 u63 63) u106 106) u127 127),(R Z7778 u44 44),(R u103 Z342 103)⟩,⟨Z1335,Z5476,Z1335,Z1335⟩,⟨Z2238,(R Z6356 u88 88),Z2238,Z2238⟩,⟨Z3318,(R (R Z7198 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z548,(R Z4839 u8 8),Z548,Z548⟩,⟨(R Z1462 u124 124),Z5658,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6512,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3579,(R (R Z7406 u16 16) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,(R Z3979 u8 8),(R Z7567 u88 88),Z35⟩,⟨(R Z907 u20 20),Z5089,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,(R (R Z6042 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u113 Z2708 113),Z6766,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4316,Z7703,(R u65 Z226 65)⟩,⟨(R Z1142 u88 88),(R (R Z5257 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),Z6244,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z429,(R Z4742 u8 8),(R Z7812 u104 104),Z429⟩,⟨Z1363,(R (R Z5520 u63 63) u127 127),Z1363,Z1363⟩,⟨(R u45 Z2302 45),Z6394,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3372,(R Z7266 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z568,(R (R Z4884 u8 8) u106 106),Z568,Z568⟩,⟨(R u93 Z1493 93),(R Z5718 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R Z6554 u98 98),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4034 u8 8),(R (R Z7633 u88 88) u98 98),(R u65 Z69 65)⟩,⟨(R u84 Z967 84),(R (R Z5126 u63 63) u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1818,Z6084,Z1818,Z1818⟩,⟨Z2773,(R (R Z6791 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z286,(R (R Z4418 u63 63) u127 127),Z7727,Z286⟩,⟨Z1193,(R Z5294 u106 106),Z1193,Z1193⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z6294 u16 16) u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3019,(R (R Z6994 u44 44) u98 98),Z3019,Z3019⟩⟩,⟨⟨Z486,(R Z4775 u8 8),(R Z7842 u64 64),Z486⟩,⟨Z1395,(R Z5567 u106 106),Z1395,Z1395⟩,⟨(R u109 Z2323 109),Z6430,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R (R Z7304 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z612 u80 80),Z4952,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5778 u63 63) u127 127),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2525 49),Z6588,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3708,(R (R (R Z7444 u16 16) u80 80) u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4118 u63 63) u127 127),(R Z7654 u88 88),(R u65 Z118 65)⟩,⟨(R u84 Z1035 84),(R Z5173 u106 106),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z6130 u98 98),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u103 Z2819 103),Z6837,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4551 u63 63) u127 127),(R (R Z7748 u44 44) u98 98),(R Z321 u8 8)⟩,⟨Z1278,(R (R Z5442 u63 63) u127 127),Z1278,Z1278⟩,⟨Z2207,(R (R Z6326 u16 16) u80 80),Z2207,Z2207⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7099 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z519,(R Z4815 u8 8),Z519,Z519⟩,⟨(R u60 Z1420 60),Z5608,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2357 109),(R (R Z6468 u44 44) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3527,(R (R Z7354 u98 98) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4990 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5849 u63 63) u106 106) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2577 49),(R Z6620 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3762,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨Z776,(R (R Z5046 u63 63) u127 127),Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),Z6010,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2645 60),Z6680,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u84 Z179 84),Z4195,(R (R Z7681 u64 64) u88 88),(R u84 Z179 84)⟩,⟨Z1108,Z5230,Z1108,Z1108⟩,⟨Z1946,(R Z6194 u98 98),Z1946,Z1946⟩,⟨Z2877,(R Z6863 u44 44),Z2877,Z2877⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4690 u63 63) u127 127),(R (R Z7798 u44 44) u104 104),(R u103 Z346 103)⟩,⟨Z1347,(R Z5489 u106 106),Z1347,Z1347⟩,⟨Z2273,Z6366,Z2273,Z2273⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨Z555,(R (R (R Z4848 u8 8) u63 63) u127 127),Z555,Z555⟩,⟨(R u29 Z1473 29),Z5674,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2467,Z6524,Z2467,Z2467⟩,⟨Z3594,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3994 u8 8),(R Z7581 u44 44),(R u1 Z39 1)⟩,⟨(R u84 Z922 84),(R Z5095 u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1786 u39 39),Z6050,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2731,Z6773,Z2731,Z2731⟩⟩,⟨⟨Z244,Z4334,(R Z7709 u104 104),Z244⟩,⟨Z1146,Z5262,Z1146,Z1146⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6256 u98 98),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z6940 u16 16) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4754 u8 8),(R (R Z7817 u64 64) u104 104),(R u65 Z446 65)⟩,⟨Z1375,Z5526,Z1375,Z1375⟩,⟨(R u45 Z2308 45),(R Z6404 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3385,(R Z7275 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4897 u8 8) u63 63) u127 127),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1497 93),(R Z5732 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z6562 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3645,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4047 u8 8) u63 63) u127 127),(R Z7641 u88 88),(R u1 Z90 1)⟩,⟨Z979,Z5139,Z979,Z979⟩,⟨Z1824,Z6092,Z1824,Z1824⟩,⟨(R Z2782 u126 126),(R Z6810 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z290,(R Z4442 u106 106),(R (R Z7733 u98 98) u104 104),Z290⟩,⟨(R Z1198 u88 88),(R (R Z5306 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7053 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z497,(R (R (R Z4783 u8 8) u63 63) u127 127),Z497,Z497⟩,⟨Z1406,(R (R Z5576 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6440,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R Z7320 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4965 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5797 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2530 49),Z6596,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3715,(R (R (R Z7448 u16 16) u80 80) u98 98),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R (R Z7659 u64 64) u88 88),(R u65 Z128 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5179,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6142 u44 44),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6843 u98 98),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4556,(R (R (R Z7753 u44 44) u64 64) u98 98),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2212 u44 44),(R (R Z6332 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7145 u44 44) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z531,(R Z4820 u8 8),Z531,Z531⟩,⟨(R u60 Z1429 60),Z5620,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2382,(R Z6476 u88 88),Z2382,Z2382⟩,⟨Z3545,(R Z7372 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z715,(R (R Z5001 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1593 93),Z5954,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2587 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3774,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5058,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6020,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2664 84),Z6704,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u84 Z184 84),Z4218,(R (R Z7686 u64 64) u88 88),(R u84 Z184 84)⟩,⟨Z1120,(R Z5240 u106 106),Z1120,Z1120⟩,⟨Z1970,(R Z6206 u44 44),Z1970,Z1970⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6868 u44 44) u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4708 u63 63) u127 127),(R (R (R Z7802 u44 44) u64 64) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1353,Z5495,Z1353,Z1353⟩,⟨(R (R Z2289 u106 106) u124 124),Z6378,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3337,Z7243,Z3337,Z3337⟩⟩,⟨⟨Z559,(R Z4855 u8 8),Z559,Z559⟩,⟨(R u93 Z1485 93),(R Z5688 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6536 u98 98),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3616,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4011 u8 8),(R (R Z7590 u44 44) u98 98),(R u1 Z43 1)⟩,⟨Z927,Z5103,Z927,Z927⟩,⟨(R Z1791 u39 39),Z6060,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u62 Z2749 62),(R (R (R Z6783 u16 16) u80 80) u98 98),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4366 u63 63) u127 127),(R Z7716 u44 44),(R Z270 u8 8)⟩,⟨Z1154,Z5268,Z1154,Z1154⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6268 u44 44),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z459,(R Z4759 u8 8),(R Z7824 u44 44),Z459⟩,⟨Z1382,(R Z5535 u106 106),Z1382,Z1382⟩,⟨(R u109 Z2315 109),Z6414,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,(R (R Z7294 u16 16) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z594,Z4915,Z594,Z594⟩,⟨(R u29 Z1501 29),Z5739,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),(R Z6570 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,(R (R (R Z7434 u16 16) u80 80) u98 98),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4062,(R (R (R Z7645 u44 44) u88 88) u98 98),(R u1 Z100 1)⟩,⟨(R u84 Z1018 84),(R (R Z5147 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1831,Z6108,Z1831,Z1831⟩,⟨(R Z2786 u126 126),(R (R Z6821 u88 88) u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z294,Z4476,(R Z7739 u98 98),Z294⟩,⟨Z1210,Z5426,Z1210,Z1210⟩,⟨(R Z2157 u44 44),(R (R (R Z6312 u16 16) u80 80) u98 98),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3051 u127 127),(R (R Z7069 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4802 u8 8),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1410,Z5592,Z1410,Z1410⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6448 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3491,(R Z7332 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4973,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R (R Z5806 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z6604 u44 44) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3733,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u98 98),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z150,Z4147,(R (R Z7663 u88 88) u104 104),Z150⟩,⟨(R u93 Z1070 93),(R (R Z5189 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6154,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2843,(R Z6848 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z331,(R (R Z4588 u63 63) u127 127),(R (R Z7769 u44 44) u104 104),Z331⟩,⟨Z1307,Z5460,Z1307,Z1307⟩,⟨Z2223,(R (R Z6340 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3310,(R (R Z7188 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z539,(R Z4826 u8 8),Z539,Z539⟩,⟨Z1442,(R Z5633 u106 106),Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R Z6494 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3553,Z7388,Z3553,Z3553⟩⟩,⟨⟨(R Z721 u80 80),Z5007,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1628 u64 64),Z5980,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),(R Z6638 u44 44),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3799,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3878,(R (R Z7511 u64 64) u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5066 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z6030,Z1723,Z1723⟩,⟨(R u84 Z2673 84),(R Z6754 u98 98),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z189,(R (R Z4250 u63 63) u127 127),(R Z7693 u98 98),Z189⟩,⟨Z1138,Z5249,Z1138,Z1138⟩,⟨(R Z1974 u104 104),(R (R Z6234 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2927 113),Z6874,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4733 u8 8),(R (R Z7807 u64 64) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R (R Z5505 u63 63) u127 127),Z1357,Z1357⟩,⟨(R (R Z2294 u106 106) u124 124),Z6386,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3353,(R Z7251 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z563,(R (R (R Z4867 u8 8) u63 63) u127 127),Z563,Z563⟩,⟨(R u93 Z1489 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R (R Z6544 u44 44) u98 98),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3632,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4023 u8 8) u106 106),(R (R Z7611 u64 64) u104 104),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),Z5110,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R Z6072 u104 104),Z1800,Z1800⟩,⟨Z2763,(R (R Z6787 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z281,Z4384,(R Z7722 u64 64),Z281⟩,⟨Z1165,Z5280,Z1165,Z1165⟩,⟨Z2044,Z6278,Z2044,Z2044⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z6979 u88 88),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z475,(R Z4769 u8 8),(R (R Z7832 u44 44) u64 64),Z475⟩,⟨Z1390,(R (R Z5550 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R Z6422 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z605,Z4926,Z605,Z605⟩,⟨(R u29 Z1505 29),(R Z5754 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3690,(R (R Z7439 u16 16) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4094 u106 106),(R (R Z7649 u88 88) u98 98),(R u1 Z104 1)⟩,⟨(R u84 Z1025 84),Z5160,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1852,Z6118,Z1852,Z1852⟩,⟨(R (R Z2811 u39 39) u63 63),(R Z6825 u88 88),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z298,Z4513,(R (R Z7744 u98 98) u104 104),Z298⟩,⟨(R (R Z1226 u8 8) u20 20),Z5434,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2161,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2161,Z2161⟩,⟨(R u60 Z3067 60),(R (R Z7078 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4809 u8 8),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1414,(R Z5601 u106 106),Z1414,Z1414⟩,⟨(R u45 Z2336 45),(R Z6458 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R Z7341 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4979,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z5839 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2557 113),(R Z6612 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,(R (R Z7456 u16 16) u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4164 u106 106),(R (R Z7668 u44 44) u88 88),(R Z165 u20 20)⟩,⟨(R u93 Z1083 93),Z5213,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z6164,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2850,Z6854,Z2850,Z2850⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4619 u63 63) u127 127),(R Z7774 u104 104),(R u103 Z335 103)⟩,⟨Z1323,Z5468,Z1323,Z1323⟩,⟨Z2232,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2232,Z2232⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z544,(R Z4833 u8 8),Z544,Z544⟩,⟨(R u84 Z1450 84),(R (R Z5646 u63 63) u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2421 109),(R Z6502 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3569,(R (R (R Z7401 u16 16) u80 80) u98 98),Z3569,Z3569⟩⟩,⟨⟨(R Z746 u16 16),(R Z5022 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z5990 u98 98),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z6650 u44 44) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3818,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33963 ok33963)
