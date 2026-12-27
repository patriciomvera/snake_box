import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s36266 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 7305649321597894688782) (lf 57349)) (node (lf 1368227) (lf 954842291477217296) (lf 9003083065844430651448) (lf 1368227)) (node (lf 614467) (lf 1080963973643681832) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 891797947900542990) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3309923) (lf 91270471270436) (lf 11476770955)) (node (lf 26941189349415) (lf 94568201158680) (lf 1108019663248212084) (lf 26941189349415)) (node (lf 100949364644900102929465358) (lf 1409096) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742797) (lf 16846028880) (lf 7315742797) (lf 7315742797))) (node (node (lf 14026940557) (lf 963856087935901724) (lf 15839461484) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 8264925057125391384604) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 7896071253637961613364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958579) (lf 138005084799024) (lf 958579) (lf 958579))) (node (node (lf 118209782161559) (lf 5100863555) (lf 1071975469710950438) (lf 118209782161559)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 15033172040) (lf 6510321693) (lf 6510321693)) (node (lf 3522823) (lf 140754334580840) (lf 3522823) (lf 3522823)))) (node (node (node (lf 1597579) (lf 3342663) (lf 972891878251429902) (lf 1597579)) (node (lf 25841275035655) (lf 8264925050528321617936) (lf 140751985475652) (lf 25841275035655)) (node (lf 1026937276495052932) (lf 131948912148520) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 3457393) (lf 14496874534) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 8265006119719660945432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843418129) (lf 14362706006) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090799) (lf 747687708499165220) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 29139004497941) (lf 13087637544) (lf 17181884534) (lf 29139004497941)) (node (lf 135802505339063) (lf 954848888547246108) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804250415303) (lf 864791188845625398) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 1130512371275055172) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261038683667218452) (lf 131954482479180) (lf 118760409694256) (lf 1261038683667218452)) (node (lf 2056363) (lf 954849988058906654) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 15033172046) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 1152999579327774732) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 9002893894868871446548) (lf 13221601413)) (node (lf 31338833174565) (lf 105562780467216) (lf 140751985492038) (lf 31338833174565)) (node (lf 57729796874309) (lf 95669054980142) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 738675561106538518) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 3473789) (lf 108863999754296) (lf 25840603750407)) (node (lf 3691421747) (lf 774706007795548188) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 7896071250339426730030) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 91269867372582) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 99516339658901) (lf 13087637580) (lf 972886382169604132) (lf 99516339658901)) (node (lf 31339772813337) (lf 131951865233436) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638552) (lf 117659958689846) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 206716105719864) (lf 138003206422598) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1286299) (lf 16107044931) (lf 135254426697776) (lf 1286299)) (node (lf 864795044384964764) (lf 100067101294632) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345474265) (lf 85221546786828) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 1153011673955860492) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3359067) (lf 7231862349700968775702) (lf 10134610055)) (node (lf 15772000427) (lf 6715317487938654404632) (lf 9003056057440805912656) (lf 15772000427)) (node (lf 51132458639373) (lf 100067101491254) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 1130534358420930582) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783713206245908618) (lf 1008913528579162128) (lf 114362497499206) (lf 783713206245908618)) (node (lf 93091568025198314593337380) (lf 10469310492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509764628) (lf 11677581358) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141303419314385) (lf 1130537658029604902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47830836387863) (lf 13087653934) (lf 7305739406784581795878) (lf 47830836387863)) (node (lf 4362543129) (lf 963864888861179934) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 8265105220901695832128) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 1107999867945271376) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850382935736334) (lf 7822122127965194256400) (lf 8781532985775163473976) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 1008901980485435432) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1130537656284774412) (lf 1925349) (lf 1925349)) (node (lf 3211569) (lf 1153055654421626892) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 7674593210272011567118) (lf 155659)) (node (lf 10773348927599102173218) (lf 810742500590780432) (lf 972886384317087812) (lf 10773348927599102173218)) (node (lf 1663171) (lf 963875879145439272) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1044920335231418382) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 108862657576996) (lf 7453250302387237781643)) (node (lf 61026184060943) (lf 783709903281045528) (lf 1153051262549065832) (lf 61026184060943)) (node (lf 62127843434573) (lf 123156845822028) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 15570526312) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3422724115) (lf 94568940027934) (lf 2097368) (lf 3422724115)) (node (lf 65424767508503) (lf 810733700068573212) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 954862082686779444) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852433461) (lf 1130511270958104632) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488007) (lf 13086867528) (lf 9003056034351061729318) (lf 100615985488007)) (node (lf 1548467) (lf 100066161770526) (lf 1548467) (lf 1548467)) (node (lf 761933) (lf 131948912164940) (lf 761933) (lf 761933)) (node (lf 3293453) (lf 140754334613612) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 1153052356020912142) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 7822230214356251344912) (lf 9076897070334237114436) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 639016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449944167) (lf 891797948303196180) (lf 7449944167) (lf 7449944167))) (node (node (lf 774698310208405636) (lf 3277175) (lf 17181229094) (lf 774698310208405636)) (node (lf 62125695688745) (lf 1080947480969412632) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192721) (lf 7896017207143898185774) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080995317913796782) (lf 1130504672546062372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46731190509573) (lf 13086851112) (lf 972868789983297572) (lf 46731190509573)) (node (lf 135801968418983) (lf 963856087936237596) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 8265006136212335362102) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 1044942876092203076) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10268893333) (lf 131954482479182) (lf 936857579513495600) (lf 10268893333)) (node (lf 4362575925) (lf 963857187447881758) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 131955623329876) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 107761535320076) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3277139) (lf 90170020102166) (lf 1105927)) (node (lf 57728185999399) (lf 954842291477512208) (lf 1153049061244076102) (lf 57728185999399)) (node (lf 5302231115) (lf 1080959579624177710) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 137998776008726) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 116561319460899) (lf 134152767569976) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 7895918118056491204636) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 95662612480046) (lf 14295916691) (lf 14295916691)) (node (lf 13577312605488510795824) (lf 1130511269750145062) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 117110136316053) (lf 123156845822019) (lf 1098997067341004836) (lf 117110136316053)) (node (lf 4362543159) (lf 864777994169024542) (lf 4362543159) (lf 4362543159)) (node (lf 123159866671256) (lf 105558351347776) (lf 123159866671256) (lf 123159866671256)) (node (lf 208914994790492) (lf 1130533262130511942) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1286173) (lf 6420151563962208682000) (lf 1099005860212703280) (lf 1286173)) (node (lf 4362592287) (lf 11543363624) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 1130511268005314572) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309861) (lf 828739301008605196) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3490139) (lf 972868789043773462) (lf 13355901063)) (node (lf 95119232770189) (lf 7895918115857467949080) (lf 1153051260938453072) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 1080963977670688822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249700) (lf 11141341222) (lf 15638249700) (lf 15638249700))) (node (node (lf 26939175854093) (lf 13087408144) (lf 130855172161606) (lf 26939175854093)) (node (lf 101716973740181) (lf 94568469561372) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 8265105211006091182126) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011731804368) (lf 107762541953072) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 30238650327047) (lf 12080144436) (lf 9076626837863919976486) (lf 30238650327047)) (node (lf 106115288719513) (lf 6641611579735509680158) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056415) (lf 131954281152576) (lf 2056415) (lf 2056415)) (node (lf 3227907) (lf 127557845606504) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572064459407374) (lf 6420178585559972954128) (lf 8560181064089500958776) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 864790088797028392) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 698140415144149006) (lf 1925351) (lf 1925351)) (node (lf 3375413) (lf 107761669537806) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 936826793187737614) (lf 1204357)) (node (lf 99517413499013) (lf 94567664304144) (lf 972891881875308612) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 5100863528) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906709733) (lf 1130534357884059662) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3244397) (lf 129753378816036) (lf 42333143965709)) (node (lf 61026049777679) (lf 7084360455804573614104) (lf 1153056760107286632) (lf 61026049777679)) (node (lf 44535523123217) (lf 123156845822030) (lf 44535523123217) (lf 44535523123217)) (node (lf 131957302050988) (lf 15973179502) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 14161191059) (lf 86866519416862) (lf 135255500439656) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 7822239228152575868956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672326) (lf 12080218164) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 134706416615636) (lf 138003206307896) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6715326495144419672198) (lf 1597512) (lf 1153056755678101542) (lf 6715326495144419672198)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1008923970718318668) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 1130538762775740532) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 14496727060) (lf 4630683653)) (node (lf 127005875364007) (lf 819734302119346192) (lf 8781587036667273412678) (lf 127005875364007)) (node (lf 126458200121538) (lf 1080981565829988392) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986864231) (lf 1044920335634071572) (lf 7986864231) (lf 7986864231))) (node (node (lf 1171471) (lf 3506553) (lf 13959299120) (lf 1171471)) (node (lf 35737416572945) (lf 10201186328) (lf 35737416572945) (lf 35737416572945)) (node (lf 101553901350691461164236816) (lf 819750794927980590) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 891802896575283236) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 95669055676462) (lf 1044925280483147812) (lf 83418980840616371454885892)) (node (lf 7010591510958326464662) (lf 954848888547295260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 12214403126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1112522164304265398) (lf 1071964473856475204) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007063) (lf 1080980466318344259) (lf 118761215098928) (lf 119309428007063)) (node (lf 499765) (lf 8265096195010743402526) (lf 499765) (lf 499765)) (node (lf 193520556818524) (lf 131956428636256) (lf 193520556818524) (lf 193520556818524)) (node (lf 3473693) (lf 127552744914956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 108861718052886) (lf 2617434119)) (node (lf 57728186064937) (lf 8265096187314162008080) (lf 1153056757825585222) (lf 57728186064937)) (node (lf 128656485138570) (lf 98967589847092) (lf 128656485138570) (lf 128656485138570)) (node (lf 15503777959) (lf 891797948437413910) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 878300893047848976) (lf 114362363281476) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 783712100156768284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 95662746730542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363565) (lf 1130517866820010022) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6641530511650192507012) (lf 1597612) (lf 9076897052742051069988) (lf 6641530511650192507012)) (node (lf 35737953542185) (lf 1080950779504033822) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 963875879145537600) (lf 761883) (lf 761883)) (node (lf 1711431637323710524) (lf 138003206504528) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10478164998020038606860) (lf 5829873768000938803216) (lf 1108016358136594480) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 131952938975272) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214430691536) (lf 118757658820620) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3227943) (lf 1153029266142167052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 83572548485252) (lf 3408225) (lf 7674674279463350894614) (lf 83572548485252)) (node (lf 130303739076749) (lf 810731499300388888) (lf 1153056758496673872) (lf 130303739076749)) (node (lf 44535523106831) (lf 963875884916981824) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742763) (lf 2056240) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225005488064806924) (lf 13087473688) (lf 14497218640) (lf 1225005488064806924)) (node (lf 101716973625493) (lf 963864888726962204) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 131953073193006) (lf 121510599237781) (lf 121510599237781)) (node (lf 7718199347) (lf 114359611818032) (lf 7718199347) (lf 7718199347))) (node (node (lf 87421443301523) (lf 12214362166) (lf 1153029267886997542) (lf 87421443301523)) (node (lf 864792845495992472) (lf 7895990176750040891422) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728667) (lf 622664) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 138005085618292) (lf 3326211) (lf 3326211))) (node (node (lf 999903581552459926) (lf 7822131135164449013776) (lf 9002947957855609290808) (lf 999903581552459926)) (node (lf 106115624304824) (lf 1008905279020367912) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 738675560569667598) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 127552879132686) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 7674674275065304383502) (lf 1335431)) (node (lf 1026915284114751620) (lf 11543904272) (lf 1044953873959944260) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 131948912115752) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 698140415546802196) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720907) (lf 3309935) (lf 17181212708) (lf 86321394720907)) (node (lf 855780147877691534) (lf 7084369463003828371480) (lf 1153056760912593012) (lf 855780147877691534)) (node (lf 62127843418185) (lf 1008922876307046484) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856700463) (lf 16510050422) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 15944596496403) (lf 1008893184392585246) (lf 135255903092846) (lf 15944596496403)) (node (lf 101717107957911) (lf 8265006121918684200988) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 8265105214304626065460) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1130537659237564472) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 123156241842252) (lf 1044936275599491120) (lf 7896026205551489900678)) (node (lf 1466539) (lf 86866653675550) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 16107044940) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 6051171644292049518604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3359055) (lf 17181081620) (lf 1351813)) (node (lf 1035923583015338118) (lf 864770298527350800) (lf 1062968272603676742) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 16107044904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 1130537656821645332) (lf 7986798631) (lf 7986798631))) (node (node (lf 43432789811215) (lf 3375485) (lf 16375513136) (lf 43432789811215)) (node (lf 11216124835161333678120) (lf 8265105198911463276568) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16107839632) (lf 100067235512366) (lf 16107839632) (lf 16107839632)) (node (lf 62129856913489) (lf 1062939682415673380) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626131) (lf 105564659540032) (lf 7305793448880598712356) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 8265096193911231774748) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 7896161326730020814902) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986815033) (lf 140750642962500) (lf 7986815033) (lf 7986815033))) (node (node (lf 14564139161) (lf 14362894422) (lf 1107999865461932080) (lf 14564139161)) (node (lf 12953559197) (lf 123155906297886) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 16845471756) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408159) (lf 17181016076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1171591) (lf 3408215) (lf 135249997512726) (lf 1171591)) (node (lf 1400875) (lf 123154966773776) (lf 1098997070293794896) (lf 1400875)) (node (lf 59928551710733) (lf 1008905284121002036) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584161865) (lf 138003206029334) (lf 7584161865) (lf 7584161865))) (node (node (lf 96217938911367) (lf 79170072240144) (lf 130855037943876) (lf 96217938911367)) (node (lf 64325255864357) (lf 85766739132444) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509879364) (lf 954858784151945262) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363537) (lf 1062940781927301158) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7822230220957683957892) (lf 107214061273134) (lf 1044926379994775590) (lf 7822230220957683957892)) (node (lf 3825639465) (lf 864785697058848798) (lf 3825639465) (lf 3825639465)) (node (lf 12765570287955020955674) (lf 1080969471202017344) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 17248813248) (lf 1130533262801600592) (lf 17248813248) (lf 17248813248))) (node (node (lf 990895282651873428) (lf 6715317483540607893520) (lf 140753998102576) (lf 990895282651873428)) (node (lf 12819292319) (lf 95662343831592) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1062934733606715404) (lf 843843) (lf 843843)) (node (lf 3457321) (lf 1108004264985149452) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10201727110) (lf 3514795) (lf 1108004265656238102) (lf 10201727110)) (node (lf 1062952877763674252) (lf 1080947480969150488) (lf 1108013066178445416) (lf 1062952877763674252)) (node (lf 52232104501263) (lf 11543347272) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040943819) (lf 16845930564) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023082331250700) (lf 85767007789084) (lf 134154378182736) (lf 1225023082331250700)) (node (lf 6936804533563976614036) (lf 6715398554930970476572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 8264961099116549947444) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 138004279394352) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 1008911876090257472) (lf 8560226090190170095654) (lf 100615985504407)) (node (lf 516157) (lf 810734799445983262) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 14227767368) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 1130534363923857512) (lf 3482023) (lf 3482023))) (node (node (lf 319523) (lf 783705503087001616) (lf 1098997068683182136) (lf 319523)) (node (lf 140750441922744) (lf 100060390408232) (lf 140750441922744) (lf 140750441922744)) (node (lf 8929278100447367282850) (lf 137998239137806) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 17181032462) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3440961) (lf 8560027918612425900046) (lf 90117)) (node (lf 1400995) (lf 1008885487810969616) (lf 9076897063737167347768) (lf 1400995)) (node (lf 680003) (lf 12214255656) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1130512367651176462) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3342691) (lf 11006246948) (lf 13624254603)) (node (lf 26941189349391) (lf 94568201175064) (lf 140753864687732) (lf 26941189349391)) (node (lf 1712209) (lf 11543363660) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 1769499) (lf 7584194637) (lf 7584194637))) (node (node (lf 114358941237388) (lf 1080949679992627228) (lf 15973679214) (lf 114358941237388)) (node (lf 9002857885867424645268) (lf 95667980976156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002017000365523092) (lf 8265006135112823734324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 138005219033136) (lf 958565) (lf 958565))) (node (node (lf 100615985488019) (lf 13086851144) (lf 1098997067475222566) (lf 100615985488019)) (node (lf 516123) (lf 98966650126366) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 16107044936) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 1071986464089030764) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3375433) (lf 8781587005880947834894) (lf 1597587)) (node (lf 56628003282983) (lf 95667175669776) (lf 8707908145663846449220) (lf 56628003282983)) (node (lf 1630279) (lf 622632) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1130494775867523092) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3482023) (lf 127554489745446) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 105563317338136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 1080987067414872160) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 1130494776941264932) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 107214463729704) (lf 747687701318516772) (lf 46731190542357)) (node (lf 101717107859607) (lf 963856087936204828) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 864791189114060854) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 936856485035114564) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261038683667218452) (lf 622659) (lf 1044942872669356080) (lf 1261038683667218452)) (node (lf 2056347) (lf 963857187447865374) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 16107044942) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 81373255860236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 9002947938064399990804) (lf 11074183301)) (node (lf 57727112241189) (lf 79170072281104) (lf 8707908146763358076998) (lf 57727112241189)) (node (lf 12101532530700077023300) (lf 954858790057574446) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257863) (lf 747682760361295894) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863536647) (lf 3506557) (lf 114361557975096) (lf 43433863536647)) (node (lf 92487031301390908245950482) (lf 6641539521041959993372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 8265006131814288850990) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 137999849750566) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117108525703317) (lf 11544059982) (lf 8560181053094384680996) (lf 117108525703317)) (node (lf 3825655861) (lf 94568603516958) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905638552) (lf 123157516910646) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 206715971502136) (lf 1044943975603830854) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1302683) (lf 16107724912) (lf 17181638704) (lf 1302683)) (node (lf 1564735) (lf 105564659515432) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 137998104920076) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195173) (lf 7305658327697637818380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 7305649325995941199894) (lf 11208351879)) (node (lf 11745452171) (lf 702645109585575960) (lf 9076843033735778336848) (lf 11745452171)) (node (lf 59928551661581) (lf 954863188104085558) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582820) (lf 1098963531296833558) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 783713206245908614) (lf 1080943082922860560) (lf 14497136710) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 783720903631814684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530437) (lf 8265096203806836424750) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837160) (lf 1130538757541249062) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 47832447000599) (lf 954870335466537012) (lf 7674674288259443916838) (lf 47832447000599)) (node (lf 3825541145) (lf 1008900885134966814) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 117660629778496) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1130538760359821392) (lf 3187075) (lf 3187075))) (node (node (lf 10551960965571011592206) (lf 85771570872336) (lf 9002893914660080746552) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 1080959575597105192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990885) (lf 1130538755796418572) (lf 1990885) (lf 1990885)) (node (lf 3244337) (lf 90169483231246) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 972868788506902542) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 864785696119324688) (lf 8707755023276515573828) (lf 10773348921001831055364)) (node (lf 1728707) (lf 1008911876090232872) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1130531059349127182) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3260777) (lf 114360215797796) (lf 1155085)) (node (lf 25841409253391) (lf 8264925054926368129048) (lf 9076870068527682142312) (lf 25841409253391)) (node (lf 44535523155985) (lf 131952938975308) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823917) (lf 16846225512) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570207763) (lf 107213927727134) (lf 129757942218856) (lf 5570207763)) (node (lf 65424633159703) (lf 7896017197248293535772) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1080962874132201524) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852433461) (lf 1130512370469748792) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532423) (lf 116553870278723) (lf 1153049059096592422) (lf 118208171532423)) (node (lf 1548459) (lf 864777995108745246) (lf 1548459) (lf 1548459)) (node (lf 6241755165) (lf 639052) (lf 6241755165) (lf 6241755165)) (node (lf 3162383) (lf 1130537662861443182) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3539273) (lf 90169885884436) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 8264952072126085890064) (lf 1153055658179723332) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1008922871206674472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 936833944576983060) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907479523466) (lf 3408249) (lf 12348489776) (lf 774704907479523466)) (node (lf 35737416622097) (lf 10201137176) (lf 35737416622097) (lf 35737416622097)) (node (lf 101553310987325458780586000) (lf 8264952088618760306734) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131957436268718) (lf 882795697320525860) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 46732801187861) (lf 123158389325864) (lf 8560036937906308562980) (lf 46732801187861)) (node (lf 135802505322663) (lf 1008892084881031196) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 105565330604086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 1130531062973005892) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101715094462613) (lf 639043) (lf 118760543928368) (lf 101715094462613)) (node (lf 4362575901) (lf 1008893184392675358) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 108861046964236) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543626759) (lf 3293523) (lf 91269531746326) (lf 1543626759)) (node (lf 31339370061861) (lf 1080943082922934288) (lf 1153052359779008582) (lf 31339370061861)) (node (lf 7181295691) (lf 11678351406) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 1130504671606538262) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590043142) (lf 702640711203520528) (lf 135252279214136) (lf 81605370723245044590043142)) (node (lf 12282388627) (lf 8264852999531353325596) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 95662746697774) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488242360368) (lf 891803996086911014) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 99516339626117) (lf 131952938975299) (lf 1108004266595762212) (lf 99516339626117)) (node (lf 31339772715033) (lf 86866250760222) (lf 31339772715033) (lf 31339772715033)) (node (lf 778333) (lf 12885491776) (lf 778333) (lf 778333)) (node (lf 208914994790460) (lf 1130534361642156102) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 33537050976269) (lf 6641512492847125954576) (lf 140753058463792) (lf 33537050976269)) (node (lf 4228309039) (lf 116559775957032) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942040) (lf 891797947766325260) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 140746883989516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 9076545764274534137878) (lf 13356032135)) (node (lf 130303739125925) (lf 8264852997332330070040) (lf 1153052360450097232) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 12215222326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16108036326) (lf 16845684774) (lf 16108036326) (lf 16108036326))) (node (node (lf 44531361898509) (lf 819738698689306648) (lf 134153707094086) (lf 44531361898509)) (node (lf 99517816152213) (lf 94568469594140) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 117659421818926) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011597586640) (lf 138001863180336) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 47830836371463) (lf 13087703092) (lf 1153022670817132582) (lf 47830836371463)) (node (lf 106115288703129) (lf 6715398556030482104350) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 5235114056) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 138004280311912) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 6641539514444890226704) (lf 9076689898154307928120) (lf 105014031999119)) (node (lf 1441187618913452080) (lf 98960878764072) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990887) (lf 1130485979371716622) (lf 1990887) (lf 1990887)) (node (lf 3391797) (lf 108861181181966) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 118756785651726) (lf 1597573)) (node (lf 125906229502117) (lf 954857688666898448) (lf 8707800059272789360708) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 5235081256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 1130537656418992142) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932933) (lf 3309933) (lf 130852890460196) (lf 42333143932933)) (node (lf 91277957943850287122169870) (lf 810731500642664472) (lf 1153052362329145452) (lf 91277957943850287122169870)) (node (lf 62128917192783) (lf 131952938975310) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307833233580) (lf 16846274670) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 12013723795) (lf 86866653634590) (lf 17181769832) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 100066027552796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12617996332616565440534) (lf 12080234548) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 134706416615604) (lf 1130531062167699512) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7895918115861830975622) (lf 5235114051) (lf 882806686598234160) (lf 7895918115861830975622)) (node (lf 1564843) (lf 8855301933377975222302) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 1080981565829988428) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 140754334679156) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 127553281785876) (lf 4630814725)) (node (lf 127005338427527) (lf 8264961079325340647440) (lf 9002947965552190685254) (lf 127005338427527)) (node (lf 117661100425350) (lf 14362001448) (lf 117661100425350) (lf 117661100425350)) (node (lf 7449927751) (lf 1130531059751780372) (lf 7449927751) (lf 7449927751))) (node (node (lf 17043571204107) (lf 3539321) (lf 1769520) (lf 17043571204107)) (node (lf 62126769446953) (lf 8265096191712208519192) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353681) (lf 7822239238048180518958) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946281) (lf 1130512369127571492) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 107214062059566) (lf 1098968476816900132) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 963856087936253980) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 12214435894) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805122822326) (lf 1130534361507938372) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12416393365) (lf 14227767363) (lf 1044949469739221040) (lf 12416393365)) (node (lf 499741) (lf 116558836432926) (lf 499741) (lf 499741)) (node (lf 1585320401457348688) (lf 698136016963354636) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 129751768203276) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764917767) (lf 3473749) (lf 114359276273686) (lf 4764917767)) (node (lf 10920940896786378440740) (lf 116557896908816) (lf 1044953874765250640) (lf 10920940896786378440740)) (node (lf 44535388921925) (lf 98967589863476) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 1130512368188047382) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 79169669586960) (lf 14497120324) (lf 96216999387271)) (node (lf 1482805) (lf 810733698323644444) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 963865983540887598) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 138003206160422) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7822122132367603810436) (lf 864786790262095907) (lf 828753594659766310) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 10603528222) (lf 35737953542169) (lf 35737953542169)) (node (lf 778323) (lf 1008911876090331200) (lf 778323) (lf 778323)) (node (lf 141303419248833) (lf 1044949473161969744) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 85837127663780156267462668) (lf 702640709391581200) (lf 140753461166128) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 1409064) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 138003205947404) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 1153030365653811212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 83572548485252) (lf 3440993) (lf 9002893895968383074326) (lf 83572548485252)) (node (lf 846771849111306380) (lf 864774695634141208) (lf 1062977069904658536) (lf 846771849111306380)) (node (lf 52232238784527) (lf 1008911881190768704) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040960235) (lf 12349300792) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023080250851340) (lf 107213927710748) (lf 127557308317776) (lf 1225023080250851340)) (node (lf 134702591025317) (lf 1080958479038808092) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771141) (lf 7084369478396991160372) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 138002668585008) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 13087719478) (lf 972886382303821862) (lf 100615582834835)) (node (lf 101717040857240) (lf 8264925058224903012382) (lf 101717040857240) (lf 101717040857240)) (node (lf 2056395) (lf 117653516173384) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 138005219836022) (lf 3350935) (lf 3350935))) (node (node (lf 999903581552459918) (lf 8264852992934283558928) (lf 9076734934150581715000) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 1080962874132037672) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 747682759824424974) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 130851414065166) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1153022669206519822) (lf 1597575)) (node (lf 1026919682161262724) (lf 6715398548333900709904) (lf 1062968272469459012) (lf 1026919682161262724)) (node (lf 125358554259650) (lf 589864) (lf 125358554259650) (lf 125358554259650)) (node (lf 15906676933) (lf 9932333076) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743115) (lf 3342703) (lf 11140464678) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 7822239225953552613400) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535388905489) (lf 14228488276) (lf 44535388905489) (lf 44535388905489)) (node (lf 61030076637231) (lf 16846340214) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 29139004465171) (lf 10603749406) (lf 17181818990) (lf 29139004465171)) (node (lf 135802102669491) (lf 105563585773596) (lf 135802102669491) (lf 135802102669491)) (node (lf 122610110881991) (lf 117659824472116) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986896983) (lf 1130538758749208632) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551422750854) (lf 123151745384515) (lf 1098979471933243440) (lf 7896026205551422750854)) (node (lf 1466523) (lf 1008893184392626206) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 14227767374) (lf 6510338127) (lf 6510338127)) (node (lf 3293461) (lf 7305550241306580729868) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3408207) (lf 7305649324896429572116) (lf 1613957)) (node (lf 1035927981061849222) (lf 7822284257551779889168) (lf 1071975471858434118) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 810743601981456430) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 140754333892628) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863553039) (lf 3391869) (lf 16509747248) (lf 43433863553039)) (node (lf 11216124826914795094032) (lf 117657945423896) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 131956429430928) (lf 864786791067549742) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856913457) (lf 1130533259848810532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670547) (lf 11544059976) (lf 972885282657959972) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 8265105201110486532124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 8265096208204882935862) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852597305) (lf 140754334285892) (lf 7852597305) (lf 7852597305))) (node (node (lf 972878684850667668) (lf 15033172003) (lf 127557845188656) (lf 972878684850667668)) (node (lf 12685058221) (lf 131951999451166) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490649) (lf 738675560435449868) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440927) (lf 738667307924226060) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1237127) (lf 3424599) (lf 17181098006) (lf 1237127)) (node (lf 10994736874783047434250) (lf 131951059927056) (lf 1108004269548552272) (lf 10994736874783047434250)) (node (lf 59928820162629) (lf 1080962878159061044) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161833) (lf 1044920335768289302) (lf 7584161833) (lf 7584161833))) (node (node (lf 6420178585566483398790) (lf 107212048023568) (lf 134153572876356) (lf 6420178585566483398790)) (node (lf 64325255864341) (lf 954848888546983964) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544200348022960848916) (lf 963865983540903982) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419347177) (lf 1130533259983028262) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957885309060) (lf 107214061289518) (lf 1098969576328527910) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 94568603811870) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 12885540928) (lf 1827037) (lf 1827037)) (node (lf 141303352131776) (lf 1130534362313244752) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 990895282651873420) (lf 7084252365015470014480) (lf 7305793459875714990136) (lf 990895282651873420)) (node (lf 12819226783) (lf 95662612267048) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 1071941932861472780) (lf 942147) (lf 942147)) (node (lf 3309867) (lf 140751985016844) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10201727108) (lf 3539297) (lf 1153052356557783062) (lf 10201727108)) (node (lf 8707709974640019669132) (lf 10200875032) (lf 140753059381352) (lf 8707709974640019669132)) (node (lf 61028197523471) (lf 11543363656) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 13288824902) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 107212853313564) (lf 135253889826896) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 7084333436405832597532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406084) (lf 100067638165556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 129752774836272) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 12885426211) (lf 8781587019075087368230) (lf 118208171548823)) (node (lf 499763) (lf 810734799580200990) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1008923970718318664) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 1099005862830047336) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 810727101253877776) (lf 1108004267937939512) (lf 352291)) (node (lf 140750441906360) (lf 100060793061416) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876069) (lf 1130504671069667342) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 738668407435853838) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3473729) (lf 9002749776382260445198) (lf 155653)) (node (lf 1466531) (lf 9664004112) (lf 1153055657374416952) (lf 1466531)) (node (lf 1614019) (lf 105558217064488) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1130517865209397262) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3359079) (lf 101166076067876) (lf 11476787339)) (node (lf 26941189316623) (lf 1008900884732313624) (lf 140753998905462) (lf 26941189316623)) (node (lf 44535523156041) (lf 116559775957068) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693645) (lf 1769627) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 10469531676) (lf 16376332404) (lf 1204243)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 105565196386356) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958549) (lf 17180262427) (lf 958549) (lf 958549))) (node (node (lf 118208171532435) (lf 10939383880) (lf 1108004266729979942) (lf 118208171532435)) (node (lf 11584834534455200006170) (lf 7084369466302363254814) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761941) (lf 117653516173388) (lf 761941) (lf 761941)) (node (lf 3195149) (lf 1130534364192292972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3408201) (lf 1044953870336065550) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 6715425569931664982032) (lf 9003056050843736145988) (lf 30239724199943)) (node (lf 47834058006599) (lf 123151745400872) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 137998641790996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3539313) (lf 130853024677926) (lf 95118293049477)) (node (lf 35737416622121) (lf 83568118792216) (lf 35737416622121) (lf 35737416622121)) (node (lf 53331750363153) (lf 15033794656) (lf 53331750363153) (lf 53331750363153)) (node (lf 131957436268774) (lf 90170355744804) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 46732801155093) (lf 4832165923) (lf 6789149506826970382372) (lf 46732801155093)) (node (lf 135802102669479) (lf 1080949679992668188) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 864791189248278582) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798700558169410289718) (lf 1130517868833275972) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 153935386189846) (lf 1597516) (lf 1098986069003108400) (lf 153935386189846)) (node (lf 9224227824150015983770) (lf 10603823134) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 117661971955796) (lf 15101321431) (lf 15101321431)) (node (lf 3424537) (lf 90169349013516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 1098997066267262996) (lf 13221666949)) (node (lf 31339370061863) (lf 1080943082922901520) (lf 9003056051943247773766) (lf 31339370061863)) (node (lf 1477224663142154308) (lf 963865989312331822) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3539325) (lf 14497022008) (lf 43433863667727)) (node (lf 12282405043) (lf 711654507863588892) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 8855301942174068244526) (lf 14430150867) (lf 14430150867)) (node (lf 62129454063665) (lf 1130504672680280102) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516071190661) (lf 13087637582) (lf 9076689887159191650340) (lf 99516071190661)) (node (lf 35737953558569) (lf 783713199668396062) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311374647448) (lf 131953610063926) (lf 119311374647448) (lf 119311374647448)) (node (lf 2056435) (lf 1130531063107223622) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 5756068777307456864272) (lf 1062977062656868400) (lf 1269907)) (node (lf 4362592311) (lf 11543314472) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 1130504670935449612) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227941) (lf 8707610877302113878028) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3440987) (lf 972867689532129302) (lf 13355835527)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 1153049061915164752) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 963870387358842934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957033582820) (lf 11007123492) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 783713206178758790) (lf 1080971122617221136) (lf 127556637229126) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 810742501396086812) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704738771155) (lf 8855392014166615818286) (lf 134704738771155) (lf 134704738771155)) (node (lf 1085498367919587536) (lf 140754334040102) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650327059) (lf 1008905279020490804) (lf 8560118003799113007142) (lf 30238650327059)) (node (lf 106115288719541) (lf 1080958479173025822) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 8855446067257749012544) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 140751448268880) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777399830) (lf 711647908646338576) (lf 1153029269094957112) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 11677319208) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 140747891376140) (lf 1876163) (lf 1876163)) (node (lf 3277107) (lf 91268994875406) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1153012773601722382) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 94567664254992) (lf 9002902928456405270596) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1080969471201902632) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1062934733740933134) (lf 7852564517) (lf 7852564517))) (node (node (lf 42332338626571) (lf 3178861) (lf 14496858148) (lf 42332338626571)) (node (lf 61026049810447) (lf 95667712540696) (lf 1153052362060709992) (lf 61026049810447)) (node (lf 53331750412361) (lf 1409100) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302051044) (lf 15838961772) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 10134659219) (lf 810734798842003486) (lf 130857453863016) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 12080185396) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706483601589) (lf 936849887965347896) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782210711) (lf 131952334995528) (lf 1153052357631524902) (lf 118209782210711)) (node (lf 1548443) (lf 7822284265248361283614) (lf 1548443) (lf 1548443)) (node (lf 761885) (lf 963886874261880908) (lf 761885) (lf 761885)) (node (lf 3244303) (lf 1130538762373087342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3244363) (lf 101165002326036) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 98965710602256) (lf 972891882009526342) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 14227767336) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1130517865612050452) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3424633) (lf 13153894448) (lf 774704907278172292)) (node (lf 62126769446959) (lf 10201169944) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901283135817486237712) (lf 98967723868206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131957436235950) (lf 1130511269615927332) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 83417800140907063963435012) (lf 1335336) (lf 9002758795676143108132) (lf 83417800140907063963435012)) (node (lf 135802505322647) (lf 1080949679992700956) (lf 135802505322647) (lf 135802505322647)) (node (lf 8191327264458147414166) (lf 100060658991158) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259766) (lf 1062957274601717828) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12416393367) (lf 1597518) (lf 1044943972181000240) (lf 12416393367)) (node (lf 532541) (lf 10603839518) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 123159664394326) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 114358605185036) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3375445) (lf 10066722838) (lf 2617368583)) (node (lf 57727649128485) (lf 9664299024) (lf 9076897071433748742214) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 819754099771097140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 882790749182656534) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 94567664214032) (lf 17181376568) (lf 87420906365067)) (node (lf 16308953267) (lf 86871887822876) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1080959575597318190) (lf 14430134419) (lf 14430134419)) (node (lf 13577312604388730732592) (lf 1130512369261789222) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108525670533) (lf 131954482970736) (lf 140751985213476) (lf 117108525670533)) (node (lf 3825655849) (lf 86866653413406) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 105558351380544) (lf 761939) (lf 761939)) (node (lf 208914994659388) (lf 1130538759688732742) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 51129237020685) (lf 684626313432203280) (lf 1071986461069115440) (lf 51129237020685)) (node (lf 4228309023) (lf 117659287601192) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942032) (lf 936833944040112140) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3162407) (lf 972885281047347212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10268844167) (lf 3318163) (lf 118757322522646) (lf 10268844167)) (node (lf 130303739125901) (lf 86871619387416) (lf 9076897076931306881104) (lf 130303739125901)) (node (lf 44535523139599) (lf 105564659613760) (lf 44535523139599) (lf 44535523139599)) (node (lf 16108036324) (lf 393243) (lf 16108036324) (lf 16108036324))) (node (node (lf 44533509398543) (lf 83567716098072) (lf 135253218738246) (lf 44533509398543)) (node (lf 103916265447589) (lf 94568469610524) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237829) (lf 8855446057362144362542) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986913395) (lf 108862053597232) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 954863182198366262) (lf 972885282792177702) (lf 47832447049751)) (node (lf 864792845495992472) (lf 7084333437505344225310) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 116553870311496) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 138004548747372) (lf 3293443) (lf 3293443))) (node (node (lf 855771350710796430) (lf 7084261372214724771856) (lf 1153030368606601272) (lf 855771350710796430)) (node (lf 141300197744825) (lf 98961147199528) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 10403037198) (lf 1892547) (lf 1892547)) (node (lf 3424565) (lf 114358739402766) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1071934784022118414) (lf 1138823)) (node (lf 810742502000967812) (lf 1008900884195442704) (lf 9002947964452679057476) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 117653516124200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1130538755930636302) (lf 15638241477) (lf 15638241477))) (node (node (lf 81000833945388945089052676) (lf 3244399) (lf 134151425392676) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 8264952076524132401176) (lf 1153055660864077932) (lf 96218744414351)) (node (lf 53331750412305) (lf 1409102) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957302001836) (lf 16846323828) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 7748434236364146507923) (lf 107212987547678) (lf 135255768875116) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 864776895597117468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 8265096207105371308084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 134706416484532) (lf 1130533261190987832) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7896026205551489900690) (lf 13086867532) (lf 936849882931986480) (lf 7896026205551489900690)) (node (lf 1564827) (lf 105563719991326) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 14362001484) (lf 123160135106716) (lf 123160135106716)) (node (lf 3457297) (lf 140754334695542) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1155205) (lf 3457357) (lf 134150351650836) (lf 1155205)) (node (lf 819750800901554310) (lf 100065222246416) (lf 9076734941847163109446) (lf 819750800901554310)) (node (lf 126457193447558) (lf 1080987063388209192) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449927719) (lf 1130534358286712852) (lf 7449927719) (lf 7449927719))) (node (node (lf 25839664226311) (lf 3187075) (lf 15570108464) (lf 25839664226311)) (node (lf 62125695639569) (lf 8855392002071987912728) (lf 62125695639569) (lf 62125695639569)) (node (lf 16107962577) (lf 7896026214343152943150) (lf 16107962577) (lf 16107962577)) (node (lf 62129856946257) (lf 138003206144036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 98967590559796) (lf 7305739405685070168100) (lf 99516071190675)) (node (lf 9076653869361651925142) (lf 1008892084881047580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 963870381587415094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913385) (lf 1130537660042870852) (lf 7986913385) (lf 7986913385))) (node (node (lf 14563877013) (lf 14362001443) (lf 1062963868517138480) (lf 14563877013)) (node (lf 12953559221) (lf 8265105202209998159902) (lf 12953559221) (lf 12953559221)) (node (lf 193520556818512) (lf 698139315498287116) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522845) (lf 134149814779916) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3539285) (lf 14496743446) (lf 4765048839)) (node (lf 10920940896786848227366) (lf 117657408552976) (lf 1062968273274765392) (lf 10920940896786848227366)) (node (lf 59928551710789) (lf 954862088592457780) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 936833944711200790) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 79169938022416) (lf 127556503011396) (lf 96217938927759)) (node (lf 64324987412501) (lf 819740897712603164) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 1008901980485681198) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419363561) (lf 1044926383417786406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957885309074) (lf 95668450951214) (lf 936839987327270950) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 783720903766032414) (lf 4362543157) (lf 4362543157)) (node (lf 778315) (lf 12885524544) (lf 778315) (lf 778315)) (node (lf 17248944352) (lf 1130531063778312272) (lf 17248944352) (lf 17248944352))) (node (node (lf 846763051944411276) (lf 6420169578360718196752) (lf 1108019656671526960) (lf 846763051944411276)) (node (lf 12953575583) (lf 819750793317302312) (lf 12953575583) (lf 12953575583)) (node (lf 827459) (lf 1044920335097200652) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 972891878117212172) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9664774276) (lf 3473761) (lf 9076734915458884042774) (lf 9664774276)) (node (lf 1062952877763674276) (lf 83567715876888) (lf 1071984269159415912) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 1080969475228827712) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726091) (lf 13153894427) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605750796) (lf 878297595318222876) (lf 129756331606096) (lf 10035389090457605750796)) (node (lf 134702859460757) (lf 11544002588) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307415701) (lf 819754093462863924) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 16846094384) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 105558217089088) (lf 9076689888258703278118) (lf 118207768879251)) (node (lf 105565532897432) (lf 95668115193886) (lf 105565532897432) (lf 105565532897432)) (node (lf 1663131) (lf 131948912164936) (lf 1663131) (lf 1663131)) (node (lf 3416479) (lf 1062977065811017832) (lf 3416479) (lf 3416479))) (node (node (lf 8191210140077751713934) (lf 86871082516496) (lf 1153035866164822072) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 12080021544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 1130494775464869902) (lf 1925283) (lf 1925283)) (node (lf 3522871) (lf 134149948997646) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 972885281181564942) (lf 1204363)) (node (lf 1368103) (lf 7084333429808762830864) (lf 1098997069488488516) (lf 1368103)) (node (lf 116561454579844) (lf 5235114024) (lf 116561454579844) (lf 116561454579844)) (node (lf 15906676901) (lf 738675560972320788) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 3375473) (lf 107763280150566) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 8264961083723387158552) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192781) (lf 1008923975818674262) (lf 62128917192781) (lf 62128917192781)) (node (lf 61029808201775) (lf 2097307) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 46731190509587) (lf 13087522846) (lf 135256305746036) (lf 46731190509587)) (node (lf 105015777091751) (lf 85767007830044) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804653084887) (lf 123157382692916) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986896951) (lf 140754334187576) (lf 7986896951) (lf 7986896951))) (node (node (lf 1253401) (lf 123158389325900) (lf 140749836845104) (lf 1253401)) (node (lf 2056371) (lf 10603790366) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 1008923970718318670) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 972855594232954892) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 1044916484390125588) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8265006115321614434320) (lf 1098997069622706246) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 864786797510000686) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118569510) (lf 10403102742) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 25840603750411) (lf 3416479) (lf 2097200) (lf 25840603750411)) (node (lf 11216124835161333678096) (lf 123155503644696) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131956429430928) (lf 864786791201767470) (lf 131956429430928) (lf 131956429430928)) (node (lf 62129856716849) (lf 1130534359360454692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 13087637576) (lf 8560172045895129923620) (lf 117110136283283)) (node (lf 1515577) (lf 117658213859356) (lf 1515577) (lf 1515577)) (node (lf 123709622493337) (lf 116560447045686) (lf 123709622493337) (lf 123709622493337)) (node (lf 1693418338862825528) (lf 936857584546742342) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 237595) (lf 15033172035) (lf 130856380121136) (lf 237595)) (node (lf 12685058205) (lf 95669054717992) (lf 12685058205) (lf 12685058205)) (node (lf 141302345490641) (lf 747682759690207244) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473695) (lf 7305649320498383061004) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1368199) (lf 3473751) (lf 6125057705276382412822) (lf 1368199)) (node (lf 11745468587) (lf 5829873772398985314328) (lf 8707908152260916215888) (lf 11745468587)) (node (lf 44535388872717) (lf 12081004596) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1130531059885998102) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 711647915559436422) (lf 954842291477438480) (lf 135253084520516) (lf 711647915559436422)) (node (lf 64324987297813) (lf 1008892084880736284) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879316) (lf 1008901980485697582) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 1071947981182058534) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 11677319203) (lf 140748628820006) (lf 1237015)) (node (lf 35737953443865) (lf 94568603828254) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 8265096213702441074752) (lf 1810643) (lf 1810643)) (node (lf 141303352131776) (lf 1098992668690514000) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 8117414155484147122316) (lf 702640711539064848) (lf 7674728341350577111096) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 95662746484776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 1130534357749841932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359023) (lf 1153049057351761932) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006739467) (lf 3162467) (lf 9076897045045469675542) (lf 1006739467)) (node (lf 1062952877763625100) (lf 783720903363379224) (lf 140753327816812) (lf 1062952877763625100)) (node (lf 100949364644900102929465414) (lf 123156845822024) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941613) (lf 16845946950) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 85767142006812) (lf 17181573200) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 783712101901647900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8117540287063797563540) (lf 864790089602433076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 138004547862576) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 12885450816) (lf 9076734924254977064998) (lf 100615582834823)) (node (lf 499755) (lf 7822230222052832739358) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 14362001480) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 1130537662458789992) (lf 3547567) (lf 3547567))) (node (node (lf 417827) (lf 819734300642836496) (lf 140751985377336) (lf 417827)) (node (lf 565315) (lf 963870381587218472) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 882790748645785614) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 6789140487533087719438) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 9076536752677232869390) (lf 90119)) (node (lf 1351717) (lf 783720902826508304) (lf 1153056756886061112) (lf 1351717)) (node (lf 1630403) (lf 105558351282216) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 138003205963790) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3178857) (lf 107763145932836) (lf 13624270987)) (node (lf 61026184060967) (lf 11543969816) (lf 8781713156148537688168) (lf 61026184060967)) (node (lf 53331750412365) (lf 117659287601228) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 2056408) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 13087506460) (lf 16510550134) (lf 1543675923)) (node (lf 31339772698647) (lf 810733699665920028) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 98961281581108) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 17181925424) (lf 958517) (lf 958517))) (node (node (lf 118209782145171) (lf 5235081283) (lf 140751985229862) (lf 118209782145171)) (node (lf 1564861) (lf 8264961087021922041886) (lf 1564861) (lf 1564861)) (node (lf 6241820701) (lf 123151745400908) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 1130537662727225452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3424585) (lf 1071975468100337678) (lf 1089541)) (node (lf 56628540203047) (lf 7084360451406527102992) (lf 1153052359644790852) (lf 56628540203047)) (node (lf 56630687948871) (lf 131948912164904) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1130504671472320532) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3252619) (lf 135251071254566) (lf 702640716170477700)) (node (lf 26941189333009) (lf 954846689523990552) (lf 26941189333009) (lf 26941189333009)) (node (lf 62127843385361) (lf 16107536496) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796782) (lf 137999715532836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004465157) (lf 13086818344) (lf 7305658340891777351716) (lf 29139004465157)) (node (lf 135802102669463) (lf 10469572636) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7822284278442500816950) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 138003206406212) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 153935386189844) (lf 123151745400899) (lf 140750642249776) (lf 153935386189844)) (node (lf 1548349) (lf 954849988058923038) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 123159530176596) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 9395634188) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221798021) (lf 3195219) (lf 1153055654958497812) (lf 13221798021)) (node (lf 57727649128487) (lf 9664266256) (lf 9076843028238220197958) (lf 57727649128487)) (node (lf 1477237857751474244) (lf 1008901985586118702) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 16577847527) (lf 85222217875478) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 3383707) (lf 127555697705016) (lf 81604190059559036492267526)) (node (lf 12148170899) (lf 711654508266242076) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 105564793733166) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992464) (lf 882796796832153638) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117108257235077) (lf 116559775957059) (lf 1044953871812460580) (lf 117108257235077)) (node (lf 35737953558553) (lf 819741997224230942) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687640) (lf 105558217130048) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056427) (lf 1062958374113345606) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 684626310882066448) (lf 1071984262045827120) (lf 1269899)) (node (lf 4362592303) (lf 11543347240) (lf 4362592303) (lf 4362592303)) (node (lf 9445746397716005191888) (lf 882790748511567884) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3260709) (lf 1153012773467504652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3473755) (lf 8560027923010472411158) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 85772107743256) (lf 8781713142954398154832) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 1008906383632629814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033582820) (lf 16845668388) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1187857) (lf 9664225296) (lf 129755660517446) (lf 1187857)) (node (lf 101716973740197) (lf 864785696924631068) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 116559910174766) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837136) (lf 138001057775664) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 47830836371475) (lf 1008913530995081268) (lf 9002839861568947552294) (lf 47830836371475)) (node (lf 101717107974297) (lf 11544018974) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827019) (lf 123158187999296) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 140754334384208) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399822) (lf 774706006990241808) (lf 7674737348549831868472) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 819754091852234792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876131) (lf 140754333827084) (lf 1876131) (lf 1876131)) (node (lf 3309875) (lf 9529851918) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 828740400520232974) (lf 1138821)) (node (lf 10773348927598900822020) (lf 94567664287760) (lf 9076689904751377694788) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 12885426216) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1071941932995690510) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 3195245) (lf 127554355527716) (lf 42333143932939)) (node (lf 34637770711055) (lf 6715425574329711493144) (lf 1153055660595642472) (lf 34637770711055)) (node (lf 62127843434569) (lf 117659287601230) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152620) (lf 16846258284) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 86866250981406) (lf 134155988795496) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 98966515908636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 963869282075770932) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 1130517868027969592) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782145159) (lf 589891) (lf 9076897053841562697766) (lf 118209782145159)) (node (lf 2056381) (lf 7896071241543333707806) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 14227767372) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 140754334629998) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 108861583835156) (lf 2483200005)) (node (lf 100617059360903) (lf 819734301850910736) (lf 8707800060372300988486) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 1008923970718318632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 138003206012948) (lf 7047274535) (lf 7047274535))) (node (node (lf 774704907479523460) (lf 3449251) (lf 13288128560) (lf 774704907479523460)) (node (lf 62125695688721) (lf 963853888912998424) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461298454544) (lf 7084369475098456277038) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 131407344877742) (lf 891802890870751259) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 83418980840614172431630340) (lf 1597480) (lf 828752495148138532) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 10469605404) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 100060793208886) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928128694) (lf 1130533261996294212) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 14563877015) (lf 1008922871206674499) (lf 140750776483888) (lf 14563877015)) (node (lf 4094074909) (lf 7896161313535881281566) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 131955757547606) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440925) (lf 14496661516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764852231) (lf 3391829) (lf 107762206408726) (lf 4764852231)) (node (lf 57728185999397) (lf 9664315408) (lf 1153055658313941062) (lf 57728185999397)) (node (lf 15772246155) (lf 864790096044884020) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 1130511268676403222) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 107213927612432) (lf 108864805060676) (lf 96216999387275)) (node (lf 16308920467) (lf 94568469299228) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 11677532206) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 936839992360697894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136348821) (lf 1409091) (lf 9003056033251550101540) (lf 117110136348821)) (node (lf 3825655833) (lf 1008893184392364062) (lf 3825655833) (lf 3825655833)) (node (lf 761931) (lf 954868679756578880) (lf 761931) (lf 761931)) (node (lf 208914457788476) (lf 140754334302278) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 10478164998020038606868) (lf 83572547584016) (lf 140753326932016) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 123156845821992) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564909264) (lf 1130517865075179532) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3211559) (lf 8707745985290935238668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10268844165) (lf 3375457) (lf 7231952421693516349462) (lf 10268844165)) (node (lf 130304812884133) (lf 94568200863768) (lf 1153055658985029712) (lf 130304812884133)) (node (lf 61028331806791) (lf 105564659630144) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 1269808) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 10201096216) (lf 17181491270) (lf 44533509398541)) (node (lf 103916265447573) (lf 954857689472204828) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007239381) (lf 123156980039726) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679251) (lf 138001997414448) (lf 7852679251) (lf 7852679251))) (node (node (lf 84023517546404981246148614) (lf 12214255651) (lf 9002893904764476096550) (lf 84023517546404981246148614)) (node (lf 105565532897460) (lf 783713201815928862) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 131948912148552) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 138004682965102) (lf 3318163) (lf 3318163))) (node (node (lf 999886538786652302) (lf 711647910793822224) (lf 8560226100085774745656) (lf 999886538786652302)) (node (lf 141300197728441) (lf 954862082686615592) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 16845488142) (lf 1892515) (lf 1892515)) (node (lf 3506485) (lf 14496677902) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 140747018207246) (lf 1204359)) (node (lf 1026919682631049378) (lf 1080958478233501712) (lf 9076734940747651481668) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 123151745351720) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 140754333843470) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 135250937036836) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 98966247473176) (lf 9076897093423981297774) (lf 131403384938639)) (node (lf 53331750395977) (lf 963886880033259604) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 16509747227) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 954849988058832926) (lf 17181802604) (lf 1220629)) (node (lf 101717107957927) (lf 7896071240443822080028) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748167) (lf 116560312827956) (lf 119311441748167) (lf 119311441748167)) (node (lf 134705476960436) (lf 1130534360702631992) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 7896026202252887867526) (lf 116553870311491) (lf 118759604289584) (lf 7896026202252887867526)) (node (lf 2056383) (lf 86866519457822) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 15033172044) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 78074720927756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3490125) (lf 135249863294996) (lf 1220741)) (node (lf 1035927981531652258) (lf 864770298124697616) (lf 1044953874094161990) (lf 1035927981531652258)) (node (lf 1035945575395639430) (lf 15033172008) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1098963531162615828) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 3219847) (lf 15972810800) (lf 25840603766799)) (node (lf 62126769446929) (lf 116558433779736) (lf 62126769446929) (lf 62126769446929)) (node (lf 15034097808) (lf 8264961095818015064110) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946225) (lf 1044925283906158628) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117108257235091) (lf 98967589773364) (lf 8560118002699601379364) (lf 117108257235091)) (node (lf 9076626847213796245654) (lf 10469621788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 12214452278) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986913337) (lf 1130538759554515012) (lf 7986913337) (lf 7986913337))) (node (node (lf 119309428007061) (lf 14362001475) (lf 1071971067906097200) (lf 119309428007061)) (node (lf 12953559213) (lf 117658348077086) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802128) (lf 10403020812) (lf 193520556802128) (lf 193520556802128)) (node (lf 3359007) (lf 135249326424076) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9666409167489918418951) (lf 3359063) (lf 127553416003606) (lf 9666409167489918418951)) (node (lf 10920940896786848227364) (lf 8855446040869469945872) (lf 1071975472529522768) (lf 10920940896786848227364)) (node (lf 42336231399437) (lf 963869287847215156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274537) (lf 1130517865746268182) (lf 7047274537) (lf 7047274537))) (node (node (lf 96217938911371) (lf 107212048007184) (lf 129755526299716) (lf 96217938911371)) (node (lf 31339638464533) (lf 864776894657396764) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 11677564974) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192074449) (lf 1130531060959739942) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230218758660702340) (lf 95662344003630) (lf 118758396264486) (lf 7822230218758660702340)) (node (lf 31339638497305) (lf 810742501530304542) (lf 31339638497305) (lf 31339638497305)) (node (lf 680011) (lf 963875879145553984) (lf 680011) (lf 680011)) (node (lf 17248944320) (lf 1062963871671484496) (lf 17248944320) (lf 17248944320))) (node (node (lf 990878240020267148) (lf 6641530507245635469328) (lf 140753863868464) (lf 990878240020267148)) (node (lf 12819292335) (lf 864786790262095912) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 1130531059214909452) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 1062968268711362572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10201645188) (lf 3490145) (lf 1044953870872936470) (lf 10201645188)) (node (lf 1062944631225090188) (lf 1008889885857480728) (lf 1099005866923688040) (lf 1062944631225090188)) (node (lf 43435743043599) (lf 12886310976) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 13154607172) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023082331250702) (lf 85766739353628) (lf 130855843250256) (lf 1225023082331250702)) (node (lf 134702322458773) (lf 6641611578635998052380) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 7896026217641687826484) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 127553751547952) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 107215269232704) (lf 972891879862042662) (lf 87421443301511)) (node (lf 105565532881048) (lf 810734799177547806) (lf 105565532881048) (lf 105565532881048)) (node (lf 9224371956932425629850) (lf 639048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3449251) (lf 1130533264412213352) (lf 3449251) (lf 3449251))) (node (node (lf 303139) (lf 94567663992848) (lf 1044953873154637880) (lf 303139)) (node (lf 140750441922748) (lf 864791188308672552) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 85221681004558) (lf 1990851) (lf 1990851)) (node (lf 3359035) (lf 135249460641806) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 972886380693209102) (lf 1335435)) (node (lf 30239724216359) (lf 783705504831881232) (lf 1108004268743245892) (lf 30239724216359)) (node (lf 125357547602052) (lf 123151745384488) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443547845) (lf 1130493676355878932) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 3408241) (lf 114360350015526) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 100065759117336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395921) (lf 1080981569856733270) (lf 53331750395921) (lf 53331750395921)) (node (lf 110620845065368920025317422) (lf 2097403) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 15944596496389) (lf 11544059944) (lf 17181868148) (lf 15944596496389)) (node (lf 105015777091735) (lf 85767142047772) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110881943) (lf 131953475846196) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798679) (lf 891820488761327684) (lf 7986798679) (lf 7986798679))) (node (node (lf 31337759301653) (lf 131948912148547) (lf 936856480001851440) (lf 31337759301653)) (node (lf 1400987) (lf 86866653708318) (lf 1400987) (lf 1400987)) (node (lf 6376054863) (lf 14362001486) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 8707502790911056789516) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 1098959680723877908) (lf 11074117765)) (node (lf 26940786663461) (lf 8855301925681393827856) (lf 1108004268877463622) (lf 26940786663461)) (node (lf 57729796874311) (lf 95669054963758) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 16845553686) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789794827) (lf 3441021) (lf 107764488110136) (lf 43432789794827)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7822284274044454305838) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 1130537657895387172) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86321931657349) (lf 11544059980) (lf 9002893903664964468772) (lf 86321931657349)) (node (lf 35737953558581) (lf 123155772080156) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687700) (lf 8265105215404137693238) (lf 123159866687700) (lf 123159866687700)) (node (lf 206716105818168) (lf 1130517868967493702) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 253979) (lf 15033983072) (lf 134154915053616) (lf 253979)) (node (lf 12684992669) (lf 98967589650472) (lf 12684992669) (lf 12684992669)) (node (lf 123709890961617) (lf 1130494775330652172) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522847) (lf 8707601870102859120652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1630343) (lf 3490135) (lf 738672805482364950) (lf 1630343)) (node (lf 11611234443) (lf 702645107438092312) (lf 8781695128555888640080) (lf 11611234443)) (node (lf 59928820162573) (lf 864791195556511798) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047028777) (lf 1071941933532561430) (lf 7047028777) (lf 7047028777))) (node (node (lf 783705509597364358) (lf 1008885487811190800) (lf 17181474884) (lf 783705509597364358)) (node (lf 93089501971846011145191444) (lf 1080949679992406044) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726246480931749908) (lf 1080959575597367342) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419347153) (lf 1130534359494672422) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 30238650343447) (lf 11677491246) (lf 7231952430489609371686) (lf 30238650343447)) (node (lf 4362543145) (lf 954857689606422558) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 116561118134336) (lf 1810635) (lf 1810635)) (node (lf 141303352131776) (lf 1130537660848177232) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1302559) (lf 702640711941718032) (lf 8560172056890246201400) (lf 1302559)) (node (lf 1581121) (lf 963865983540641832) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1098963530625744908) (lf 1892581) (lf 1892581)) (node (lf 3178801) (lf 1153051256375050252) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597722763) (lf 3260771) (lf 1153056754604359702) (lf 9597722763)) (node (lf 1433647) (lf 810742501127651352) (lf 1108016364713328750) (lf 1433647)) (node (lf 100948774286038799349235726) (lf 131952938975304) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584194667) (lf 13959913552) (lf 7584194667) (lf 7584194667))) (node (node (lf 14026940559) (lf 954848888547205148) (lf 15571026024) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 7895990175650529263644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 7822284277342989189172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 138004682096688) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 13087801408) (lf 1044953871946678310) (lf 118207768879239)) (node (lf 499739) (lf 7896017198347805163550) (lf 499739) (lf 499739)) (node (lf 794717) (lf 1080987063388209224) (lf 794717) (lf 794717)) (node (lf 3383707) (lf 1130538761970434152) (lf 3383707) (lf 3383707))) (node (node (lf 1351843) (lf 864770297587630096) (lf 1153049060304551992) (lf 1351843)) (node (lf 581699) (lf 1008906378532012072) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1130511268139532302) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 7231862345302922264590) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p36266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16942e4532580d64c92a00c17b0b5214ba9ffc1430b2613fa9fec52108614fee30a866283330eb462741958332005c0ca53f986a24fca9fbc1ff007e08529fac3c90b3a4dda9f9c36306be2a4238bd031218a067c82a4715821a054234ac7170bc61c52348c6950bc21a429f8c7570b9d4fbe2758576a7db1bcc38953eb8de6187c38941f3871a0e1c2d381f2a7d30c8418d83a4847b0f641ed823ca7cf0f5c19853e5821a064a9f1c5df0bc21a9a9f0c831117a20ea105c1f70056082a9efc14f05f94f7603f80dea7af01fc06d473380fe02a2397c72f0bd61cca8dad1b5236e1acc8d9413b82764f5a9edc64f047917461e993388b9f17442ad85ce8fe722bc3f953d98e462a7a9ebc59307d54f56396872b065e14b29e9c3270a59076e0e081daa7a301fc05353cf838e070405344c7898e1bf29e6c07f01b94dce9b991baa797080c12f80249ebb1cd47ae53c98c7e1a929e3c3d307e14f1600c85f8a78718ec215c3ff085547ee940873b23f54f0632486a4a77f0ffc02a842ca77b0b141d251f78e6e47da9ddc2010c9617e29dcc10300f14ede325805d047128a6383870514511f8e45387e2a76b198411493b38d56221a3efc8b50fbd4ec640c883ea75f1cd474a53ad802e007406e53ab8e6a3d8a9d4c25d05314e9e78c82d71c714e9609587051c714e8e26c93a1917e21464578850a73f101401d8420a73b1cd487c539b8bf21d1437b857691770f1c1f1477591761dd4554c8710b6129e653c865f15514e661d583e4915b22fc39f87778eee22b29cbc57f0e91104e1fe8412903322d440c50a3a72e4e64851823f211d4e66126824721014e5e84190b50486426a9cac1f704154e4e02d8072a723271c1b089fea71f14d42a2538d87621d2a9c2c74527094e2e1fe86010882104a9c4c7870f894e1e12e83a4a70b1bd42bb538385ae180c017820ca703097404280da9f2f3e5c07780e91fd93e5e7cb80ed1f5902be224857d08cd02ae055800f015d22761ec889ca6ef4ddc2d8537f837e0f340af81e4a6fb06fc1e780c503cd4da61e39368a6f70eb42bf859926f316cc9bbc3e7256721dc43c880683e3070c0f843fb8af616b20adc5890d064aca0aac515012b4c7c3dd400982aa00440ad40058012001422e809487f307fc01c862105e6086a03dc3fb070e0fe203cc07b001a01e23b3c04508391d9600587670ec919e633c8450a6eb020c054443980d210e23d2c8af0f4910e620385290c9a10e29b9d1970e72470220dc61508354dc6100832304751e6e301820a8edf1dbc3cd535d865e4d729b7c2cd07494db62038643086d4dae1628332a6d30eb41f35367821a065a219c40708654d9620281ff008e00929b1c61b08354d8612e82729c1f38447078576a6bf188c023841e902b21b440a47c3916e1f0a9aec6f30e6110ce2918432a6b7190c9aa5359821e0e923e5c5210e611dce3b987ca8113071c0445321810e03723dbd3210f6d4d5e2038432a6ab101c21a53478ca20a6a3dfc407268d1df63df85b30efa21ea9a9c38b053d4d462ce85a319214cfe99f87b6a69f11fc9a6c7790f794d2e33986a4a69311fc99588b8a68f194421a53458c9e08ea9a1c20104791ece2c887b2a6830efc0ec483990724cfe463886ea67b053409d8024a67704dc0a38024a673097414f41d98b26076299bc40708714cd699185b2a667101c3288438a6630804328823ca65f0ee41fb532d898a140a3c3c8a70f0d4c760e0931ca657231c41c5329825e204e4098799912e1e62448c8a711214c9e3798710901f22dc40753258ca208ea42bc8c710ad20f63d688708ef31de441e5323a55e21c2990c8c71171217e43c885ea63f1ddc42d531d8772076a98dc81510da1f2298cc3b725d54c5e3f688af0f5d4c5640788b711114c4e0e181c701b94c4660d865b238d4c3e38383b10e994c363f688af117d4c2e12e829aa613184c38993078bd6198a982c5df0e5919b687f873b218919ae33585df0cd94c0e2f585f10d494c062ef85e10d490b8615f82e0a5ff1dec46152fd811619f497552fb8c8e1cb297cc65b18354bde31f866a91431de445052f5a55e4b8a979c3b707e14b8e1d792e2a5e30dac95352ef86760e6415152ed840608141d252eb84ba09e2974c73721891b2e32d86caa5cf1cd487f52e580b201d400780dca5c71634383874ca5c34b1c1f252df90021eb645e87aca5bb4b1c1f152db81b207ca96cc8010fd722f43f552d78812102c2bb52d585820b8a969c4c109b94ac695886cca5a3045c37f84fea59f0b14966c25d07760e92965c1bd0b1a073a964c11703414b1e9578800a58b0ef4961c14107d527be52180c513dd1dfe3bf88570a294b061dd8278a57f076c0eb83bd02ad4af61608310a57716343a6489d838605e40f8487d8c26198a404c61f08411ab63e086ab916a1f32071c6ab0bd21ab2070c0e1002a038a3eec77d10111d8e3b1887d0bb90a4e149889d118e1f7295cc10d00494ade0e181f2a56b131427f52b38d921d3c958c89f255f22f445d52ad8ffe4aae46387b6a553022c13c52a7876a0fc2952c3bb04e91ece1df81da8ef71dec3d952a381ea4a863d688bd0f254a7e2cd85b283b307040a181d887d707040ec43e987d60de41f4529d837a16041d581cea53706fc2ce83c903c916de15686990d9516d62db854b0b69) (ReplayFast.packedGroup 6 0x10fc8005465a00611047ff44af8c5a1b1421593b1095d517ea07908ca8a35074a135409848a420a9fcc45d27154f569ab913aa27b10fc21d913ca76b3f8c844908121064b6e02792bf8c760a14451c8a3278547de30d841ea277423c21f9088a26322dc335512b8daa19aa891c0990049231ea4c863b050a228a45ed30328f122de3a9807a916b0f64457c5a7256d22a62c883bd03b5229e2c881d6914720843eb8228912f225c89882452255225e12482512245221632582389107450421d913a91031e64005487f8c9e4f52065c04d019521e6026940890ef070495f486d8c5e4ed2435c5fd28c919b6336910490d31adca2f486780aa5142432c3df27f1218e39a91f68f3707dc3cd40af890e02ba0e7c1bd039d07860df81e083cf06fc0f3420983ee0822107c1f7041d08360fb820c83a306f40e841d3837a074a208c3fd0821105e1fe841683d306fc0f441e5837e07920f1c1bf03c508b60fc822c885b0ffc216422983f208a2405c3db25b510a61ff8428885f0ffc21740579016015a3fac80b0fe91ed640587b48f53202c3d447fb90f21fea41bc87910ed1ff643c88368f4f21e43d347718ffa1dc23c7c7fd0f1d1f9643687e48edb21b43b6481f90da207a3c4c86d0f1120d645188349053228c41447d991461f623cac8a30f29209e45788268fdb22bc3f647f9917a1fe23c0c8bd0f0120c645e88308c7b231c31e482d918e20b23f8c8c70fe11f6e44b87da8ed7225c3b54861912e22a2226c8a70899210e4538842898722dc2614785916e1e123f3c8b50fcd1d8645a87608c7b221431e45dd91061772425c8810bb9212643f85dc8ab321ac2ac484790ca1562422c8670ab120b643085588ff721a42ac47f990c61562261c84709851f9e42284c28fcb212c26147db9092130a226c82d08990e163fd83848f031fe41c242c38fce0b0a3b5c7e50585096e3ed825a80af1e0402b400b8ed6002a3b4c76900151d863b0800a8edb1db400547718ee2002aa4cc63b00aa11c4215544983825122a29c04f28a5500e29b9402a92f06e403c542780aa509a19cc40706710c0e2038302847b080411e53b784024eda263c745098d5256304820aa78701549e14679881219e29bec5a326f94e0e12793828ecf10143b3443387a64bca034c06908654d8e20293628837101420d47b383821eca08ac1c502291bf63a286fc84cf080c1334239840208e211bc201046d1146204845083ab07040ea41d78382075a0eec1c103b9086e0ff821a842f07fc10b421983fe086211ac20104691076202841c85a3081416844d18816134210ac1ff042907be0e181ee83eb070c0fa41ed838607b295dc3b32575107e202841e865f019c197533180d64cc29afc40526bd524e262852aa92305c4012548f819a009213ec59302ad09de13b838b04f952162ac8385290a21a29dac2472769523602f948b8c924d529f7c40727dd522630d82eea90f169c2a352cf87ae4b3aa42c8790ff5520e1698156a90301749b347d78ffa1f5aa32c25128c951fe2ae852aa8fb0c5c1d2547b8c8e147c97d54798c8e1caa9dac1f9050e1aec9da5477a7661982a3ac03b281d51ce04380de90b7156442d8514a7fb01c49a2c00f01bd0cbe100832f26894d9e1009366a7df19349fe484f917a213a999c06b26650446088857689f313e49f7441587fa1052115c1f904554f6e0338201065e4f6aa38c619264d50660fc941890b7216c4578864a8df020c2bb546d8c0218a435d8660a6cf193c9b3546b8c9e1caaa34c6750aed519e339868ca8cb1b04330546383665162273c4e70aed1e7e028879e912b190c21ac40700be10d2065c2850c7607e41ff847b28c6225444d88a70ffa20743e8878f085e08b40b680caa8c711ec33786b70d3d223e45b888e8f1722d43c55461914e2252a2fc60708c65102a2ec7cd0575516e0da9459806e01daa14c61509ea50a23fbc8c70fee0e129fdc64327f5515e30886730d9e1a3aa2ac2db09ae04baa29c63308f610aaa28c307284d513e0da803700e55136379872ca64b08049924505835201da280c5010aba1412210c4050841512e21580c90f1a2072a24c59303ad1f7e1cc82988f9b1f7c3e6544787160a62a22c6690bc61caaa21c3d106620e241f854398c8a50d23cec8b50f390bbe202943885d30bbc17483a4a88319bc343543f8bda17bc012543d86320e92a1dc27f01bd5076a0e881ea873010420f543786520cac1d2423b840208eaa1ac6150cd150ce143869ea6cf0c9411d41ab83564d9a354c6cf0c7e1aa2a14c405285150c636786a88a6714cc346542f8f5a1ee2a16c265074950ae379872aa8530114210542783f218ec11554258d62198aa11c27f01c95086006801b0c3e13cc210541f901e206aa0ec86d0fa9506e32392fb0be21a9a28fc5f10d5d146628f85190aed506614382288a6717c438845318a621594299541780d61efaa0ac5392827131429754118c3e13cc9cf4809880a20223e9c30b0fa5503e0d7843780b601da19cc64d00be10da19bc33707220ce2a06c03501f61ccaa05c6130cd14e0e0fb93828fa707e43e9540983f20a1411480c70fa21e36453878ca80f00440068190a80b00340c947d38c5e01441154431880e10c23cfc1f9020e067c183822b02de1f4c44b879e8607019421a42ff86060e2417f54038b1e)) (q (ReplayFast.packedGroup 6 0xf4459283f1076e329a685c64d08691ff63fe88c297e7188410b4b258cd6542c1f783690b8653f4a7b950514f243fa56fc8bf0eee1d0a53cd4f914f21624592865f17e6543456f4b259a162c94a86c3b1261e0484461877b039d53de33594f721fd542e1e883f7076e53dc93d550988a215daa83c8c1106a11a2a82c0a303b51e8e3d687a2aa0709cc130868caa03360c32f8c38a9ff53fc13c8277010a0984310839f08a24e1438954ff8c321c4c2f8868ca9fb0f441b292a6a9f7010c10a54f99ade197c61054f797a2197c63f54f58b224c72a79c59103b553c61e8836907e953be3ca87bca9db183c10554eb8c2e53a601c8218a573018495c54e78c7608a226fc82d109a137a087c10f05a1539636c86a4a9c716a40f854e180ca522a333c6d70ccd34be26b8d2e908b1de4422506780c6419aa6fc3b907e1537601f8218a83f507c9e154c78086531a89ec60f2279536e2d492b6a9b308e4967823aa6e3019c9b854d78086188417b821aa9ab216428854d380821072a66c6030415188e31194cca9a30f4497854cf8c0618a435d94450415533602384208a37146c28b8576a99713d43b354c98c1e4e52177c61505dd5066306820a8c6b18d4a0c54c78c2e5316178821aa987183c20954c1858a0cd2a5fc643060552f63218668a977194411c54b980ba01daa5bc0ff27f952d6362843f0cc11e0e3b08783012d4e4e0d793929823117460854b380b203ec03f913aa96300c416b820ca95f00e4a0754ad80a20c1c11554ab89ba214442354a98c42086aa53c2c507ae0cd2a4cc4fb291f156c29754878bbe4d52a42c3bb25d5520e0ba8114a8cb091c1428bd8a8bf016c0d68076a7ab00e402e93d4a8a7185c10c54458f86222433044af88e212baa1dc45d18f150262b285c8a7f3205c3b9820ca7cb00e413b53d58c8a185c9dac23b0472086c9678218a767188c10d53b1876e0fc49c5c39304f14db63118218a6bb016c0d68070a62b00e410a52ef80be01d295fc03b00e9452e19e8337060e2ff28a2c0330c06450e33088890f864e5289ec033082a08342699482954b18bc55248a38c760154143846f114544ee31d80550d5650ec1145139821a523c9f25067852e2212832d06720c944de98a80c6a26b133c37c811489cf13c4273512f8c9e4d72803c36907e109b61368677200d0fce1e883f2821700b422e810aa24f16c4849c7f910e1042e2568841107e203c40c810aa1230b1417c508d8c9e08e2843c2cd098d099613285f8a10304540125063a83e514a82ec5e90d1919ee33d90078102099a802c3d507ed400e31f86111ff71b3c3324fe388b64e2a255d3c3276212aa7dec7ad253935ce1c581da99eb0c640cb4c158b1e13f2463c04d118d2a96a4f86c527650016002805d19ea3ef2236c077006a040a09ec13d0229031e01693f8800b3f8c2368cf5000a031c824908b08e230545524d2f8c161052236c46d0f16422260acd7302c605846979087173111b67f1908b000a031c4418ffb19ea428c236908718293fee831847120b9305653a8c1502c22d2a236ca75182a058c5fc4339850a08a2063c46d211a422c19c878b0ba6031a19cd4992006519419c9411200e1cd4802446d99ea11b402e8fbd80ee00d49dc478d8f1a0322236ccf508da220c002908b224e3ef484080790206422c0738ffb210650d4a44863f2122032c8494fbd8ba63ef2893c88321113e66320866899eb3f8c84681b9036a220c67a908b224e4224238912f0c8a502c17f8f98a25f422c2389085210250249da51278372422c8448471210a304c82f908ea24b0ee41f5509587aa07b2833c50f2295417e1289082a0bb4174026906320ce417c12392bea10f0f640f64ffd858e045267ad08b19ea3ff2830c641288933d667a8fe2a077336c0b68cb0a057017403a4cf599ea06d48464cf591060014845908d0372504417f846d28724124844902b210a420484a8471060e0b6c67a833720031904a1a4fff8596045244bc897226e4494123912e9adb135c6b64ffd91063fee844843b210d3ef6831843b20c11e363c687689f77507c2164fa5908620427cccd07210a40ac16d90949d5f169c0f74765820e00a403e87649107017c9ab478b80be4db22e9c03b08e7185420f446da1164f5402f913a851f3ac4759857685170f5c97741cb8eda1f52002d45f006a00149dc410b8826174c21540058216016c002936d28be00d47dd908a8217016c002936d28be00ec008908b110606bc0c9819707b2521c95b40c7a00210ec7ff4005a8be00d401d80270022016c845913d294a529c0c9819700f23e94002832f0646031c80190011f323ffc7fe862d27f2203c7fd88890d8a0944a4e40c788e2450c8a287392269001607381df006e00d401d802721163f8c238846d08e6450c7578fbd227240ec893807d07fa4fe40fc804d101a20443b0878b0f0e042c0848005018e07340e5828b051e52127d2d45f211600ec01a913d211635ac843845d1f49529ea52908b28be00ec01a913d1f7701bc7dd8a431fc611c48444fbb9f763f8a89ec05b22793eee07680eb1f75529602d9356a62b4c54a4e53b3a766527289ed357227a450c22091388cf3020c33c54a3a93a18040188889101e10529ead3d521155286316842aa93f0134142862f045152763008660a937192499b5499a006) (q (ReplayFast.packedGroup 6 0x250c22f845b1b8d250e6e684631e4524f60e281c71d72250c0128945128257bc49e4943928624fc49d95ef890a39fa484c39f038a0e540e381c3053224cc485802512862424af7893e9217070c4a28941121657be0628dfd08c636caaf5d5eb049a091c75055eb9d6e08fc76a5423838e07147a3c405004a179c20f4eb981fe4c4a706c38d073e09e479c81c5038e508c01285e71c1a107c7964e0d9db207fc75c823f1bb217bca7687c10d5638349aa8f469c1b071c0e1863b00aa3832a11c38d073e09e479c8ed91bb2071c0e18405080e3cb47a3802d0c760154af78eb90c1e08fc9ca87c10d56383619c8229284638327bac0ff01b53ce60e281c70402009479c8dd9080a3cb42f2864b128211747ab95eb0cce3dd2af5c4071e8e1014af58f2c9e73101420395f10c12250479c8dc71b9600ccaf98dd50d8218b421e9143849a450aaf9c40512823ce46e3845b2be6373279cc40508c6117c7918f391e5257ce36b868312993ce620286c1129a1b6479c55f18bca1014af8894108c6086475555f1843236eaaf6c38d073e09e4af68ddb071a0e7c13c8dc1072a36f414d8287126707140e3893312620092af6c1c5038e080401284052bda371aaf7c5e5043157b62038dcb2bd710f449e55e98d464d52af3c61b0c3213eaaf2c20304020a62af1c593010e01fc2bb838f03b557862c09538831706140c58024abbf098c14f55dd8afa5642aedc3d90b5206340f855d98b32358aaebc3d902f207b2aeac5a902f607baae9c47f0ef22172ae8c5a902f607c2ae7c3d9031207b2ae6c0b9092a079c99f85b4ab9715b42b3852eab93079cae3d33f0b6156f629c95bcab8b16745ca530d8cea1142172d30d05c90a862438d48853b0a841c9829cab87050ca2455a5877a5692ae0c4c110591fee3fd874eab7f02c40f455bd828613f2addc591258956e63ab85caab6f169429d85c88fd31fc43f455b58c9e08daad9c08b03a956c62bf930eab5f1c2c17155ad899a0452521c493148556ae0318234ab1b563445f55a98b4635daad3c75500f54a563aa9294ab4b05040ea55a3822e551aad0c3d325e1567e2c4874eab3b08bc1b9559b915a4aeaaccc08b2b290c361bd830cab2f019c11a550f8b1e543aacac11703a9564e08b84daab231124234558f8b4a1732ac6c85109b9562e11793e6ab131db442555878d2a4a0aac2c68b0d1217e2ac1c6ff25750d461a888baa00f0f448035581918a5492abfc3bf01460754099813f00da4f2caab557d8142026c012557b858a0bf2229c82d10a2114c26c55798c3610823fdc7fb118555de96e874caaeb0b04ab9c70b2aa155c62c28b258e7e2c943a6556fa58e1d3a3fec7fd08c955b62c887b307d600f404e8133004955ae160955187625542ab4c3cd0b4205b439181e906221fce3f987baaacf14ec2e755658c3e107aab1c64b046d55862c883eaaab30efcaac555f89920452aaec22f01a60a6242ac7b510a9556e25985ceaab31644a8255578146075413c8273027e554aaaac2732aa7187410d555185c61fb445f874caa9f0ecc2c6954d8cfa1d3aaa5c3b72a3d5526262852caa8f1bfc17e554581460752aa1c5cf14f312cc53c47518b1a1d42aa0c5a50a76172aa9fc449090154f60a482fcaa77196c39e553580c60092a96c7050e0e3422140c281061d54ae02c80e4aa27161498754ff8b4e22723f7c3db2a251d4616083b10e1604ac17187ef0fda1dec45f81d30ea240d6045867d04f129e653c85c30b7e442253ccca7076e29e424195052a5a54d481a85c50b7a54ec68f8d99168235146d18bbb07620b0498783430e0e11241ea88bf118222bc3f6883501fa53fc171952b022e04ac2808da8aa7706fca9a8d1f1b322d046a28da307620b0498784490b460d0c38388b9117e230441687ed106a12fc171952b022e04ac27e8da8a06b54b465383b72a0a29e4241951f200a0fdc1e18d1f1b322d046c18d451b4633c45dd8449018a54ec6d785a52a1e172c6d486950a761c1c0958009206954ee2d1816d084a4d3c0f455398242073aa9bc6110d1a17a433155358b1216345965533a55e4c3aa96d52d00f60dac8848abf1b06329c1db90050cd629e46a28bbb1872057c32f9057280e503aa96cd99194e0edca82848314f217142de952d1b4611242c48b411b52360c20787052576230441a952b21a554b6a968da2aa630c04a97c39904e954b66a284490b120edca828b41037a0ecca9688592a5e1bfc95d88b91182230c41a877b2a5654c427e84bf098a20b42cf8daeaa63045c0e7552f88921624a97935f2a5620d4460874f0cfa09dc13a809b07320e7c1d0826108a213e4180552f9b0613ec25f84c51b5e167c21287230a2154b6224858910624abca96952b2576167c37f8daf098a13eaa95c40d2a5619f4232552da55e20c42c481bd07664aec3fc874f0dfe12fc33e84fb2a5710349af8467011609daa94c5850e0a1d32a93c55508d1549638292baaa47053c1f54ccd99ca103c666552190a21362a8fc3d307ed54761e9829e89cb13942bb551b8b224492a8cc1630621545e2b284faaa1f1694a8754f9a9f2119aa8ac12b03a5544e06a88aeaa2353e40e9550f8a6e172aa85c0d5053d2c963bb88be94f30f4433594fd164a17141fb807b07720da453c54f9906a1ec2a7bc03900ed29e653c9112964b) (ReplayFast.packedGroup 6 0x1efe98d84128ee73ba43019444804f0a3c100893d004e1efc3b988d7887e110478f47738f7e009c14780970c9608e413f8e6f1b6e03bc34b8201127a08743b98f1f268e18b4027807d08e2512a3b9c1c7038a0a3c1008773004a39bc04b90671b6e03bc22e810311ad1dce3df8e6f004e1b14448828f040224f404b900320ce36dc077839f071a00e4139892908ba031c408881710861dcc2568ee91be211c475847bf9cde009c448828f040224f404b864b200608e46db839f038a0e340e38407004a00e413987bf1252031c40b87731dd23992494c03918222f123dfc6c5088257a46088bd0804f22441478201127a025c80190671cde36dc1cf81c5071a071c794845d0f7e101c0128039006e09cc75b8e310c1e009a3dfce09127a3ca47a1843b08e235aa04bce7f1cde0a3c100893d11220e7c0e28395038e070c04b861d0072086c70e8025047208ec14f80dd01ce53f43df8e7708ba36da3dfc407125225dc1598982812f39bc1478931040224f41cf838d04e61efc04b8c831792304422e8dbb049a3752608cf29049a3aaa04bc0971822117463c843b08823d0a608cf1f08de3cc24a2c0391289260e73f8db71cf63a4473b895588de001e22e800692771b6c3324931851e191444886110cd117d6732824b1ce50a3e1478dcb051e17d4a708e7a8d5339a41438e90851f0e7c4c18e7f1cde22441ca829912760a3c6f985750d5224c477487c9102a256c0638e0c926338241428ed48d533a841428df08aeb19cc354428f9cfe39bc1ca839f053217d41c6898304e60a3caf58bbc851f15d42b585630ae224c49ad828e927b07140e3840500760092147cecb047e0a3a49dc395073e0a644c18e7f1cde36f46d98dbb047e0a1449849359c3a4d52498cbdd17b212145ed45f5930639fc737839f072a24ec14c85f51b7a36cc6dd823f08e20a145ee45f5872a0e7c49d8299127a0e344c182731cfe39bc44889310bea50ec60845f5872a0e7c14c8931038a071c01d8e1d004a17d44aa86af1be524c60e281c70876304401d8e1d004a17d449a94311be624c2608cdfd1d8e11c41428c40927724f41c6839f130609cc73f8e6f112236dc6e58ddb1276304421f843b1e513046af58c111ced24ee0e281c70076009449d8935871a0e6c21f95791d6e3da427984f51ef638c418082dd1269376e44886111bbe3fea6e5c39f072a3ae24adc61b12b300ec20f493d92b20e341cf898304e6004c49e49598be60e341cf898304e622442f284050d1e1ac473f8e6f072a0a646e589591be6515caf5895b1daa3b1c316843f226d256e31d82851bfa10ec7048247226d25664ac895b08ba11c46fe4dcb9b7a36cc238828512b5260e73f81c7038a07fc01c80251b9636dc0e381c503fe00e40129365130639da6e5c4071cf524860ff803900491e160e281c7123e2484012410b8da23d9204bcddb1b95001e21d802d095a042c42080070f0a025a6edc46f1bb54d1e7988dfd20ce3b1a7c1c2730d213ae614d8eb89eeb281c5058f57855a285a7a3d389012d3ce61cf8395038e070c072934706053cb62f886929df701544364ee9849a533276ec67327753a961218ea49c530c943964e21842209ca4c1c45d130538760e281c7287d377e1cf8395038e070c31f8645053603926e3c6dd0cd537062f486929b6b1844331c6dd0cc5224673788911d19233e03e80e9012d22461c6839f04f2233c4488db5007639dc01b803908c6370470e8dc71c561b0c6458bc718f208fc21d8e211c52192caf482389b8f118ca458c791c5210f46ec8e309b83522c63c8dc1150339ec21e8e88804f370463c803903822bac0138bc72bd6419c6e38a810242048c20b88170ee6197c1078eb69b8f01bc7cb8a0e9b8300ec01c80371b8218fca054dc183822bac1c68563073615c4180850318a204ac6424db5804e00ec01c80371b8e36ec76e8dd50c7e502c6da8dbb1b8e0e342b1839b0ae2377c18085031b813b7630386c1049a1e6c3e188892916372c21e862d0cc13b662e284b498b71a0c62d4dd98dae19aa4a1c893102a104a448c38d073e09e4467839511220a7c74886b70076376407f89431906322c372935b1cfe11bc73d4dd9838e070c1cf83951122037414f4dc189ae0b7462a494d8f861f82499c323280d2426328830291e71674ae448919b6e233c01d838d073e09e44848e910d6e19bc0e381c311e624cc30494950f8a22443f188690d0e250c49f8f751bf924fe14480e9057524ce01d8eab08c62f1a479c03b126623cc75549338076093411f8c8d08c63ca4763890b8c8a08e2484c039119d23ce2318c8c919f24241c6839f04f207141ca81c71b8224fc485829f053608040128405119e250c4798ddb0d6e2534af68dd50dc23792479c40508c639da467c1c111e610146ec8f2d0122117446780ff1ead242e0e281c71266242c7c182871db2080401285ed0471242e49981c7038603940e281c71be608040128405121537ce6f98289050a3b726f9c5750ad6158c2b88df31c1f0a1c7074eb9838e070c0724dc1871a0e7c13c8dc092130e341cf82791212370677d8dc1038a071c49f84631e8e3ba2706cec7050a37f24a2c1c5038e25124c1c43b1305251610c81ff0bca0092484c38d073e09e479c8e0d284624f4484494187920f9249fc1c5038e24fc4a080249287)))) (q (q (ReplayFast.packedGroup 6 0x92aeeca9d1a7e05845c355d38e0a447aae6c8a110091e9e3d38806965716242c68b2aab7b0b1c01255a387764b3497682c90bf1567e382873eaaff1bfc180557985622f3aab6c29b2a5e0a7a132d2ed04ca0e92a9cc8012a6b4abc6fb552f80c608eaa91c1db07d600f43995505843e0a9c84d54ed9f2e3e9c85880eb1fcd539e16483a48e63178c2ef873084f709ec18054cf874a4bb413085f8a8af0eeca2b54cd842609daa64c94d26fd530e12f80dea97707c495b806101bd52d600e8196a9630ac41558be08def1bdc2fc549f80ba08d2a3bc0b90b46079aa32c21104ed517674e92cea8af09d4a25c2e7074951160a781dca87f0bc413b543b85564da2752c5931d4950c62459590a8470f1497053f98fba0f929e7c5a103cd4f161e481e683c3057c0f053b987b20e929c4c15d03754db61af919c9e1b0ef4786536582da16840f252b18d06128495893478d06567a98dc35d07d109ee1cc827aa62705041de81dca3f70ef41f551f98776084c89ec25d04e944de35086a30bf144be1588c36a07739a4abf44af81da12ba7fdc1c12bc53dee2cd95cc9ed315ec26e4f658c5a52d27b0c441226d2a962208aa49ebb187c9cf4f5785563d5a7a9c4c52b793d0e24395dc9e7b0ebca9c4f39849a533a67ac11319e90ce602683388fcb100c3f247e788061f9a3edc4030fb5130e20184c2858707f4161476b83fa1daa12dc1fb04b51136200844c9be30ecc6f84f3180be36ca794c03329853c8e02a94e69a5f00c46974f1f877e5412786c5932a453bde292912e9de3091ca4f4eed87aa22ba76ac47b0d6e18cc144866f0d3d3b3e8fd87350e7247e2405c1c310153b2e1dc81d89d8f011c9b64ec187aa574275cc57d093a16ca75bc5a70a7a172a758c581075e16c441e95e09d574d7ca4482729d4b0fac0ed807f26793a860a681dc9d230ecc2c687ad255e073cad192ba9d1b161409183b3039d37b62c58dec9ce70efcab64e6981465692732c15f2535398e2cc85810b61374e1b083e89ba3374c6e8857682ab05540f24e5f87260e1c13a4e5b868a0fa272ac3bd03b1220603e8029110139462d0816103c9393615688ba9c8f169c721c7530b99156622485830ab138c60bc83d9066138ae14d829f00fe54d2700c3bb2a5e0bea6fbc3ad2a5137c62c681d09bdb02440e843158c323b72189c31507020c4a6f4c59f0982574c2894dcd8c3a09bc10c4dcb901e1f0c89e4a1f807601da4c2c0330c1e105249ec05b021a06a40cb45338c3214ca49ac2d30d29235ea3b82288f0b0184072476580b237a22fac5f51d09186e30780331c8d17d62fa805f1b9624d22face4d1d1a372c3c285f5004e522430d8e7b1cfe1d942388df11bd91d960e281c7130a2624012461b91ae3cf421e8f228beb1e1472685f500ba01646fb861b1d963cf4700949f050a1b14076945c8c3701646f685f51c9a1e146fb839500ba0e7c02c829900b601240e1893d07fe17d4746843d087e3c8c7678e550c364e7ca4481f9293e13d46e687cf0eca38aa4f7c9ef143d37de1ca805d073e016414c81c31dda3bc46fb843f12791e166e58e4d1c623a341cf839512b6390c013805d00b20a643c28e6f00ba042ca328e689c9b38c47444e479a5e0b749fc4e319c6219aa721c101279d390601994c89c633a3436d8e9c9c3b006c9e24e198c1e52c2706c1250419382630084129bfb4cd43a745f58bea3a324a2c03f128924ee308893a9aeb1ae46ba4df3830206ea6dec1a900e1251630e8271043117d66f98e6900ba36f47378027128a17d26f9cdbd1ce609147374dbd9b7a06e47424df1a62637a607d80269bbf0a4423d8ddba0762dba6dec39f072a158c2b88dbd1bb6016402e805f00b60a647218e471bd23944123823f050a396c7209003298e0fe472f85d31c32398c281847b1c9a336626b8cd89bb7009c6eac03500ed251613889449b7b36f46e5c00d006a009a04bc1c5038e025a6decdbd02ba0e341ca839b00ee01746e586111f3219ac19d86db07ee0dd26e5d5eb1dee3a947604dbd9b7a187410c8271004e01649dc4dbd80f20404013805d1b8e24a26ddc39f071a07040e380a7015636de01f82749b67040401a8074982300f40564bd5873e0e340e081c7006a09d40564921838a071c4904b4b85e213fa540c00d01c9260e2c683b30e9d25de9be894da55a0f9249ecc1317b203145a5406b80d652ea498c58d0e9d12be21f84ae925339bc74482471cd1249e774894d0575247e143945d0c6922461988245060e2f52440c881025d1efe0138e6f1b6e03a43c2c0591bd90a3e019860f0f7e53b204bc5e50bce0092013c89112b6009c737839f071a025c0ff820104e657ac48f40978f0a0e341cf828f007209cc04b80271cde249c6db8e771dd21f143f18bc51502522c79c8e911bda1aec49f4927807239923c2c28f0072025c737824d1cc90a3e04b8e6f038e0714012828f0bca091c126825100ee38747328e691ce6086c1b3823a851f101c013892702172a0473b40979d12009e0138dc71121009e4488097004e042c8018f5282170a3c100893d004e3c8c73781c5038e042c01c8025080e3cf421e892704a23c349b383f91eba3d82085c0271cde0a3c04b8201127a3c8c44886730ac60e7c1c6857104e6422c1268785178e00dc5e2810b081e1a3c5e586190a05) (q (ReplayFast.packedGroup 6 0x3c8e1ec9672839701540e58f22ad9b19f4371499d933a1ebab65d2f51002598e1aa83e4a5970ecc965477187160fc2093c1792885046e08d81270ee138c6aeb81792cc638c2b64c2732d8f1874b5e56c5845e0a62b61c2752d8300fcb5fc61704355af601c821aad77185c13b56b98f6a231497152cb8f5a4abc96582db257556be09595aead6f0ebc2c3812b039d55ce2c6812b2ae55ad61e283e4a7670ecc2c687ad255e4ecab59d3dd25fe4d1a9b2c3cd26c95ac62ef8712a76737c497e874e8fe7011c9d9431182da168418887f303c95abe3098712ad5b016406f56ab84f209d4a54c03f29515aa601f803d05f15a9e6a196a58e4636b2b26c723238102a6b51964d01514f3614f829b00c64f32b51c015001a02a2b4fc3db2d3d5a861de969cad3f530c06c805b03d95a56b4a803905f15a760a094dd2b494c1e30993070e215a6e1da93c6ad33185c30982fead2f53ac17f48b382c6057c5da47f58fea22ca101c20304020a6ab4ac2f929de0862b49c059279950b63a3942cad2306240c18024ad1f5a2c0338298ad1b0f34a3b54e78e8a539ab45c29f05325a26325823aad0f003406f56859a8630dc10f8ceeac7b02c4b1e56838e021d8aa8cc7232a315a063dd899d8f4a06824ccc999133a0092a6ed4ef29ba0be2ac4d2af2a5153be17c862105f94ee616293b8844f53bc0784153806e054a112c227044a5622b3fc06103214b7e96f8dd2acfb4b1c1f3567ba58e4aeab3cc5872cf13ca622d8f28acf3048c270567787aa4adaac0c1232b0159d61b181a4ace716a40c681f4a54f0f5495345158e4613040b68514846708cc652567187aa4bc2b36c24f22b1598eb318334acd741248468334accf156c27e56598ade158427e565582ba0682b28c48b017603d2b1fc2b72179588e96f83e4ac3f1c8c26081558b4205523d1c7a3034d562e2c3958aac3b161c1d5958b8246073aa58c05900ba0a620bec17d2b1538f6a588c0b054e330a173c3bb05ce38f2ad1c3bb042258faa82c5ed0be61a92897c3bb0422593a54ec34d06c62a72134c6412cb21cb2119d12f046609a41e98d66a80f159c04e8088a7bb0ecc6f64269a25e09a46b3504d855e42f2825c3b3259509a611983d1293e08cc1e88d43186e54146774233a25e359c825836b209a09a412e80e70466412c1b29645209938862b091fa846708cc1dd96651c4141361dd83f720960d94826826904ba0a6498583bb01ce1d5436886d5290a09d49e681ff0036568c0e08929169e2ffc56e8c25079a0ecca3b961d0f714e061d9961c9c433884038504da0960dac134825d0532036498583bb07ee1d5407386d12cca5212825c43304d14126162833084d344bcb3382691ace0d94a4f50038f4a0692134c2692ca13e5e1d9858d2c3d38f613583a484d3599c1b2836b27ba400c134805b27022f8465b8a8b16e6057c826904b047e4122134d00307760fdc1b2836b05ce016c9c08be1196e2a2c5b9815f209a38f48258e3f056a091c1d2805919da415c13486e11f2d4e06b3580591fce588c05b9505170d400e1dd83f706ca0dac07394072cda59541398277270259c48018be1196e2a2c5b98ced02be0ad48265003acd6426c7f390032146588ab2ac0e72cc9501e073940700e14f76b33836b27ba016c0739654ace309dc36f94ecacdf07c403092b6ac0b0eec0a580a503a9530e0389665006e07529eec3bb01ce59bcb0281ed27ba530c1395605acde599c1b2836b0776039c0389665002209cc0cb85a92c0959beb33966d86d6039c1088070a137426c7f38291216d4f769ee81ec8f6f1edc3a4566b854e30dab34c39904e5599e89783bb07e2359ab32c03500e5598e327806304715986320872cab030ecc96587b52b01597e02c93dcacbb13442bb565ba202440c35990feacb3178c33256578d323682b2ac1ed27fb01649fe565380b6065a81ac3b3206959468978d66ac9f00d4139564d8022065ab25c05d2119592614f82992c8f192cb22c05d0475568e8fc86a10d4644dc3a295a2a25f0f7c8975643ac5a4b3ab20c0e700f14b361ed92cca3f31a2c8fc563f814a09cab1ec15d03e958ee0ae81f0a88b164ca2256398b12117c3a75637ab6a4cc411a80670a6144be8979632ac6b0f141a383e4ac671d6485e5631875a1d32b17c759219958b63ac8e9eac57038c85b562982920bfab13c3671be557f6afe8deca85f50bc6f65625875637b2b11cbe1016e2d3a0d8c1b103e158861e494768d9b19643664205840a56f2961c2312615202e1dd83db2b4a4b0c04e80a50ab61584405960b0049587e3a792ff1be1587695787ad0b1a37c43a7808b0cfa521281ad2af0f5a0eec2c68e911be21d3c1cc9034ac371d1c13083a4a92305dca4855478722551aa9cc3ad2a720f9ab0cc05900e9585eafe92caac2b20041f355f78b4257dab09c1712abd5846248842508fd583e95681e4a7ff14e426293fe84af197c12b560d879e079ab05c1c5058e4b32af4c0d92bd155c63829570ac1308449e85607a56e01fca5d5605a56e0214a5d56038e220bf2b00c13902960092affc35f06922ffaafed2df07cd57ee95683e6abf30f241b0894d1ca157deafa83e6a7bf0ef49ef55f5a55a079aaf9c3c707922dcaaf8c18b03e157be0458df0abdb087c1a29152abd72ae40b68a6aabd3035c01255e3826a) (ReplayFast.packedGroup 6 0x1b647e557bf8c3e4ad26fec49d0d0637f2175c3b903a9043e175810eaf7b10ec22d86070856000420948d78c5e235abddd2b32d695ee61e4859d26f15ede05c84952e795ed61a496b48c1b169c1ea81f0841f00bc306820ea9530bcca54450580b600dc28247cd80aa0a1c31a87cd05714efe31d93be9287118c016894310d15ece1c3838908724ccc19857b1877257aabd7c5a52a91292e24b8a4aaf5b017411c55f187aa57c2bd5c15f079a5d42bd4c59103b94ad62c785372569579e2c685ad26464aeaa34d5e70d1a1d1ca3457a786d6569aa9ec2c506ce54f2bd2c8ad2c6111563828589098216641fd886f10e2213c95784d90e9a1d241bf845510595e8e1db9006af430f9495985b4af3f16044f148b1867e0f8a42fc85f11615e66879878b21c12766aed89d8acc70ea4b3157298b3216c2ac6d5130e165632093c369024d14562d08514ac271b7c76c44af809e12ba552c247154957861e69728aaaf04dcb094b2b8afe2caa75bc58f1d6d133e1d795e0859f0b3c26751bd873e17d433e838d04f138ae1018e2a8ff70eb43fd5157877e555a8a5c15d229544e603091389bfb15fc6fe4e2183820bc471082eca04f0eacbcc5013878e0f1465c500ba2ae402c81382872025455e8c091bd22ad5e761c38334af37005400680acaf33588c0e85483826a520abcbc59d0b322edabcac0b72e715e4e2ce89f49ca30f2472857918f5a37c404583bb04f20e6474852a99d2237c41cc92a8a7330f249cc560d816e583299fd33f0b655e3e32885f8af1b16743d587ad255621c40f380ed0b655e2e1d69378808f011c20e578987564de2bc3c5df266d5e162da9783a5660fa2bc0c4631f5958261dd82752c1209e2bbfc08507495df624f84a5163951161de9444827b132409e44c78592131a9dcc1c327715dee20585f70bda1cb42955601ac020faabbcc3ab03a12d0e5ac8b430562279abbbca4d092e291aa41c4cd29055dd6ad5908d298129262be857b14915dce9af939f0ece187c17f57718c26185c17d565dacba107213dc72320f1011e023827aacbb0ef40a5804103a93cb6163965c93a7178c79649c793a6271cac08a00acbb0e74164965caedf0eb44a0576585e25d92bb6c09115815dae2ce877d03c55d969af9764827b0b1c09e57698c3a53a2a41c2c7290537062ef8dc0ab8f1674ae381e2aecf0f241f3576585e6140a277d35f09dd1c3687990f90e76430a263c70d098d5d8e76384ef89fa0bdc27d44e589de1392bb0c3bb05f9533e1dd94ceabc700f4af15531877654c2bafc0372bc601da5c2cb8506be0d245a3575d82e64122badc59d26695d660138576aeaf06cc0d69080aeab017cba9c03900e94cfe99f81e4aea31674ae381e4ae9f0f24afa544b80725862176c2ed289509ee1dd8041008a09eaba6d73f16b15d2e1cc838b06015d26163813502295cbe3118300ae5b01840319048ab7b5cbcb9652eda5da56f41d250a585120a14852572d987a5cb45e1518185120a148c0572fae625cba8dec29123795d1e2f585df0e2159f61d6967d2c615d0e32f874293d327a4ba1974585560ac45a249e993d227b415289e4ae872db41538b48ae8337dc1d692e0ae7f2d5415589e6ae7b16741e4973b8b664cfc0f35739879e23ca5c2cb49069a2e12b9bc55d022957262ce83c92b915cd61b18bf68de70bf43799603a9de580ab99c8370b695cbeb978a06ae630aac1588bbc8a23166428854b5802a52d2b97c2a513ed5cb61538a0aae57164c78f57298b4205b40f447e987922ee2171c7e905c557760b083cf2bb95c9e1e78e50aaa709e40219552addf0da403d493187661eb49578df11262022cb7755ddad0239428ebc6952cfe475a9fbd3f729f60752459c8b32bb95c561a781a4ae1b1884389567f8e0e5c327a9c5931ea557ae2c981da80330064b8a85f881b7036cb3f48b3916657aab92c0a52e4704fc0ea57218e764992b8fc25d2ad95a1e0079686ae3b06b40f8571b801e003406e57198436005c2f182d0ae2f00e403840db803a005c06d46f7a5ae1bdc2bb57159c3a008406d57138df20b42188c3cd062154561d79514a7c350c49f08480aa2b161ca8a5711837a06fc56555f18b5257c2958c65b25615c3e1bb919c9d43164c1df80a51d412ce60908b38ae1b1c1468a563f802e055a826d04d2c7e36c2b85c29122b95c261d482e2ae0f0eb43a7570588b635bab81d44d0de65ac2b80c4cd022a0e742bb539b8c9a4e6a07cc49b01f15b762ef96dcadff0f346a156fd8b124c3ab7dc3b92009147e2f5851eadef003c00e8156a09b359cb7b954b1b62413467756f9a602519ab7bc691222e328e6518683191140b6090902ca85f50bca3b56cb875e5b2a140c2810fed5bd6383911eade70ebcb5c8dec803f18743464019803e006406d473f8e461cfab78c01d002e037ab77c67d04ed4c5e98b8f3cad670eccb5956eda766200237dc6fb099a0b4216fc11705bd1bf63698276899f133c37e56eb803a004405356e98e1616140929550adcf1d54aa556e5855657f61d595fc9673049459c56e387624d1ab70d6b725fe544ab6fc3532c463cf2b6ec5e10d5d1206224848b09015b3eb678ceeadb700d405356d985960cd2b6bc3d52dab0edc1fb550d8b1a54320e5c3ff03955b4e1e28d42ada3190c2fc56cfacae36c2b39c3890669))) (q (ReplayFast.packedGroup 6 0x5fac7ad46638f3e0e841c7866300f2040473e8b47087a39e4763895b04f12d1e3cf810500b2017402d866300f204041d0801b071e2d1c72e94eb1b8e09e25a3ce6b1cfa0e5c1d082990e8e1d142b4839d0ade07fc5a38e0b1bf2185c2fc86410c7e0cec29a8e15278238425a3ce7d072e0e8414c8a1b872e15a40fa87470e8a0e742b781ff1d16185c2fc86410c7e0cec29a8ddf1d25198e1cb810500b215a402d81f500ba006c3cf874707421d141ce81ff00da198c7018ecd1ca62d1c7a286170bf20a647778641050a0cec7a6830b1962286c05c8b6a968f041402d879f1ca6017476680591c0601b42b48397073a27f478581b9169527f60fa833d04920c1c19889fd168e02e45fd4663820a0e5c02d805d073a198c21e94dd067a0cc4baf94ef071e0e7472c91811c9d5d7e1c7839d1da63b248c0c1b5230153be1838249180553761c7839d169606e40da8f092303504417e4b4b8f3e15842b78fcb1e22188c1fc8b4a8cc704141cb80590ad2016c02e879f07420e742b782990cc63a2c320863f1fa30cec29a8fd0a2970e5c1ce833b0ad207d47718e451cc2392c6f5828508f609145ee4ee39dc637d46fd914b1c293b8e8c08ec51dc63b7c2878309051232d28c0cddf1e2e3e348a5c2450a1e452a7e8c3970ad207d47358def1d26377c71f48919cba3b5c1cb839d11223c4a331c3970742041402c805d053201b400d87470e8a07fc2fc861704263be497895bc820b00e43cf83a1071e01dc08284050bca17b410c821b230236cc13c8fd11f96198c7b54fd180ee10142f69181071e0e74bf4961328163e047e884051cf146061c7839d2fea3f3cbf4940b1fbb3d147e0cf2b08763d52082c03900ea01dc1d08573071e0e740828dd11f825fdcbf987f29f8315cc1d0803900ea04146e8801d00ee1e7c1c7839d03fe5fd4a2d81b91f8255f4a6e82149f8300e403b879f0ae60e8403a81051ba25fd40dc945b281e3f3c07387470e8a0e3c1cb839d03fe022406797e32eea5a54a7782790bf21a343588e071cf210ec73e4e079eaa3bcc7878ed11f8218fc122891f1eb537466d980ff0111041601c807700ea1e7c3a383a10ae61d141c78569072e15841ce856f03fe00940828fdd2fee36cc07f97e32ebe04540d681732d2a53bcb4582790bf2527c4ad8fcb1e823dac77a8dd11e4e381c7888ed30c7e4604016807d048a072e0fc81caafef1e7c9af97f59e4e3d0421d8f508f3f00e402f80772eaa101c1d0857303fe1e7c79880ff01120094bf1948311055f8e1d0838f042a086c30e82789fbb503ca2d81148f3f1e7cbf1803900be01dc9af97c503724fbc7ee57f3a8225fa279ac7390e6a3c24be98f34afe33e34bf7c7351f151e7e02f97e32fce11040ff87450e8e101c2fc86490c4e5e3c1d08573073a15bc01c975500ee0864bf6940f28b606e408a80252afa022407f88831de63b4472b8e2d1e1e141c123879eafdb039c7a88f6f01fe381c77a8ed32fd71aec123804d123d5fa6a2d81b905f95f9e02f94868bbb07e4376830b0bba1f5e3eb822cafcb101c1d08573071e07fc7988077011209e4012948304295f8eb688e8aafc30e842b9839d0ade03fc0808089004a5d7c08a940f1ed55b460ff86172da15f7e1838c028f971d1432687caaf1f1d1c3a284072f1d5f761c783972fb717141f88758afb31b1435c8efea8d71d14a3545218e8a1482bebc7351dc15f5621e8d2e8a431934290872aafa71d14179970cafa31d1c1d083970c92538414c86aeaf9f1d14395872d0a0e0c14a28d451277d5f36292872aada31d1c3a284072da15f2e3a38573074615a42b08f371e42101c9cd57c99db23efa209c463082513ce2798710a7830c2c28793c0af8f0e3c1cb83f10ead59863a29660af8b3c9c2208f50af8713dc3884f199e323c6c39d8f909e331ce478c57c18a5e220a9e0c287196944ee7b18fdf8e723c3a7eecf371fa71ce47844f959e3a1ce47ca4fd1887a39f27e7cfcf087e11047904fcf9e7e10f47924fcb9e8210f47934fc788ea32c27e2c64d06053f0e78580551d893f0676880551e7d3efe39c8f109f43177c3954f9f84fe1aba435c74710d63b14784862f28da527478b86b1278121ae20387470ae61d141d185690ac207fc435939b0bf219247cf87391e6d3e7ea3687391f193e6e7c2946d1e5d21ae30e862110d618bc39d8ee090d721ac39d8f869e331cd478c45ff8c0217fc79a4de58c7608fc19c86ad8d5a3902574c4b30db21b5c0558fdd096602ac7e586d30db21ac4a468fc115d23f7c0558de50bfa3f4c7e3824700b218b433088872276003cb0c4de580b24afc7cd4ae99f82523425980ab1f961b4c36c8de515d13e6e7e9843d1fa13796a468fd3087a3ea401d841f083a17842c78de71bca3f6c2dc97c109c615dc00a845095d312cc05584830d623e6c12686031f3e18bc5744f9f8c0609347e1862d15d13e6e3588f9b1f8a3e7c7df951126be18047e74f9b8d6217f47d08fc31f36544602695109f433e842fe86b1009e3f1ca88c247050a235a7e0d48d096602ac7e586d90d625d4cbe18fd31f8218b4241824d0c062ba633088890f8631e45748c7b04124e5472084490b160ebc017951108cd5f0e7e9843d2f863f6aba9c05d2ea55f0ebe1803b1fa15f0e02e80730a7a10747e857c1807601cc29e841c9f97) (q (ReplayFast.packedGroup 6 0x4141d083971ad6116c22e84291db63bf414d8287199510a64a287d680a71d1c6ef8f2b0c2e014c797868d0db63cea029cddf1e560a8c792874700a61ac435a93c91e65014e1518f250d3e3ccc237869f1e6618cc15184291bbe3cac79281051ad618dc22f88991b92207c03f93c308563b2402480530c8a54bc72780fb2e2e05e406e469f885219f46ef8f2b0c2e1d1c1d08745071e07fc31f85f90026086413c8ddf1e56185c0ff87450e8e18fc2fc80130436086470e83a10ac203ecb8b92c52c1118de6ef8f2b0c2e04140ff8d6b1dd618dc313863f0c8a3ccc764866f286518de3a387450bf238744d486811e761b5479986330d3e09fc143890b1d9110a66ef8f2b05463c940828dff08e210a440e8e071dd510a60278745085610a431386370a0e1cac79b4e078e8e518476a8f330c7e1a9436a8f3a9bbf38ec7758251048e3c24764805d26ce377a6f5c04f08e252826efcf351e6d2dbe3a38b6f0d19104e016841296df1b6c7b347d78db6379a353c05d26ba0c8c07f85ffad16527a151c5ff0d4e0a8c3eb873b1e2121fe182850712791f5e15186a70bfe1f5c2ff97dc8faf1cec78e42a385463a2a353c2a31d161a9c30085fd1e4e3cbcb098f3a8d4f37ac74a81051836535c310862d0bfe2dbc08287450d4e3c6c7848e2700621c442698415101a20643eb8ef728d6392c283805308591f5e3168423020a0e5c1ce8fc3085a141c39794af06611a9e1288e708bff2dbc151810510fe5f4c3538f7d1f2218b42ff88211dc21f5c4438ddf0cc21ac476c8f929bbf091c78047d790423b8402a862d0e8a206421685070e56191c7c58efb1e011a9e5b78e9b10fe0a8c08286a70fae1a6c7178e328d373cac30588211dae015431d81f907fe34bc40686ab1032394c9df93c30c8e141c7bc872f060a08b434d96828faf1f5c73588218e8a193c71447d7afa617fc35881050fae1b7c36c88211bbe091c77d97cf1e66177cbea8ddb1c69377e77597d51c4a0bc40db8e0729f52086316880f111219841238e708faf5f4c08285610ade38bc2818ddf277e141c0dc85448d4f21fcbe982a3020a1d1c3a285610ade38bc2818e490c5a3964395872d0a0e149418283251c8a015472b93bf0d4e208413f87d69c8b3b247118e451a5e014c7dd4e5990fe3b643278ee50c8e21fcbe9810505463b6471785610ade140c7248e57060a1cbc2838ddf277d395e43f97d31db2396472b4ddf9bbe206a72ccddf0f9d395e02a887f0c5a3b640828e570459377e4078dde9caf286c7c74e499e5638cc69784d7101a1aac40c8e530c4e193c3238ed71ef201549df93c30a0e39243974e538e8a1cac3968507064a4efc76b4e2f9bb60bc40db94fb0c3a381e448807890ff2dbc1518423020a1d142b485610ade3dac7938f730c5a5f4c27d8f711c0e21fc7178ddb0bbe1cac9e9872c90ff108c3a2856f0ad221fc76980551a5e135c40686ab10324f0c9df8507117a1cbc7b78e49860a08b434c8da89c0f3dac79381050ac215bc01c83f9290213ec7b88ed31c0e38bca3182f1036658fa703c6b109ae528c1238ef496df2dbc1518e8b2fa64eba5b7c2a316de3efc7b54deb9ee21e7e310879e96df2dbc15197dd1f012dbe7038b6f05461ce46f58601020a1b7c36c8f151dce3c5c4a18efb1b8a3b1408097529c77041460d4e0785463cd47954b6f96de381c71d8cb18e6a3b646584e3b96d62dba708c0ff2895381e1518f811bd71c645a597d31f29377e7c98f3b2faa38ea6edc043298932c6be98f7096df0a8c7b58ed91f012dae38c97c91f292d2e7c087351f252d1e71294d71e012a26b41880c8f3f1d14a6b879e93fb27f47724a1b9aee1a646c149fd850e2f62151cdc70c2e108c3a383a10e8a15a41cb839d0ade00e4a7586671122512c03a805b2ea60a8c70e86411fa122461d0838f14351e7eb2c87108cc7171433146678c7e199a331c6e10ea904163cf83a1071e00e408286632d7e08543f9821b0c3a22447a28fcf1f9627f403c8a1b820209e24fec05d00b6394c76680591c0615a41cb839d00da06e44fe8f0a9123198c3f980392d7e041402c805b00ba1e7c50d97e3020201e473c839707420a6421e8ef91c163b5c7b582850372224250dcfcf1f81198e08280590f3e198c02d805d00361d1c1d08745072e0e740ff829926be3f3c50d8f3f1c063b347298eef1e8a0a1430b8f990bf20cec7a6863f06163f1c7a54a1b820a286c03680e70f3e198c9af8fcf2fea016c02e805900361d1c3a285690ac215bc0ff8fc10c2e17e454486b116965d945a34b4b8bbe3e649c74b478bbe3f3c1cb83a1053215a40fa839d0ade0cc4703843b1e56393c7758f990c7e14d47714a1b8f3e198c9af8fcf2fea0e5c1d0810500b2017414c805b00361d141c7839d00f23a2c0dc81b50c2e0fc417e87110a7a1d647a78e6b1bde286c71f4a89872e0e8414c80e3168e2a247228e491cae37ac73084710d7a0a1466f4a898ad20e5c1d0829901c607d41ce856f15123be46fc8ec31dfe190419d85351bbd2a260718a891da237d476f84710d7a0a2466f4a898ad2038c1cb81f51512381470886bd050e11bc66f4a8981c615a41cb839d0ade0a145448f791eb61904238833b0a6a376a544c2850ad215bc23d8b6f1512337c0b086bd19b63d547cc8534968f10fc7798e051da2) (ReplayFast.packedGroup 6 0x210622e828e8827181c209483fa1fe43c421f90e2903b439412690ae901b13f4ab284fe8f3f43fc859825121891c6e860869f8e7643aa31bc58f0b91093e31b90b5049e42aa31bc24d0496431a319c43b283e3ca2238c8370b6110ae301824d1ec90e8e1d18c350cb2305a1d1c65b0cbe35fa151c033082909261d992e1130504160828ec304923b9a082c24704a23b1200fc5ab0ea900069af8000800f11d466840018546001c08283a1071e07fc00086172da23c8401c94eb2d7e11c400f8f4904f2116c3198f4b1ad610ac1d146338e8e1d1431f85f913421b547a7401f800e5b4400f86db1e9d11c600380012da23bbc15186b10d86007c7a44001800218ca1d1c4751c0500060008637000e07fc238869f0f3e101c3a38573074615a42b081ff1eda3dc430e873527363dca34fc039054604141cb839d27de1a7c38d940f264a117471f8d2d1cd61f5e1858e9a8e373a3c4a28db88c6f000420382a3020a1d1c1d08745072e07fc7bb8f2b128a18746eb978f0bf23be422e8ed70c923de414d82871991000631b8e8b1cf200e41cb839d00024c94743869f80be4fbc03b940f03720cd2000c2a308b61afc01c867d080e120c08287470e8a07fc34f86490bf218840008ed31dc2017c2b0856f28b6388c2818d6c8003017c000824704923b9c77a85fd837201da000c62f0c921afc2fe87470cc222244078fe300023e7c46b469f9dbe3bfc3728247184118de15186b50d2e19f4241810503fe00e431b869f0dca5c142fe805f0d6a1a5c20383a1071e0e5c2b0871b0fae0a7c6ff806b2a223b223ebc0fb00fe4f44038802502660faa38dc67d07420e3c13c8dc908be322a34fc2a30d6a1a5c33e84831dd61b9422d8d988c6f0a8c35a867d1e56116c34b82a3090604143728d6e8823016c6de42a38546104433e86330072017cbaa80ff11225f94bc382188c67001c73e4411800e10447a4801f0dbe3d3a208c1ff080e5b442088f770c3a00e402f97552fc2086a208c4070e8e1d140ff84110c9217e4352861d0db23e222ebd4172fa1104620894171ce212b61238e6a882312b420880392fce0862256c00703fe11c6797861d1e6a5f2a208c407020a1d1c2b983a30ad215840ff841108e23e6ca36861d2f1e4e6c4358f8d2fa65fba238c407020a1d1c2b983a30ad215840ff8eff1dfa18a430e949d27361ac47818b6b19623c1a208c4111dfa007c36f8f068823221c35584070e8e15cc1d185690ac207fc2088f850c3a5e3c9cd8edf1f1a1f4c73080691edd104608286bb1832505c1d0838f072e0a6c20886df1e6209e2208c10513f90a8e0038f3f2da23d5415180071e7e5b447aa84070e8e15cc1d185690ac207fc310939b2fa644ea151cf5f00a71cd47b185211ea1001e00382a31c76014c7aa84111ebe3bcc12882471e1e3b44a4093aa88233bcc12883f91e1d014e15180070c2e2dbc30b800700a638ec15181050e8e0e843a283970ac215bc0ff8f5908223d6c319866f08e217e432086451ec63b442568dcf2d823bcc14d8287048a3c3c21583f9298e38147af8e2d0a0611ec66c44ad83f2181c1ff8413101a20643b1871b277d11c60099453000e0a8c7ac84111eb619bc31980530c0e38ec1ff810507420e3c2b0856f04f211c478794c7295238b42818f5f09ae34bc4648a8888e33bcc30b80130436006c1d08397048a3b44215829f1215104600382a308221b547b344118e8e4f22003c053020a1d1c3a281ff000e104430b863f1c3a17e40099453043612b4352801307420e3c2b086b10daa09e431b845b1e0e11c42eb8e168c6f1b547c445d781f6599496293d0895b1d1c367868c8823014c208845b08ba12b47bb89451bad12b600380530822116c22e84ad0bae25143688de68baf014c208845b1c763bf412882471e2a3b6ca4083f9222a1cd47c344ad803e3ddc34f842888230414208801f095a3ddc77c86c31add12b6208801f000e0e841c784290d3e022c13c803926020862214c74707420e5c35280e30c960a62208c00708221b4474f441188521ac4029810508223ddc77c8dd708e21f5c70544718c0e11c407684ad108220fc447880f10325ef42eb86868823001c21486b100a638ec08286010d3e18dc2388deb1036207440788431c121044256803101da1c145a346378c6e37e41288dfb29020fe470a87351c251a7e71d90670d3e1f5e01f805901f601d234fcdc3048e36fa34dc64b0d5d10a6214808b07420e3c13c8c8c8853001c368861d000e10a47728f071c76041412382451e260fe46ed8f7d169638cc34d8f7e8c6f382c6fc82471be910a63a290671dba26542388e16800f38ec00384290c6e3e1477f869f1ef209441238f171dbe0fe4a4097f08d3f1b6c7c7463780a6041422d8d708857016401c856101f64f4496297168853001c029801f1f0a116c77f86c31b31001e029842908de001c0828637003e35d47bb401f8e8e007a003c053085211bc08287470e8a07fc358842b0c3a1a4c00389892b09001e029846f128a001c71d869f08ba370c12882471b8a36fc1fc864f1bc21cd46f1469f88de04146b540079bae3be4077800688570a8c02986e5085311bc3a3874503fe185c21489ad0bf110a630b846f0e8e1914214868d0c6e0e841cb829b085518de22d86b51b1110ae76d8efd0d7a0a1c66f44298c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x401c39685e50036004c202840b268600841ea8ec107e24bc44dc821b1bc25c742ad89a512c6392c27d49a58d620f7c46d8407249a4a5c8c7915123aa08fc3e64021934a23844a8801b004238ec07280a305d6040c36f81b3276137fe852909a934b23844a883b70bda1794203801b002610146e1951f0472086c4d28ff921be43bc85e90a91bca42624d2c951076e547cb6b801b004203924a1c0a304e523d60af87868217042c47a48e191c2006c009807091c310244df895111b617b420385f7080a38ec051931d1bfe008ca7e972b0ab61cb44708f112ef626e493f921f23824a049428fd90c16250c88a86df134a496a788c40912a238ecb9585489e1f21c42da4e7787a6537a491c7552df5225e38389228483225c120824b049a08fc8b242419cee0904b364f0b8e0e579a784c1b9035a14c2783c3d511b617b406a829f212a0a741c5937107e13be623d8fec9def0f44772d673200d3b8e1dc90069c7f0e8471f4ee186d222da23ac47521d13b162c284c1024a5632744d5ef020539fe000827291b7236c20489be9cef454c12191989cdf03547914e0186d210ca4d6c39125e125febe182f891b754144bf8e010daa236a4d2c9ad1349236e46d89909c03269470089ad890e26b2700d0fd12ff25fc2cd89ac92ff5414737897f1cee1b64369857f0dae120c73f887110f64abc3ee8951077638041e483c7078a24744b089730386097471f92ce9c0325fc2f6801b1d1207041d6874d26f20f9437f833d1c02000449794d904a209148c54e89920e0eac1f2835f125d39fe24185ac9cf7156c29a4e6f9cee0ed473743f3876a0fca73bd5050db217942fb896b0e265bd2737d5050db217cc2f6951f0d5d39764d484ce91d323a41538960882f035420b4e5987160c8c14c4e5781aa5a2a729c45d08b63eca727ce4f1ca64a4439b91fe9ca71cd439d92069c9f481494c8739251d392e0db85029c9317d473786c11d113916868978121e926e64b98723137138fe00082749c77042c4834e3580020e841c7827499bf3944472d2ad1281236e66f8407080a4344870843d21e5124e47284930952236a719c58107565ee2717c57f075a5ee26b6c4051ada437a716d0930b5d1e8eac581230f4538a641a88749c47109423e4e1d8efa3942470c54911c1385e95983e49c2b121c2d94e138b5a381ea998870922b166c2ce89149bff17942fb87131e1a1c426fdc4890892541a6fcc001276937d605181029bd7161c38492d285030b041404de786aa1c1c1d6930f2aa223141c093f88047008c00983bf01465cac0ab81d49bc71224ac84de18bca17dc3894ddfa58e25021f9c36507e536261da8d889baf0c2c8f5475d8eba4132188c2c106861c8c1884dc5869a087c8b44dc386d601ea6dfc3ad2aed36f61d892dd2a25258e38289629b130b141b282fc9aff0eb4b1a4d7588c6437a6b7c2c506ca0f441984d6d880e43bc6b6843d222526a641e85b492c71c1c4b141e3a556078a472c8e5092a26a2696c871255e544a66cc24d047e45fa4a2c94523552dbe2d2852c96d70f54a6d4ad3872609ca44dc3d327511e3ebd19342819301f444d878f01912a262c885ca8c1318249ca499987b65742495c55b07d5238620390e30bda1794334840521fe10f48694811a83a10ba3c3c59d079a4cfa34fc347075a1476bdd85b4882f0f6c95b44099322101c204410b880e26440858409882e14742048e851cf610ec544451d880e39f421e8d6d1d15102628e840908161a7c3c385bb0b8215da3c3c4071ada20fa34fc409081616f42e185768a3b33645449108882f101473c90df1cee2dac869410b880a34b46b6810b21aa434c20b85b510e24abc95d851d03721cec85f451d8036004c03b4417821610146b690d521a6006c00990ad00ee10140dc90bf04a224aa085c9911a5a35b400d810b087a43cc87f851d218e105c04581011be2513c3d687b5206621c446285b525760b6c47044179322042c21e8d2d1ada43cc87f851d218e444c011801b002600847d8802d0d3e1e1ca27939300e640cc82b819d020e266456992cb2652105a3c3c991021610f46968d6d21e603fc7f890b522263ec434f802d0046006c0098021119e1e1c4088417133321c42da8998882f4abc56992bb0c16105a34fc5f30bca118c88586df0d19147600d80130bf9042e203801b0026438c08585fd2181042e4c884071ada43948718e7d080a042c2f284090bee1a7c38884e50e7243b428e8b6e8d3f101c6b6869f21c935b62f685e50cd134b64c885ed0bca19a466fc407080a337c867843f21a9337e21d844121c93366203840521be10ec8774adb95b6412a668cc1927b933260fd81fd0f0132c615693688ffb16343fe898295132a2473f8e8116d643f2610c3b5058a0d947484c19812253e2365c2a90d95305e38295e696df17b42fb872a96d717042dd92d696971ebc42884da92cf0ed41fb48e191c208cc4b34b4788be435a4d0c3b30f5a4abcb1c8df0932b26844ca849d13512686243849313412b6e97f898295a71eb4957904b09ae4aea544c5c51d3a17142dc85bf1d3e4b5a4fec67d01163e5a319c46f0c65262626b8416928b4704287906c863b0c74a3e46778ce619dc14f48d7824a048456d48c997de2b4c0918a7091330174a314891898a599caa4486b8772547a421c3b91d49) (ReplayFast.packedGroup 6 0x15a42b0856f050a383a214c3a1072e5384372829b08520834217d7d90d823d62214c569072e03ec217420d991631241438f851eb6117c6ee41f780020e841c78273291238fa029c1dd1d1607dc74f80010e8e181c8458f250066183c12684291eb61484029946d11121f0c349820d0c321c1c7af405388523d6c2908fcf0e8e014c7af86190d25148635d800121160934792803307420e3c139879b0f8a1f0c3f1888928da3f3cbe2803500be06e429080731da2039c14382ba88531b4431387470852179c346462780020e841c78f828c0f07dc74f800107420e3c3628e790882181c368898d1f0610a63138429002600d41ce856f01f601fcbab80728c4f016421446079d2617ec31484410d8a09348a245fb8002399a290c013006a0e742b7820111320174815945f022a55f2217c0732e3a4f5a0fbce7903ba07dc00083a1071e09d4303842f0c5618bc29085fb1ec62084768452188823f3cbe285211ec5181e00083a1071e09d40ee891f1ea910be00083a1071e09d421784411f9e5f14845824d00be06e45e384631baa373a217c001085e422c2fdc45b18f110be36086070066450a0fbc0011eb23aec7bb86c50066183c126844103ee10bca4e8889101e1f0c151820d09a624d2217c62b0c5e44544108eda83ef004c7bb80010e8e1d143128f8703ee189c31785f904023b6a0fbc0011d76183c019949d137222220eec0131d3e00043a383a10e8a0e3c21782010c8a20842fc866b1276502c2fd86150daa1b8413a89c31782077473c8e8f18f2116c2318bc483bb018c0fb8f251e5e50340ee845f1b9107de00987450e8e08042fc85fb10422bac7ac8f5f1ec61bb47ad8001211607dc1fe866f0c621d8c4468869178b50346e74aeb88762bac1818f4895d7018c22d81dd871e15842b79463281a140c0ee8001073a0e3c1808aeb190a4e946284bc180023bcc7538eff1dfa3bac7808f0303ee00cc337845b07fa18c4376884b102a262444c8e24938710bc74f866b07421b541cb829f00ba242a217c895085d1f5e1ce839706761f5c7688edb1d92247e22d8c8c8faf08fc5e087d7047e270c730442f9d3e00041d0838f072e10bc73e8be70cc619ac35886d50db60a6c13a949701ce37fc72586331c76247c7648f331ada0a1c5ee491f978a247c768843b08de31ea5e2cf5b08762f1248fc055123d18ce7618ef31dfa3bfc3198eea9c9706e4000838f072e0e74a14941128ea0c0419d83729c7708fc7688edf08de32526ffc00107420e5c14d8ea71d7a422c751846f050e33825f3ce9f085e2f9c73e4de19b3e33ac34c8dae9437286c6674be78ade15a4295800107420e3c33586db04ea3bd47698001179a08fc75a4bcd97922f142128bcc94e708fc5de4a719d9a000475983a1071e0e5c3358eef0daa1b6c11f829b1e9609d44e1c287177910be2b4856f2cc226fc193852d1cfa198c4df85072cc20c1432089c314e22f9c31d8055284e1f3c3ea87c3103e10bc331866b286a1b545398e411adb3c942378f3297cf3b4421d90011d9129c6331943514e229cc11f8ed108763b22539c001211610ec7564a719dd610ec77949c38002399c7359451047e39c24dfc7450c821caa4dcc80f0f860a8c385820c934b0404b32499581d22482199c745072e0e7419983310c825f324bfc0010e8a0e3c1ce861312fe5aba4c8cbe706922fa2208c037082125ce34a952d1d2925ae1c383ea92c7125494f496187920eac2c081d10f5a5e34b0a4951898a14dc27d492f80260f5c12e82c5259e582c0e391bd2d520094b9696c4924f0e641c582f892430934493491d8026027c89148d791ae29cc1aa8a7091af0d6c1b08be89193235c46449158026187476e49078026248247dc011280923c647888fb1faa116c7e648fb88be118c90848f1a4aa3f5c22e921a91d30d9ca5348e186be236e15883e891a3143c871489787565ed23c7c3d902f20d9ca60466581aa575a2fbc851106517ce25482b72f0917b687b8ef921c1179625485b489273ef4438440b81aa0f6c99c440987520d4c1f2440787b6542a0e9c3ad27e9008e2d48416802726446b6840900261d6200dc3b303a5004e2498951081226fc46d8407081624542d9886f2556004c00d8019123a008c4b08405816237fa011c1e7079e2582009c951080a004c1db85f30bca17b4051868d2716008a2f6c907080e24742058493081226fc20389150b6621c43d6886f255623c49bf84cf12e653f44b54493880a254420489bf0af216042be8f1f11f5008e4a88405002617cc2f280a329be008c175868d287d102e0098409132a26fa203c013138610142f685e50cca3c1c49789610cb60aa485a4405802610244df849309761d5487e410b86ca4daa00dc95111b617b400d83d304ba3804ab6401b92a217b400d878e8043405cb8591d280330f4c985401392a217b42f2801b002617dc4708021080a102c396934300320f5476092f11372378410d89a512c6225c9a0840702160a9c85d44078e0e234200cc0210bda17cc20285f70bca006400d840b2686236c2038dff12c1101e00d85ed080a102c9a180210d620f7c46d84071fd63f947f98fe711d21f32205c8e12f462542202c8e112a20edc46d85ed00360f4c9859007047500864708951076e236c2f6900700420f4cb8f40218bda17dc4a883b711c2)) (q (ReplayFast.packedGroup 6 0x97448a4c5b84ba4ce448ac29925d624541394c4f87521634b6f4be78b4e22bc00981f0979b5a040f24bc586c22f061d68cde977f1eb4957904b25a21d325aad6232b152bae38383552f4909be135826f07492b96016841494ff01fc01e801294e34adc537c38703b5270e1bb90aa854700bc40787c31c1a0a8a4dfc06526ad03c607892a103a126e61d682b32ecd26462bd85b09103412c4408df0931b0eb4a9492c71afd25fe26085990a2525ce2d29492927719d449ac08308a1004e00992b89087004c4214933802657c248fc0132c01226600994ce840b004c102482180264bb2405c0132bc51f5e00996908f9b004ca4847cb802657a2132c01304c91d8e009880a8e37004c75246a7802638aa34dc0131db90c5600983148d27004c739466380265612319c013226d062e009818a8c63004c99d462b80264cf2314c0132af9189e009903a8c0f004c89c45ff80264f2a2fcc013277512be00985f8804b004c012442fa6aa10a62f48450841b1d5482641058e364392029c0ff2c31001674f8053000a3a1c21481052fba0834034820d072e0e7419887cb095e10bc2ff8f6308823cda2ffc5ff08823f7a2ffc42f1fa512be1068397073a0cc43e58f18841b0e741c78655041a50443a2839707e251d43ac83311e321cb439785df28064e7a082c053000a0414214c05d0bfe12bc02980051d0e0e5c1ce85250c0e1954a078035085239c22ffce9f00a60014743838f072e5f6c2ff46078e8e1a6a257ce9f00a63a1c00297c70d62505c000838f072e0e7402e97dd0bfe0fc43ac84af289e0be403c853d12e512be2d5827f0002039c7388e7d1cce3a0449084af1b7203ec6f745ffa82e39f421f8e808baf1614ac6457380761072292d08d066a08d222fc10d035200dc6e54105820a306a199cd0b0a590b6662d8c50800b3a2c0298e9f00020e3c1cb839d07e2001417d897f0ae5001674f80531d1600141cb838f07e200041d087450ac215bcb5782d900b6175c0d787570db609d4a3a945b07d6140c62a8a7f2b022b9216cce9f00a60e5c1c783f10ae60e5c3a28e9f2d5e014c002838f07e21d6422f82d90c2a00ec2109439256a14f43ab86d50f1626fc1d0839705360ccc03b8a7100b2452c77393f313210b6674f839700a60e3c1f88757112a1494320864505b1149674f8053000a0e5c1c783f10eae1b6c2b0889508be1d14b57856f0a0600041d0827503321d641ce8525066a1c64395853b14fe315462783612ae11496b30964505b1117e1cb838f07e21d5ca1481f70666598444a82d987420e5c36a829b0db6198c000838f04ea29c46ff87d708bd00161cb838f07e200041d087450ad215bc16996af0a4a0b642eb942903ee198c0da87570eb20ccc36a86db2cc20a6c13a85fb0bfe017c02c85350fae00122ffd45b0a4917ee01b805b021a065ca0181568baf0e5c1c783f10ae50b660008ee71d4e0b6478045738ad215843ab87590dc21722292c0010a4a3aa475f82db1c3d14969d382d905ba389a279cb271a1a5b846bc44adab0235e222fc6331ddd07de02e945a83bb1914b22405380a60774745405383ee3a7c02985d709e639c42b4856f1a1612b422f81ad03725f02256c6b11db212b222fc3a1072e175c14d852500be26940008e6b1b72399c6f7845f1329149602f94b6895b1aec7b741f78bf63a6c74f80530bf615cc73884f3095a39f42ff848303ee1cbc30385251f965fb402d81ad007601ca303c5690ade14b476c85c50d621d641ef8e930f9a39aa0fbce9f00a615cc73884f3095a07dc1c78e870b8a1d64a7e9007071e158403c810103b62f245678bcf14de2efc2cd8eb08bff1d142b4856f0db23b647b992fb27a651e22fdce9f00a639c42b981f709e60e841cb85fb0bfe181c36c829b1e960a1c62546079db23d020fbc38f1c7e07dc36f8ed91f9517fe21e8e9f00a639c427985fb095a196439a8e871db2171436c875907be1f347c5842f1e6517ee766843d1da63b2421797d68ae739c427984ad183513ce738805303ba3a7c279807903723a1a279c013073a22642b785fb022a01746d984f3104208043a383a10ae615a41cb80ff1ba2009403785ff0c0e01ac9db853508523f2c2e285468c0f0a7c11894e48bff01741d083970bfd17ee02e83a1072e0c8c0d6945f1266527c72b807889e7004c44c805d04020e842b98397073a15bc01d92bf0d4e3744840442f8e8a187c279405380a639c2106cfcf1fb9014e029803b23ee0832214c5fb1d263a2c79c8db8841b014c10681f71901083674f81dd00a607dc1d08569072e10a402e805f00b6016431381f50532083421782851882281c05c8b54885f10bc705420d8bf6017c02e8627047e0e841cb8059053215a402d81f70ade08342968bbd179a0a14701420d80da17ec11f83a100ba0e5c02c829900be016c01d81f700021d1c1c7839d2842083435785df0c8e108419d84f506020dca214ce9f03ba014c21486068a43177c20f442f9c0a10fc701420d87420e5c372829b0eae0f7c3148521085e03ec10646299eaa3ddc7a28f790d861f32313ced71d9a10fc7684607807601dc0dc883e885300ec0fb83a10e8a0e3c2b483970ac215bca2f80770372172474586071da610a414c8521293614bc97d90070eb1181e2b4856f290214bc99945218dca10bc624845f8ae6) (q (ReplayFast.packedGroup 6 0xd402e90fb05720aee9ad90ec8573017488385fd1d323bfc84b81f7206e191486582b92816447215cc02f21ba10ec30d824b217507de0fb9106851f00cc84b402f805e532c883422b8066429a017c02f21750826a0b90a683d7094414740df81be07acbbf402f84560ae47fb8209206e00bc01590a7222200ec15d87c311122424876842b00a643ea15dc24d0f350ae69af90970056429c1049111206e00bc15c827f05124edc88c42b980760aec15c8fb68577265436091f722290ae601d802b214e0934a4491150d8218243e287e30576039c815428f8bfa432a104c20904574d7c84b4209806650e48534033a17600ae01590ed0066437444a91110c0608fca46895b2232445414386bb04563fdc77887cf0fa2223c3e187e32882182410482b90b1200bc6f3422b805643b401990dd00761484181403384563fdc019802b21da08fca5f948d22221e6c3e086ab0fa6416403491068457013401590ed047e523488c86ad0c6908a6a469118805700ac31d8055047e08ac86e843b21f6441c22f949721961ab41148339295a09fc7fb905900b24d149c9422b8ba60a3a015c28f0c76015411f8207005643ec22f822b21ba256c177911504ee3edca4a8a0d0f821aac31a822922320abc36b8c7e845700ac87d845f084608fc433822b219606b403c428fa222180c3678efb0c7608fc74b802b21f6185477487730f821f2436086ab1032205488a8ef127864efc4ad859f21ba0a3c4c2846108ae290c26088448d9f444431d823f087e10f487d90dd08be185401d80751dd201643e08ff70d560ce230ad1111f6e185421e90dd220e117c01a8075014e5a8ca698593077e13d41f546159f6e180c31d823f0aea1f0444386610d8244544ad8e4121b915d635594b31de23fda015c63b047e231c7fb802b2222180c7b2887f110e52cc7db402b847e231c7fb805900563edca5980fb0f82390495f90dc805708fc45191190c760154103808b0c2a00ac3e086ab045209fc2ba827718fe1b54890402b805618fc3049419222a4474367887c8c2b18ec43f91110c7e08fc42090dd0c2a509243fc6c50ee5117e31d823f020203fc7db8ff700560ce46f287cf21ba1f0c2e9879b222108ae11590371c321f043e49107103220549df89850a0e134c0d78544845718ec02a845f0f9e206c115887f277d219e87688671e33525c8834867a0b208fc86586ad10cd3c5e0069356915b15fc38388ad261d3c461b4872e94df07bc0f6855b14dd065e008800d032d316e01c94b88ee709343b94915838a18a48de42fb87ae579412e8299045e3c1c48a933905f6316c3f78f232bae2fd45708c37186629ec267883d1cc5316e78b8b5307ae579412e8299045e316c7838f11237a0e941d3891526720bec5fa83c90e0e0d5474a8ae09e2f0f5caf2825d053208bc62d8f071e2246f41d283b7181d3c5620787fc9e2714ec0da91350e553c461eb825d2bca0a641178f07122a2b8412e83d72bca4ce414c808b05f616346f887b5118a4c3c5fa4f0787ae097414c93390e8a1d1c71a85f90d164c0262dc3d707120b2c166862918b50bee1dd82fa9e070d5470b4f019cd2455a137c00104dd3a4e1e68e929bd704ac6f5498983864b324b9c0311311171e2c785c692a314dc4b9410b87a2042a16ec58f12a1083e16e820e9dff00049ea4efd8c2e5af2112c1f9044902a6a5a80a8808f4d8c023491f877a247a1cdc39b1e593be61a795189deb0eccad742e780020b9a779c59f2c213bbe786965c85db00041764e179c2e16c2775c2cb02e64f9a738ce7120520a148c64ee7867a4fe276fc5d30a01250e1df89429dbb00ac7a393949da3101476847d380a218d488c87d322193b6e2c590269db342a484c823f21793b5e76b915d0486472a76bc23f049a462a769c33f05825c22719c3ab0792167471983e701d657d2768cfe51fe60a1c7f34ecd875e37b2764c6d305393b0e1a497829d7f06b40dc852e9d7b0eac2c581ce9cfb1bfc73e4ebb8b1e107c4a84eb5847e09348c44eb38b0a1c14bd24ead8afe377e1d683551bbe4c3a754c57f1d363a9e99197289d4b18dc2c795169caf395c1c096e89d470b04b744e9b8afe58c274ad67b07c93a4e0b6961e96ab0eac5aa4e8f8b4a14ba2e3c5a50a6e171a745c59d1d0315fc2d84e7d822e4ad273cc29105124552739c59d2c1939c634b802105120a1c8064e6b81aa0a62733d129048e451a730d14f048e44b272bd513258e1022725d06522811e661d796de82631e640984e3f8afe5ca271dc59d0b463682525d74f07d129161c38330922b0f5c12e829f03820efc1d282cb059a245404e80a50049290e244953e8947128c5218a44894712942518a4a9c57024457a4a17941e1a0c50b469b853e1a6c14c4203853e080c3e5431580020e8471f82730da21a9a17dc2c5125e1d140008e3f062a0bea053c015001a029a713c99d209538960b683430e460f3495e494d929a07926e5c015001a372a70fc2c506ce0bf2707c58b0122409a706c425247d382e2c287f89c0b0f2415595fb2c19380e1ed88ae9bff12942da4def82c25d426eec3db01aa07b26e8c3db17cd373e956937c9b97169c3e680d103dd3726309932694ff0ee42c894f314fe0faa6b6d2b72cde1c6a645c599132131ee24f85b494ff183453f8eec98f30eb4ab783e6922b) (ReplayFast.packedGroup 6 0x168c9a781e690d3053c95a48678ffe21961b0976e90b706fc20184010b421fe442c87e2908f0adc422c5890d0631e2421c7052cf9137e1fe84030802161438284de908316342c488f8903f0ffc200847f0172239a40dc68313051ebea9087ae90331a0c3fe481787fa100c3828585274637da40ac3ad2c621cdc4a0480f8e0a161426c480baa42211a3f1c40307fe058428947d78b5255223eac3b527791f4e66c8e668fa34c8c74d47cf853256f23e6c25d07120b2c13a92eb0f9700fc01247c98b2611dc28147c590ca235a3e1c3551cad1ef641e8ecc8f37100420187f88f1b544c2eb88c30aa620dc4c8478983ce1ef43ca80f28ee70efc05192ea8ec70d241a7834315211c6e1d694232c611bde3108d7301110a3e126828e8d9f04cc31046ad8b4e1aae30181f08d27065ca2f467384c602220a8c02502a2055c04e95ea8ccf0efc0ed466381aa0a72325c64b0cc6298c0958aa68cc704840928b208c972c1c54981231a1118d607d966483ff07fc48a463383fe372a318c1ff1ba118be0ff8be68c5b07fc6b6462b83fe29fa314c1ff125d18860ff891c802707fc009461b83fe210a30ac1ff1265183e0ff891e8c1307fc37b460783fe202a301c1ff0fad18060ff87cc8bdf07fc3e545e783fe1d8a2bac1ff0e35139e0ff8662895f07fc319418b83fe062a23cc1ff0c6111de0ff862a88c307fc314445f83fe1a4a22bc1ff0c0d10b60ff84ae804b07fc0124243a266456c12191c8885707540eb83870403156c0f841ff925a17bc2f3820103fe19a485144158afe104e2cd848d1c250fe62d5963287bb139c2a243398ebe473a177c72300550aee3ab8eb685730f7441042a39b9e4da2147ce531f5109f613e81d4849b39147298b4684573b5c84c42298b3a3812105c57f12c508262bf93352a2507de1aa8dbe83d7131429b852e83973b1c021850081bf1ba433986ea81b70844102404d80ba00e43108df8805f041c0258760805b012c03e878c805742ec01580db222200bc86e802d087a43b402f80df220d00ae06d9111005e4374016844121f610f4876948d2232017c88390bb00561f3c44791212c2644544348db31f6d00ae06d9111005e4374016843d21da00ac84b90bb0072072ca46805f220e013429190590fa6429c328975306065914035807711d20bec98a404d81b6444401790dd005a10f444190ec8057072c865802d005e437406d9111087a43b40269107005606bc0da9059206e4e0c3e086ab295a0822015c02d005e437406d9111088243ec21e90ed00be26947db90bb01b6444401790dd005a10f4876948d2232180435d802a8397036c888802f21ba00b422090fb087a43b4a46911900be441c30081b9134a42ec7db86bb29ee425c015c20b00561f1485387e30ca224fc1818ff6823724ac0f8404d81b644443178208805b00bc86e80db222218041fe802d214e017402690ed0c5a072c85d9107124a516c81b803103d6206c4448f6528da43ec88c8db30c96419c8908fb7047608e47fb85c5009e01f421685070a7e151c26995c3037206bc20a8ad9294e205c08d8bea83d700bc86e9107005a429c02e945b206e00c40e580db2222180440787c3082a34bc269911d03d6432c0dc83f914ea0a8c84b41eb80ba036c8888e992706425c01c86212e8e37e20e5c0db2222072c84b824d2175072e01690a700ba036c8888039217607ac88340df849a07ac01c9096809b00b41044033859656b2016c0db222200b412390ba805b00cc84b802f21ba036c88886011d2e037c88a861d217601348768efb223219cc0fb90fb0da608a47fb802d1f6e09c4347402d8c023bc402a862f0faa207c21687cf101e4b6c23b8479050a00b403e80e915ca38240e588790b0613040b3885a845300cc84b90bb009a43b40fb8e1121f507de06d91110c5e00bc86e86011eca1b144438f610aea3eda026c033212e42ec01c80db222218bc01790dd009a3fdca7091190456014c35d8fb71ec243ea026c02f21ba036c8888601009a21b411440df8066425c06d91110c5e00bc86e860101be1984444880f08263edc0fb90ed0457036c888802f21ba5d5479880fb21f642ec5528ff683ef00bc86e80db222218bc30080df0cc2222440784131f6e221c2ba90ba81bf036c88886c12175036e0fb90a7051e036c01790dd0c2e00e444a90ed220e08ac81b80df03720fe403b8669223a016431f8d2f1fee418c88c40dfa20e52bc82c80db03ee037c853422ba20e52bc82c80db03ee429ca6380dfa1960cdc18382b917f1036e883822b212e185c06d94bd21d9036e0fb90a701b6432c11590970072185c01790dd087643ec333805322323fdc23d80df0573091485d40df83ee429c86594af20b20c1c19b8bfa81b707dc853828f292e039c0dc81f7214e00bc86e8617007252bca5e866900ee4164876863f00b242ec21d91191fee43ec0658dc72229018603080df01b508ae11581f783ee40dc3228e991dfe425c15c8fb705763fdc17790bb1fee3edc87d80eb005e437422e807d0c1e040c76e824b1e32432a177cdb5222a42ec01790dd08c600c446787890f92502c107911c85770ae47db802f21ba3a6477f90970c1e017432281f7206e419c85d9119057643ec6da911508c621a44498815281625cc88e42bb805e437407786bd12aa0aea15cc05d1b66)))) (q (q (ReplayFast.packedGroup 6 0x11ac1f585930ef313dc48b446b82c216641fe84010ef2245c48885930afa4c74045846b0f351de60ae81610f52058c84a87790c3626ca3d4c3b9029a00f448b81db07aa08023cdc5b11c52119a3bcc15d002e0194031877902ae35bc4b6477987fa0ffc86784f521c517de126859907fe100c289931f10e616c42be89a28b0f11dca24458387720f54316454180e6150474144f787aa080489244df909e564a235c0731232121c489444380e626f42cc844313211116039881712f1110e48f88708627087c189424d937a01ce126844512d601cc482859129ea4494045811713460ff420184010bed093623584df0b4213dc126816111dd09364b584df0b4213dc0b6897107a205740398587037a09341b494f10712110c19a44f780e6161c0de889289bf246c222896b00e60ffc2008eed0c1a02c40ae8de91355093622284df12d601cc4c78905141a5494126890289bf25ac03981c90b22449408b846b10fe06fc2d084de888b263c4d584851345110e38c8582849b4abc4124073849a25f427b89b3120a163c03984430a7a23bc0de898f088a26dc2c6885b1236391c3bc89c0888706f44c78445136e173c3cd8a0c80e711144db898f00e623bc29e8483037a1634221891b1d6e28343bcc9551355110e22289b7131e0ff420183ff080216844498583105a05b441189711206110c1b48a0d0e7247f2039c779090601cc53c881913451de622284830b721de4411932b0f52233c182891d1356207c48d47a9837a263c22289b714f21e6e4d189ab0b1625523bcc98f090626522c1c40307fe1e6a27bc46b136607247658f0d09ee283443f88ef131e25a41ad86590e0e16843f1885f0e8513de76583b90b2207241ff840109ee172c2e7887f11de165c24187e3135621743bc847f018a547c4af44f79e1a3b2c2c89125039211141fe83ff09ee13d443f88ef12d205843839073294a4832235c9b7088b210429b89b3111e268c22284830f5e25ac2d2846b1196234c2c88e4311c511ae222848312d6210429b85a50f521644a7a91252ab2173404581170ea611ac4c58499136111ae1fe84030802160c26d8853106a11ac341894a8f53111447b848511f91116420853707fa0ffc47687a911fe23dc4078853105211123d4c7af12d6210429b83fd080610042c894f5224a022c08b87a911ba17de2c184670bee136a3d4c96b0772210429b882b07fa1ea42e290d08f5355644b594f501160ee43158591108214dc2d2951f0b9a29e499783c311f220cc41387a912070ff41ff892e91f30ff420084670b06251a476c7af12d616941fe83ff11da214c41488f90b22260446a84430cb2267c53c8e4291db23e44208537132e25ac2c89125022e0ff4201858509b51ebe420853712061ebc4768997132a209448fc84f101d23b63d7890312d6210429b83fd080223b44ca88251062247c47f94f501161624233491f87fa1004048858b08cd23b64768853101d23b63d78903105226523d7c90312d6210429d853707fa10044c088ed1316160c3d7880f11ee214c53194f49207240c4c389809207126c2488992901f0ff4201880e903f168c40f4841849a25f42d2884115121d4c506898f0cb224fa420c91f1346210454889a490830ff44d18a7f0ea6210448f890315232064482490391c6240c1fe840119a129fe86f950f0ae5247e4d18a7f123e269253fc9a314fe126c4c3c48b130d29fe4d188d30906238c3a985ce80e70ff41ff819d00e529d638c81ea927f0ff41ff893e94c720d40458466941b1d4c4e049a594f2550ca0187531362223c481496b849a25f2449c40307fe224a467c8cf136d093612689a292ab100c20089550b3e20b44114957a55e1eb48258e7d257525561fe83ff0cb2123c22141eb8b4a07aa496c0050aed24764d58971131e576c1ec89b70b3e100c1ff8401132a208c995885708fe58f4289490f88624d5c2ef800d083d20ae3b394d32f511ea648e890e849b20ac126892d131e27043d489ab090a43c23d4c4830966239c48d89ab07921ea243ccfc50a5920ae49689c10b4e255412686370966263c473824d12aa21e4482894f268220aa318c3bf0f6602741f580a50c6124ce20e939f001a521a436c3fd0806544c38593a29057039c1fe83ff00e7434c03990e28f5302e4436424d92aa0934482859112ae26dc4c7853d11de24cc1b0891b0b4e2694473849b132a20ac3d481a5034e057408b896b03e1269612689052ab2253a126c957136e24b44e0898f0b160eac43c88e70966255429e88ef12660d8448d87ef12be0f1c1f28249204e253c400867d011609349af89308f371e6ca6a4879893621e24cac3fd07fe11124c2c5e108a1255e29b8955902e26ca49fd0d321fe4fec87140738076017c039491d92ae24744c349338b421f8c04a8e50925f196422147a786c2374c3d381a491a7126425088d2925b0ff420086830b120eb49a388c1106a247c232492b801e107a492cf170839247e24c891e90330ff42008818923f12244c3491d818a21b248ac2ad075a122434c815a9213161c0918b4b2c39233e4b888c78e5e0bba451c3492e81224e3cd88590a251ebe2c683fd08061c143d78e8c911f16341fe84032a4a1c149d1487f90fe246a444c7532da9221e2d385910b9921fe315890490f30ff420096250b163062436c3ff0802) (q (ReplayFast.packedGroup 6 0x2dc05c8cda9223534c3b388a681eb02dc07a87910f264aac41895272c1924164828150921b0ef441549058c56358a47fc58d1e7905466d68abb02a223fc46a8a54920750ec67548ff94aa1f8c47ec2b1186523e61e28cb491df0f1c675415182a2358a101c25d077e0f6c0e191f929ce568c257829f0406036406b88ef2c1523de15587e291df158430748ed81c6378488d48e792c6367a471c2ab19d505460a88dac91bf34fc397887fad4a00aa3ddc6952209095e9d988710415054655d825702a21d54aa58ca082a3295412b87bb10fe328446a825d2df60f54a6f83b90386237c0a885431d0e43c436c8019063a0dca0a8c3b90b2604ec75083eb02a217bcace889a91bf5bec1ea94df1e1a38842a192a50dbe43c243fc87f14a923769ee8c8690ff0f540e18b3d11aa237446f83b710fd237ea868c5691bb0ed4650825d2d360bb413a89fd04e5223e34a91be84af295455d857f04ae33ac6ca849f0b6a21c4957930f1a363c3444788d9854e30ca46ac4951b3d234e9878c5684af15fc6758b3d070a0ecc43888750f5a4abc3ec8df10e9e3284045867d04ee30cc1038d7d054e0d8c12b48cf8952127c6c948cb8b36367a1c2c20b1b3d0a3614683848f7729543dd88cb157235845da82331a320f2420487ff255651dc6ce48cd868e5322465c57f14aa2edc46597b71b3d232e3dd8d629127164c3334229875a08a2077c9611c6603a4077973c8f7736b44308bb70f762aea447c5432165222e9878b0a90ff4ecc787486da76621c2430ca55176e33ac42dc85b1ce5217e3838d0e8f771674619885f1a82057c9bf834b20061eea42fc57f1d1621c4957930f10bb1c9468d485ba55621bc74548598afe21567038e8a90a74c3c654484d8e0a2b7ca9241f78e0e07da41dd5ab046a019c84a483386aa36f2415c59129e60fac01e86ac81530ef4a79859123f6052c356952301523aba356c3d90d5a01fc457482389ce1f3240cc5a30d3203149be934d1485205e2a19108901f5ccc46147e386c25e123d4c3611c2d1e6ea949323132108563d692af04291e0e4378e808ef30d2470b421580e60ecc2c6904b03a24d1c08380290f05072e10a8bf3039516de25793cc89b31d4c43544038cb2123c2db44018c425c8a126c7ab10de22e46f896390b6501ce12680730b02100c20081bd09b2449a392c3652d351c6e1d5816d0b422532330c3c72dc9176e090835b25a9176642a96788bab0f24ba041f58b52062c0fa4551a5b23b4a289c3a92f6913d60ec83872ba1136e0ec95c307120e1c04f809909b5137ea4195a508cf01b431043ff87fe575409f81331049110e2d484c50b2607040f792b714e2062c1cb946e88570efcaa243ff82f65744aea842b07220e1c06883eb2e6e1882039c443120a01cc4db43fd878a385a039c24d08ce246c2d4857f00e6239c1fe897d0b0626cc407884f10e216d424f89a287fb205c1fe89b31e1a25a2039c07312fa205c4d9972b129d01ce03989a287fb15fc2ed85d90baa1c1c5758355261e1c6c39285f3117e230c46288610eee20dc3ee888b0e8616d446d84a50cc101ce03989bd07fa100c2d483d516d6160c0f8966f135602c44d981850c42121c1ff82eb09be20ea26cc59b135511ae266818502723ff2233c59d10310ffe1ff8401088b166c23f4443920a110c26c84f50f52144c222859908d623543bc83fd080216b44388467119911ae2cc84f507fa10042358975093e16b4438893908cf20c41df95b308cd11ae2cc840307fe3a04235886f10e2215c95785110e6e3a6a222c51300e611144d793411291144e3d484f500e60ff420082eb0116144c46f899b0aa21f8c233455180e63b2c41589ae8a271ea41758ecb09ea144c2a888d508aa1de624388d88aa313d42a88779092a264a3bcc599080610043bc879b12211de6892855b07fe100427b83d5256e05740588de9132515462cc855105d5144e2cc808b07fa100c1ff840111ba265c24f8467105e215c4168513037e05743bc47e38916269a3d4c141028601cc3d48143027e13d41fe840308021664893841d1ce91ea63f189ae8f3706fc7164551893e0ff4200808b0f35136622184d91066570a27ac0730afe16244cd44dbaaae209430081ec89b3110c27a84d90af2152c2a8857f258a1ea226cc4d9022e0ff420189b309b6213442b8833028201cc41187e38fc62592411c141026604fc08b83ff12fe05744118841904a29ba26cc4d9106607541df894689b31364420807303aa0efc4a4484180e6028c4a444d98b32100c1ff88332b4a07541df84d910b2144c0ae842b0fc6243226cc3fd0806213c26c870b126d20ce051894e905720cc428880e904f180427b44f5888616840398827258a39a42bc84f51291209e2d081bf10321ea603989af0f522592412c0d1019a0092411c403122e175c4864819837e206240fd32b016211fa40cc401080615fc893480b87b617bc0f647e38b0a21b23d4c3fd080610042c2870b1015110e22188ee8bef15041ec859303da4adc0c185670c421bdc2c3454181a2573a27ac403080206fc893444388862412235c403080216c43d4886f06fe20b2221c5f7049a1664221850708d625f41fe8403080215fc1d691270f52150473a8e83033e13d470d47af8afe3a9c98747a98806100470b8383224d11ae1dc816102ba) (ReplayFast.packedGroup 6 0x2dc1134265851608c4132444788c6111a25dc0a500490e162c0857d165102d62cd80bb0d32290a039cca100e602d452a83850c620f4c4448daf056a30ca1c2c0b514aa23f46b1407380e63282149c3d304af1d5499740739b5a12ec149807314aa18c4ad083b71b3e095c1c24631816a295446c8cea897736b452a8073052623544178ee31d960edc31883d32b42552c44f869521f2212425d463190c22954039829311aa3b2c36688271b3d0a4e05a8a551ac60ac46178a551ac60a4c2bf80a92f2e23542d9863110dd0a4e52a82931b5a2cf42bf88e710e21eb49ee8d94870b15fc599888b2646258a149c0730526328408dc3db04ba0efc42f811b101617bc3009407256d046e0b8813302350a4e05a8a5511c6358a146c83d2c49066e02d819a816b0a3414980b50ea642f205acdaf016a0ecc52a8d95256230ca05acb3d051a0a4c03995bb1d9602d2149c28d00e629546b18293070a02a43e84385a9fe03e43e842939ac601cc1468293119e02a459e95bb19424d041c2889f2cf9233e650808d16790a4e52a8d63052623bc3e8d5fd1b290a4e6b1828d00e60a4c59e45e78a7a18da149ca550bce2edc14992ad1205179eadd88ef0b4e53fc2f38385113e36fc0fb834919ed179e0ec95c309430e1cb0343858b0a16246c642db8692393207ac4a101e90a3616d83df0519051e0a381ba85b736b46b183ad14aa15fc16d9797015223549bc42db9ac629541c280730bce0b6c65045e7994215fc2f3934111ce1f4444fcd1b0e16369216dc57f167a367c4b1887110f61eb495793b30fba412c74d83bb07d20b6c68d43859b5a358c52a8903100e20dc1c24867878e23e242fc3bf2e49209e2cd8d1b04123692366c82f2b4a050404e8826851b0a346b186cd193a1b3403983b711bd1b3603986cd14aa15fc1e992f111ce21c495788d2816b02d443346cd8d9a01cc52a885f11aa0edcad0889f2f2e15fc472886d0b65227ead0825d076e0f4cb6b900721621b7c4248db72631217ead083b707a621ac4178ee310ce2124858849f10bd212612e86d90dbe55b413a85df04351b360398a55109236ac64e82331a321c1c1db886716764ecc971889f11861dec6f8808b263219f46bd84a70d99219e765886690935b9c52a88cf109123962bf8ac92eb6222a46ec0f70935212625d8849193d22063d692a890a70f54a6f47958cb60d643a1428d80e629544298795051a23744408ce91b222cec5da83cf076650bc6ce488194aa22046ca48dd851a01cc52a8ecb10c208ccb3f88678d2a42e2146c07314aa237414682331b222cecb798d18851b295414680ab10ce3e9a146c3d5076e5b5c80392f11b2a39b424f90b10db242dc6758b3d1a82346c1d9809127ba24141e582c10ef60a3246ec8dd00e5237e80388de91bb3b2c1ea92f10d2a02d485c4881893e2edc59e8ceb012202dc4824867990e024457847959aa229546b0849f19821e544338b168f2b127c2bf85b510e221d49578795261e3404ad2808b2ca2355a433c091120a02ec6ab477d8b3a1df473948538eaa23b2424c691109243d2425c141037521263418c86905f04fc05282ea8f4f02e42d193e080e72aec0398ca081f30f146a040f18e8a4dba039c0f100e602a452a8bb701f2219a3b6c115004918c607c8bb682a302e4245878881f34aaca3b8d9e81530f245db407380e603c452a8151011a23f459e8d9525be5892046c5910c6101ce0788a5502a2023403988dd0f5a2004054943b19a502a63308c4480e70544078808d14aa02a407c82ab16c20a8c647402f80e600ba016c07300591da603988808bbb01cc2ee422580e608923b0c0730ed1002e039800a8d9301cc3b0449b80e6212a098c073109103de039876c815302346ca8a550b122bc462283c7055607dc0548c56811b02346ca8a552c4a1eb4400866106c2236c5ef408d94aa023407c82ab01ee2e8c1518d8481f3214c1d68b7119b651dc1b088e481ef0aaca1d87ff100a4aac3ca80f9052603da07ccac905462cca07bc58910a61b241b0974103ee022c5d7944516fd023652a882f19d602346ca40b58e0a3692046c0732876200c3d288050f2a1624155967d12262404591836103ee1c143d3849b034e03e407b81070052023405a81310015244e3d9808b01f235f2429c3c9078e2dc2417c3c7078a2bfc65a83bf1055056e05d869902b503c655d882f01e2358a1bec3d3076e0974a1e8432852733ac9be8d9e81e32cf40a882930ea603c41be950d1a1e1ec61da951e86fb0a4c0a88b3d01e229549ee80910f621e541be8bb71b3e02e424580f286fb0f4c3a9860d02ba5b54a8f88b7076a0cf462b81211c4d03c60788d9483c34aac9be8d8481e31d4c52a93dd01221eac3da92ab118a0df45db81e1076616341f98853016e30cc15380f086fb295404887530386169c1ea8eed0c1a5b540558db92976003c04294b50faa1c547d181211a350786489837d0b46336c69a83cf03c11b265b8965117510df6b06937f19690a3e1478e448527295459e8daf2d6636520adc68309420abc0ad86c906fa0de41494905a54637c2417c15114aa24146b1882f09b203843a98bb712263fe2417c151122e2edca7a83d3011629546d78d951b3e162434185a3017250c4650882f04ba4cac9e686971485245e52a8bb701c2038c6f08ff31227))) (q (ReplayFast.packedGroup 6 0x444a3cec0c511f11de66af8b1b1d1a2a8a0b7c16f126e2e2a0b7c0b901762db2023c16f0ef2258474f8e9d259e25541dd80470b5612dc87e891f12ca5bb444b47798f3a011c4aa979f02de0eec3bc979312d216c4162886f10e221ec95587ad0fba25b494e811712d614e40c083670de60cdcba982f88ef3011c4aa877892db277c4ea937d13a125ae4b5835f272125ae1f4976f13d125a6bc9979f12d11de6aed90130ef125a64b485b08ef35e7c4f18a4f146a0eac2cd877892d321ec3ee89e3112e28d24b2ca2f092e28c24b0c5ab0eb1257e25b86e892ab16ac3ac894f8b5612dc40a90fc92975edc59b4949878a2e224a3cdf7174d24fe1e38ce08faf0adc1558cf0895312a424f8b2c88ff166c224848708fd104e68b958b152d05be023816f2f3e1f5c51b8a27082628e23ebc16f2eee1f5a48fc9dd091a277a3ebc04702de5e7c3eb859d079216cc43d87dd2cc65e7c2ce83c913ae0eac70b835f13f51f5e48f804702de1f5c407c80f25c5247e023816f0fae27ac2da887b0fba225caed8a248faf5e7c4eb89d113be0ea41aa859b1c2e0f144ec416f808e1f5c0b78495094a35245cc80ef163d05be023816f123e167449f85810b6621c4957851c927f2c144a38b14923f05bc3eb8b9482df011c48f83c901de16d47bd887b02de2c2248fc91f0b56011c3eb89490b0216d443887ad253a1d6488485391706048449f494995862b1c4a3d5b12646082a077c58101dd24fe55897b714d924e621e90ee926f02dc65e47d7923e13142d589370a7205eca008d0b0fad24de3ac8762923f20542d58695123e2394497c759223d247e2da8871255e15fcb188df7123b1c1c68b46238c4609da43cc17b0b5221e4a00491b807e4f423b1d5db06e30dc43b190cc922f245c5294919a4ca1acc934491793c65b8451649138e6e49c2482d41722ed010e13c8277008617fa481c3bf07d523e62ce973a91db021c228476391f21d8c47648f98ec623e2480c371219923f62ce8b9e91f30d841aa8a8e91db2a641ad8cf291cb1c1c3828cfe91c717fc13c48d986be0a941f4478d940a197c523469f8b36293a023c8d91d42011c059c78d1ea5011e46c804701661a7c7918f0d1482238c4fa469f9482273c5268a47146a125c34f48d98166011c46c95d52f2615fc47248e78aba523a46cc57f11b23c8cbc988e58b6221c49578a411bee294a023c3bf11ce07642d5875901662394473804700ca520c05a95a491cf011c03283bf0aea16ac3ac854922111e36ab293fe808f1e742d5875901661e3429c804711cb1a54472489393e237dc4f64047808e437c5268a53081e291a3c6c0b10b5602cc2bf8549098a3c3444988e70f1a1c6429a85a92d25239e5208aeb1459238e7568a2c8f3b16ac3ac91088f1b02cc0ae879d11c504964e78a53145a04943c648e59452447a3c6ca530f1a28b2471d5c713e9237e162833a91b329044e78a53131a28d246acd5b0176331a1bfc37f1c15137638284dc808f3d7402348d38bfe02223cec09d0f390cfe4678a9f067e2a5a467c34706a633ea445c8cf1a2521962178576902b129424a849f1ad51e76052818a8f2f157c04446c9803a1334a8446558be211449c24553813a04b225dc2b11cb50c3e0c088e883f321ec0b7c7dd2cc504b60bf8552816b027425d40b3816a167432a80b3025a3c342bf85b110e221ec95787dd10ca37dc55b412d8792222c2be8f7b1b1502ce05a8655079216740e485ab0a0e067442f857f11a60b4c0a094832b4a1d6404e9039004a01240bf905b020e57242d88eef016621bc438887b21be1fc495787dd006204b43cb879d0d9205bc0fc81fd0692205418748d3816a1954445c3c90b3a5edc689886187523c0a32ac0b50b3a35542be849f0b6621bc9558e73198e21c495785ab2c5a070428e92cf1a565a346ad451d9aaa15f49878d04816b02d45ca8ba5093e15f42da8871255e4c3c5c18f0d1bee2eca05ac861016a1474b02888a8a3b218405a95db0a3a576c1b885ab06c258ba28ecaad153e2a5c24f833f07521472240c4510be217a439640b5abb621842d58aa31aaa34ac24f834f016a357c7868371096e430a05acaa31aaa127c2da88730eee1e9443892af10de4cacaed8d2b069e15f42d588d31a0a58142f78d5b198e166c05d80b5090235a434b87050eb21d0c3a486552d99234e5518d2b069e04940d3488babb617bc809857f11a6404c1d6888b19c232e42cd83471c2d222e1d682ab28764ddc403859b106e222a469cab1151a166c24a82ab2f15233e69b83411b3517be2d483db256e07c40c285ee90c30efc0ec8861172a2e945d9849f0b6a54d4438486190be0efc0ec95d5119e21ec3ee886111a6235423595a5013a016401248d5823650ec65648d38b56355424f8759096e43f2430c3bf03b2233c43d87dd2ba20f0cb318860919f222c2cd8963132215f46c7488b98f6362a430c3bf03b2357c6aa83fb1ab5155602f85308aa705d40124469893a15f43828683272e22fc46088c310a220d441b85ad0aaa154c23495991ed120e64d686f287f7166c2438208816b127c2cd80b510720fea424c6991561209e2d483d503e20614b3781c32c0a17fcb03931d05d6158417447d1813a02242af866686830d0475146cd9a16504a318c31d01e212bc14d428b802e00340ab42279ce6) (q (ReplayFast.packedGroup 6 0x2202023c3cf0f3900ce098803319ae0f1c4718aac806704c40198047189632541e383290332576c0c64047826200cc023972b2bb6404caed81990afa062c445818d8afa166c70a833f10f61f741d683e4806700cc62583ad078e1f8c5434033937a2a34019893f11c500ce581857d0b36385443d87dd10e24abc3d6886f0892011c28381bd07564a74bbc961d1e7a045c08c808f2e0e58c46bf882d0d021bbc3f2825b05861fdc8098cad031a3c8c01980d1088526f64de89f1878e238a4eec3ab0fc526f655883c70afa166c1d6937912370a9453d48e3875a1f8e1b097a08f8f35fc6a24797854a4c6a194ca1905560ca23bcc28522d5126e1d596b4826304c42d5875909361d8e00c8c76893706643b14443a55e260c33e8047126211841dd821111c5094e34087e5093504c66ad8d55198e11242cd857f1546141c70a887110ea1eb495787d90ef22c6c4bd84d3037a260c95d904b224e1a04342870102321f6c60787c702620d8c32b820f0446094a0c5c5a90f2e110c06880cd0aea161c1c3809f031607c23cbc1992bb60cfc54f8a97156e2a1c38582c1077e028caca95508bdf16a426284431ff6034407e858688d7118408144438b2616a4221809f14e106662d4846b0332027c04c8825031607ba0ccc5a908d617bc420818b104a06622f7c3bd02960752194c7e3150d0c563418ca6859b30f41578c74844f5cc463b4199a56e0e4c3cb8a70824b0adc7ab8c4880c30ec40cc4019808e018400c954a807f09741664019808e018400c95a1003e0f4c12e8227076e049401f836903023b8c07885ef09ce38d448d8275074a226cb8683290fe6245c2628539293100fe023801f00c2049400c8ec12b420f4c12e83b7007e4eb4b8d8315074a0b44411c5e30bd609744fd956c807f011c030801f00320494ad083d304ba0edc2e886a30da2277401f93188033011c03082270032576c39289bc8033011c00f8061024a0f4c12e83b7104627c4b4d91f929ce0bb425793610032018c31a49f1808e27c403049fd876e26b2411c12507a609741db85d10d461b444ee931904ea208c176969a9047097401fc275007e5c64b4541258bea208c8de4061844e011c0928ec100c23b2cbcf8a2313ea5ce44e3ca2313ea03145274125808e089c09289c729fa15fc25149c7824a271c0234881a55e22024e3c3d503ea16a40e183b716d659bc1f896072d0e17fc4e04125844e04944dec9f5104f21645164125844e011c03085a90b06273c516950d13c501861138047024a089c02380612daa0f441ea882680c3011c0308227024b3b04bc98a49144d01861138047024a0184a7e88279492128e50689f480c3049402384a3044e0edc0e185a907aa2dacaed81f12cde0fc4ad58827138e26f436d8e3500c2515a493c039124d0496113812493df3b3c93b4927806e249c89744bda386461c11f914c8947089c02389fd1d82281407085ab0cd6128c25e8fed21e6197c4f74a29876637f24fec227008e4ff45b589fc944f16c4511886f2556293c9be89f4944b43cc84f824721612206aa78880941b28d4bd589ce93fb288c52d8a4f13ea206452649dfa6be3aac13a494f846e558c32286e2804339c40104227844e253a4c0cae1130237c2232c7270e521192265c4cb0a612606611809115c1241e2cd953e8b6f17fc13942cd845e0b3448383a4844f089c4c080471c0216da4c0c047044e27642db95a11d820f4c12e83b70b562604b8d93ad12fa4f344ef82d10bc64c0c4fdc21b0da209d24c0c5d12c8e226a2dbc047044e0f4c12e83b70b5627642db84332bb653f400f89a72e364eb418a897d27d218c49e6802b0d161b6436a96ab102a26024d3c5d111360c5c4ef45ef8462269a2dbc047044e27641e9825d076e16ac21985ef0eaa27c417694e723f216dc9b045ef844e011c12e85ef225e27c61b9843293db2ac469b857f2f55246e12e83b71235277e4ee86a30ea927761e9825d076e50b41d286a50da238d24ecc5f50f7e208e33e8dba859b0b34118882293af4c3c9cb870516f9274605d8b4c93830bb413949bdae2e428a232c31b08c926de30896ba93675b7410d49b1873204542ff49af955a2e94bd58d3293573a445704227808e26ac11349ad87aa3b04aed837307e1089e2d584b7044d12962f19304844f011c03c8ec1076e401ca76949f011626bc24a84a5135a2e6466582a7044d26bea7690b11fda427c1428be5048a08fc12390c3211643cc1b596c0935b12542528c12935703847608078934f1ca419b49a594ce4b8c54b44cb89961cb24d1c25f0111267e01d803709f9266e02d805f2a91265ead88b82932b56c45b44993a61e2bda4c7d3db0a591a3613c89610d192636a0b8d0b066d262e19988e6930f061c0194981a73a43ca030c39900c1246e98c891b04e924e64c080b7127126065d680bb16e907d600e80112de207d24bfd6c304f125f612e83b72aaa4c624bcc5672a9125d62ef905c8df715c437d497184ba52c403a80392c9d135e818910509ae434a4b6d1b512d6497435d926692d71adc360925e92d307149ac4965aa0609da357c6e901be1aba4b0c2790c3a09ca4aac00507491bee2b786fb074902d601280b5011124e605c8ce08fa3097c3e84465ac3610b2057c4490afa02bc97e8464926f1e94b2a404792aa011c520491f9272) (ReplayFast.packedGroup 6 0x27c42d58759219a16742be85b110de21c495587ad15ea0ecc0e7819f253631da4f8c033003e253c19e857d0b3a16c443d87dd15ea0ecc4a08c76929f16ac3ac8e9d1d3e4b3c318c377219a07d646b835727e5007e318803307a607d400f932e8c6300cc0fa863116ce1f9e12e87e7129d04ee1dc97b102761882318c1f5006615f42ce87c110de21c495592af26fe18c49878cfb0fce31aa318c3d329be0ee42be94fd0c62241e9878c5c8fcf028c4e04631814618c23f0c86f25564dfc63547c18afa16c2126c3b30afa0932377cf3d18b9130e437887125561eb49bf82d99e7a33ea15ecaf10e4a2c3a107c08b138107d601985ab03ea1d54aa5951f076a1a4488b868305b2543457941f5806607d457a86b100660f7c073857d04fe141c0de83b32b02543462e94fd120e166c2248487059a449caf388710dde1eb49578df1039e260c08c846309861f9c3f087c1057a083c856935f2105241e4838b5c83eb0f4c12e8433076e16ac0fa887110624abc9d98b372b62121c057840d161e47e44e0808b1e8619f49528a312952376c2b18e85265a15224f6d4fd161d07d60fa85b4935f040c01a80ac8c6309749b091bd12c2000431849a595be4c3a234cbbb07725cac2348bb2932f121c5d649958516518a4c9c59b1929263e0af834f1799253e1dc80a31286554c17548dd8b022cba316c57f174a16744d785b110e24abcad894fd1a21023e9fb90a28067023c66b8033011e18b4aed8d8b0b3615fc2d883d50b5207c40ae88730f4a2ab4b8a8d328c5b023c5d2857f011e0f3c46e8d8a85d303146c5408f93e2023a0fac487175a121c2be859d0b6221c44d08b36811f023c00c8c4b129e023c00c898f0b5200ccb3b968707aa07d41dc81c1003218b4b0394bb2a460bac042856102ae0ba4a6f498f8b6a21bc955898f26fa2d9a4c7ca110afa1df45ae494f811e006405585ab096e2a447d6490798c25eac54146858afa16cc43892af151a29fc9878a988d032a94536458397065b8c5dd408f920e00cc2d58997011e2b642c183b5200a15f45474583931e077c2be8b08811f265c4838033154e264c2c183b5200a023a112c68b2999023e2da88710b562e248848a6d0a922d9c0478f0d1599023e95787ad1306412c6f892bb1262046433e86810d0a00a4231808f0e024d7c112894f22e1160e4c985b510e24abc2be8b0b0b065b5c58249938afa16d443792ab26fa077c5494907932e00cc2da887113da241c4c78b7507aa16a40cc8b6b03e206146258b03164620924c7c5b510e61e9443892af132a0f542d4966f03e206140ae898f29be1884546833d25920baa4c7c5b510e24abc2be899313fa29f2483c033132e27b42d589a50b0606647868eef173a15245d9840f21a5160e1dc85b510e24abc437932b0afa16ac58583d50b52160cb3b966f03e2061458385490162188423f890703b6108c34b8ab90aba263a4d2c033154e265c4f685b510e2269459083d50b522dac0f881852b56209459680ff15861b545124b2d95c22f4c591c21112612c861da85b510e24abc3d68b8914da2b345b38983209637c495d808f0126046449888810d021a14231870126be084411290d30bfa42724d2c5b510e24abc2be89a515ee0edc4d68b0ba61e2e0a4f6c57d03be27b4584ca7f151927b62da886f25564df44f64af196265eac53349978066576c2da8871255e2bc4a7e899729fa16d443892af10de4aac9be8b07ab62344a582c9a515ef2bd472e8c5c95e316d443892af006653f4ad88cac95d716d44388a8d16062b9472e83b5195929f653e8e5d18752b969578b032b62312c4408cac95b3442403d85491e1a0dca553c01f154d29be5378e7920220a1c8044ac7a36645e412291ee958742c487b8287213d2ae685990a1050e440a553c5ab096a43f2552cacd1cba2e0a4c7c98f0a552a66a7e8cac951f2a3c5464a9395622eb42ce97ab0b6234dc43883d107e61eb49978d131e7a2cda548ce2b14312a3e53f8b0307e639746564a898b360b3253fccb92f562dd2537d1b722f60a148114a63951a2ac49be8a6c946f26f45d24493833e124a4e3c939138d02d62ff80b48e370714b804693879a1c6a200c011080117760d68692859b15f470a403180625152028c0510bb9049616680e70249241e243890692d71b0c4b545db875e176a425c36b10951f161ef87c48fab0f443ea45fd80ba17f24a4c3c9129125ce00c80728c6b016431a460b8c1625ca4ecc0e713b12706219825d07a646f41db89c0929b0eac74a4639879225322fdc1a90bf5177631c85dc946338d4a2b4a2f869e1cfa464c19d119118a61dd8628944f168470e4a0d878e0f245ba49fb878e288a019c9fb1b1627ec019848d1ae127ee01989f1892e121c6bb49bd8b3a20562bf8814927f15fc44548dd99ae0314479488b875a385a40ac3ad0f511f9640a97768ddb0f1c66b449b8b020eac70b42a1868e126a0c6c18d1a9a12346a3418d892e0a82019c18d0dda00cc5468b750afe16742d9887b0fba5dbc1ae8be48f3b0acc98d46ed831a331a221d2bb0dda0cfe6f889830126023c340868511b90ca62cd8bac84c30eac94e819f1281063613089f1031909862bf8261006657142d9886f25564df46ad426180662e520c6c57f154600cc536973d018a2ac20c5c25f04c21142098c3bb06ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38c34c8af514860edc05883f11da20c8c84a46818afa16642d8868110e1101634c8a4308fa449c0588509212a00ac9ed84048d97083c02b857d006636bc6b18b3d093a0f546cf859b059a21c443a8ca10f5a22841db8f3d07e2346c1b2871d186633ac6f086ca8e3b0f54351c25d0885083e02b857d00665e5c35185b1041e21c458d8d690d034abc40d420faf2e1a0410784c3918e2e22107c57d0b6221c43d68def11fa2bc43f084c306f229fc10781d08d035e5c38e8bbb093a53f4340471d8afa16c443892af0f5a37bc1bc93470e072d0479e94fd1a3d1a8ebcb857d1b5e358c59e8bb71d7221bc43892ab0f5a4dfc79e8d4129fa346a34ec93d03dd04361ec92b703da156c086463d927a4492316cd131d8a366a221c0d52d1e3772209c16304471c8c189410d8a8217dc0c1862110ee00dc0eb40c387b2088c95b405780ae00cc2d580c3021a104a177c72f05de34aa086c443082e37742ad9125263a043402d862088870f4ca6f833d0fce15f4bcb84430b6221cc3d28b6702c20692221c7e71941030e02b80330b56030c209cc772e5608863ac88168187015c2be80330442104c65085990b6221c495788e30185109e3918c6a88270f540518f1f05d6156cb3b822383e2033401b8012844315f42d59797044616c443892af0442109c397841314fd109e2be94fd16160af647e8c4a84435cac1108543032a41540b181611711088e2be8ca105e2088605182eb2e560f44a7e899529bd015e02b803304422c6c111806715e9088e2be8b3d159a1ebc15e422180ae15f4019822103860f6c06a82232bb216c443887ad1e7a31dc682825d267247e41dd8253a9ce12ba111c22100ae00cc0338ca1192a121c57b94fd01871cbc06140679bba105c2b480d507b6070c44d933906fa019c351823a8443015c2be80332f2e08842d88871144a31da110c0332f2e088473188710f5a15f41118b670dde30843f04223876e4eca110c0332f2e15f4758885d05e1015e01982230e5e015c59e82ef1625015e019822300ad030e1778c6a80af1cbc129857d2e5221c495787ad10f616640de872f00561c8c65c871f12de34dc82584491806046489384430a12143411080c300ad094e0de857d136a35041d995810056367c390871d0b36112424382cd224e579c43887030f5a4abc825874f0232094a209c8fd05de2e22178cd412f562eda111c03304460bc42be8ca12e5221c43d68c7729fa1bba111c0330c5a088c178cb3d16361ebc4f6422387b2070c2be81bd0826358caec897b198e5ca43d783b3049a21c468287ad255e24c416283bb110237c4825874f0e9a000410883a505e2046422c8701181e097c8938603097e26c46ad8049067e1c7c213865704461a7431e4413a9fa104c342c5991195104e2be85ab1d6216c46898871090e0ecc3d689312bce104c82587f30dfe045c280c5470a0118b62be80330c5a2cf458188fd159918b601997970afa1a145ca8eb10b620edc5c1862d10e11a1601997970afa1a142d889a110e123f61e78dee8d0b00ccbcb857d0b6621bc95586851ac65c9c66346858afa5e5c2d988710f5a3cf41db8685079e37bc68d862d86ca2202019c01f00662ab2249c59b11f900ce019862c84c30eac2c0859d079216c470b84932ea100ce019802304c2007c6aa8ba5079228da1a5c34b03490986130862d8032007c64642618066008c316801f803e2504130401f92821f944cb8941003e00cc00c85a907b631ac1a781f10b6a05748018872937b166c6ad4997abb6007a4a0c01f0b52105c01947c18b360b3417dcc6b10f60f141a393f8833f21c4544401f833e007c536419f803e09840cf859d003e00cc55187c1079221bc43d83ad25561f744a097b503ce0cf41af8a9f01620bec543419f833e007c130c019150d067e019801f0b3a1f044388a87076e1f9c9d98a66803f007c130819f003e241e00c8b668a3b0f5c9de419f8b56007c483819f00321d64884851d1e1a152228ec87b0fba21c495789bd0a39241e43792ab0b3a4dfc00f8019120e31aa471c57d11c5241e2be8871255e238ea7e89068ec708c41b9419f803e067c130c7c118f65e4a0cfc01f00322d9c43d87dd10e21eb443792ab003e00640cf929b04c22bd20cfc01f0ec6007c0cf8019090e0dc624f8a10833f007c2ce80190fc253f457b401f803e067c1b889971292238a0cfc19f06e22a0e4cb85b493af0f5c0e083bf04ba028c975896101e2139c25792c2833f21c49578371033e00cc2be8b6712870f5c0e083bf04ba028c4a192eb0ee60004137867d019e034c96782cb004a3a844eb401f803e0dc45ca4a7d819e034c0124a31800200fa4dec3c9129f102462e437186e20f244de477387ae07041df825d01461dcc07889610d350dc60cf801f18ee00cc2be85ab077e09740518943129e1d640ea837105e25eacb9a90cc944b1eb458d8f3d13fb4ecc1dd8d04833f289400f8a7d033e16ac3ac8a312199067e53e819f13f929f6512819f0b56007c53e8759170a433253ec19f003e16742d5875906e229f4437887125564dfc0988b1294fb16743e04a25833e007c1ba49fd8b3a1f843e0419f8066007c0cf89fd144928c61b08b58944b16acb1687591d3a43345b392cf03e927f62d5962d0eb22d9c74e92cf06ed27c663b961d1935067e019801f129e) (ReplayFast.packedGroup 6 0x3e465085990b6221bc43992ab0f4a39440c18b6714320f6c06a81ed256e05742ad91fb022e0d840d04183a0260bc463540f98afa233c1d680f900e628d42cc83fc81f3060c1d688cf0afa03e42cc8e17078a1f0469b40f981f235041f287ff100e4aac41b8e65176e105c6cf85970599060e1d688cf0afa404c65085991c2d030e2be80c303060a4c0398a3505e316641a385b11c2e21bc1bd87f11df10a4e1df80a3052616646f785b110f61f7417882fbac0a3c7c0ea855b0272209434e42f19afe2e22149c0a3077e350417883472c0a07546bf81170272200c49b88408187060c46780c283070f0c1e2901312921a8c51a40c38afa030c2cc888a8187295468d972b0f863692054c04900ae15f401980a901860a4c65085990b6221bc9558e5114322d9c06a84170a8237742ad856703061bdc3074293815215f465085990b6221ec3ee8c4b0f2e2f4a061c03300ae0124054857d018616642d8886f10f64aac3ee8e5114320a4c0868b668527312c1e3894e81873284054c57d015216642d8886f10e221ec95592af0fba3944061829313ea28143cb879d1446080c52d429385b2250c14942d981460efcb02866703aa15042b081390bfe4ee2149cb750f2e2d4a061c0a90afa16642d8886f2556394443892af01860b644fa8a2d07525b8c3a7829314b50b664eb877301aa160a061c0a90afa16642d8886f2556394443d87dd018628b44fd84088187030c20483c72e561f0c67340c381460efc5c1866703aa156c06140a994aa028c46580a905b2346ca228da5132221ec3ee8c330f2e1e7467589d71b5d02a647780a901aa1dca16cc409100e20dc1668d9e8093015c024849f0b6a21c43d6962510f61f742098ae08093015c019804905b22bd41d58ca105f6398a16cc03300ae012457a8057006601246508a1900ae0eac2be85990b6221c43d681d1253a045c1ef89f10dde06f443792ab1ca22d9c957932b006616ac4d08e9b0e9e1bfc22c912705b2312c3ac850126be035416283d906020bfc1c5840705321a5c64a8325064611f4284850b20fd0b662cc84a2809315f402482d9067e16642d8886f10f64aac3f887dd1ca216bc32b89e3159a2c0c589825d07b603541a383c502c60a64b5a821d0619195e1d585b110e20eec32b93b32025195e2d8887b0fba21c41f2835d068e0af22d7c5990b6221bc3f883c709460dec1d58ef91625128e1e387a8867f2cf407c8d41068e0eacb5a880113421f8a16cc8cf067e16642d888710f5a128c1e282d91625128e2d8887b0fba102470b83ab161d0cfe07c84a2809316bc340857d0b3216c443792ab1ca21b2c43892af058a01245668b0313120eb43a7867d1c6901262be85990b6221bc9558e510d960b141ef85ab00922d4c5f2962d131101261d5857d0b3216c443887ad03a2022c43792ab1ca21b2c16283bb0e060124176c3bb04ba39fc4c44049877615f42cc85b110e221bc9558e510d9621ec3ee835d0e060eac3d681d1011646f41f283c3253a046408b81bd10e61ddc957895d15ca3a6c3a789310e02116410882ed224e097c25f86031362012419f871f0cae1d02381d3b316e91b2e1e388148d030b1452a8b3d04c22edc3408ceb1312035478346818d02121c6cf4681878e27722d7c3df0b561d6431844a39a361e6459e449d8dfe3a6a209c35d11b510161cc838b05f90d2e1d68dfd0f8d0af695783ad0e9e385c33e833d2f222b52149c67d007d015e01980570b561d640d2403f84ba0f641df81c125d609d471a809d007e0e9414c80d90f9906962a3910880af015c019829300e60af4019857d08260694a7e872f0056083e3918c02834b104c2cc85b110e61e942d5834b06c60694107816117120d94392840516e90d2e0b1834a88d31ebc67d44138b3216c443892af10e61e9420987af17e9104e1b1820f034a058458542bd8afa00cc14982bd00e50dfe03988c714690af62cc85b110e61ddc3d78a2d057a0f5478694df29fa294c19e8a350e46567a149c29306fe2a4424f8af5135237c21bfc57d052625cc24f85990b5e21cc3d288710f5a0dfc9ee8b1302c60d2c4c0437f852625cc2be849f0b3216bc43887ad06fe0edc01985ab06ca1c941628aeb135610161b182a70a8e465a1bfd3dd0f5e2c3a149c57d006629541498a18857b27d425188fd0e4a288a149c9e31cc621c43d68f3d145a21bc3f883b713c64ecc4408a23067a0d9450284131469083e0d381a5022e057427b40578066015c10782932bb2358c6b48d5b0afa12742d68871089231dc957972b1abe4d1c260837e85270a4c2d58922852700cc2d582930afa1014340849d0d9629fc47e846905791b2e5db88f51a811a066a297ab177510162d58222857b15f415e8b6686fb0f540518f1f05d6156ca6f966f035607c2086c0d50219088e1e88256841f015c10786cb04462c6c3408d68844700cc1be8223118e2c4a111c37d0afa16642d888730f4a21c43d680330446377438e815d0dde5a6c19e81a4844715f42cc85b110de1fc443887ad044606f40718721080a1c0a390c8c719711016224849d0afa16642d8886f26561012381c8c71a6d088e1ea8d451682058c79e8d1f194e0ed438e83f1187233c419e822286fb15f42cc85b110e21eb4437932b03861c0c3408721082e37742b4837d15e91c8659b83d51606)) (q (ReplayFast.packedGroup 6 0x4b14ad2809f0132181a3d4c06f0edd02960528cad014a288c0528c4b12e616641dd87a916060eb43cd8ce703b21f7e1308a8c8f53398c43d87dd11c22f921fcc7231d6502960528a2d05560fe443d87dd26d10fe6052857f12c637fc68340a587f21ea450c80a5003201cc2cc83c70fbd1cceb4387328fbf20544e747a987f20eb4bcf83c7143225cc1dd85990fbe0a943f089730b320eec1d6979f1d0224fc438833d0f511f863cd972910e224fc957833d06923a6c44082bd0dfe54f44f047df8b320eb4bcf93768f5322043d489c487f30aac1ef83f88f8f143c87747c3910221c2052c1412b4a47ec052809d0ab61804b5681ee8e2b00dc38a47c18a7237ca3b6c06f03661db2172d5130e1604ac17247a782e65b6205fc0bf00960852355c3d90d551e861c481148f3b003c5404797acfe48123c4c0a128c90cc629283308eff36c41598c368aeb1dfc2ba8ced054a30d23bfccc31aca0aa4605418b831615da3b7d5d529062092303c6010aba156c0f881ef07220344412860702291c8629c84c50d451c7e18693548e3b033caef470387122912176c2cb026e557a0d0c12103420bb414946efacae33ba176c2ed0f411b2e1e288cc8d8f1cbc43f8d42817b02fc05e8cdc83fb0d540fe45158fbe0cea04ac515012a5782351c8792ba91a764d986e48d2708e419d468184ba3c022e8c3670ba117de12e85f6816b028c412884102ee02d232bc13f03ad183e03684608bef19941ed84428be701b401245d1858a5a822dac53f0375160e09585828b5f0d547264135826a051401245838e123b4a2bac2b3055a2f82284c3490d2507f61af8bf083f707ec0fe87f68a0329740b68a6089bb5d1ca0586ae8947130426e4489842200921c1c46127c90b8639191d084df167cae0412f8b3e11242428e2281eb1b644d7409381ea2af40498a87025e1d4caa5412f825e2ab20a7c7532dad04be09783b70ea65b5cb6a839314ce298c2c587b907661eb495781d10116553413c412f8ea65564b6a83c329ea022c315826f139e271c558848b0b461e22049cabd150e024c551812f155904c6b76976e825f04c44e78ab1025e29b40468a672c4a1eb440088e114f504beb1092ab0ffe04ba098c7ef2ab229b453383c92d962a5c1dd93b3100204be170976e81272ab40498aa282130ecc5df4093957a2a1c0498a8d0b120f1c4e78383055616441df884303ee0fac55b814f152d024e55e8a872ab2299c54683c70126022c1708eda81270f1cb658a9705c20eecb6581bd075a5d04124894d1db60f9433e87010126200413c87ad0262096475e83050f020424161876f025d11de19e824887030e04218445386be5d02203c5d1279a5c6c4be40c38332030a180c2c506010ff601592e722090e0e5518a670cc2273a1c0c9bf061b1924a0b829c85c30d7c53d420791ae0d649f940f5957a0c345438aad157e03d4103826f8c5629b2103c26f05c103d610386830b1209bc1c094f501162a344e782af01e90e0653396b3139220644e64207870229b43158206870309bc12e83d30d0616244e796b314ce53d404589cf03be4f3455886970f4d0b864e796b314cd09be5568abf2ab209bc3418a67151a206c4608ab11142122434c86c70cb22aaa137d559040f10cc19e825d07a61a0c2fa83b714ce0ecc40d8f97117e022c3f69319138209cc54b820704de1c1c170437b820e1da21a5c33d2edd0cfe37f8868861b0c3455e8aa3155a2afc1d69347118a1f746588a8d067e0f24536808d150d0cfe42389cf2ab22a1a186cabd15462ab45338abf10365acc46289cf0fba32c454687ef14da26e453d42f19d26353a149c2931e790b7e16f8f3c85db15343bf42d98e4622b2166c57f2e0d09862bf826082ab0f34391815484c3098401f8033059a3654b948871255e1ebc6fb8d111e1a363a166c03f1aaa00cc01f8d952e5221cc3bb82cd1a2209847868d8f0e0a28bca7e8d32859b00cc01f87af1b29098601f88dd006600fc1668b2f075a09846ca85992e5221c443d87ad0fba5de479e8ba51a2258d469982c501161ea437682ed19190b3601f88dd007e0b3416c8d5505e22cba17dc26300490bc6b9488730f4a21c495787ad20964aec08b86ff1b1234cc0b1971485bf04841ad899c85b35ca443887ad165e3cf468842cd806600fc6ca429382422672101cd25084a34820c1c5410bee03342ba858708ee0e2404f86210c06557a092c8b908a622fa07cc263135d030e1df80a305b20bea057c1251ee902a61b2909080af0de46f64047890e011a01fc03f00ae02a424f85b510f61f742098bd28093098c28e403f80ae02a401980e700e6127c2da887b0fba16642be8a27009200fc06180af01f2080c1a540f981ce01cc2d581951712058c786854320a902be24f85b510f61f7443892af10621fac4378599119e02bc6bf8cfa815f0efc2be83a90a2610241c083830f863a6c3a78d371a7a1bfc33e8449015e164c89e882d081a081c25f82df0a05030e0738073093e16d443d87dd10de1fc42be8361202616641f48e1705560dec77c8cb8807f015c054803307be039c039849f0b6a21ec3ee841310e24abc2be8a27009207042d580c32c8615f45a98bf5007e0d4c2f9403f987200fc33e97068187015c054849f0b6a21ec3ee841311ee2f92054c04900ae15f401980a90186) (q (ReplayFast.packedGroup 6 0x1c968f3850f23e50ca62ce83288c175dc43344049838e0122126cddd02ee05c433280d507b601bc126410787b60a4439282c502f21e3c1b3817d27ce08c4ae8889d2bae159406b8135022a202c01c942b05fd00c6083860b102600c2392c3db052257443978427884e00aa148c7e105a600fc2d582910e4a1d64392962d28b91cc601590530a1e43822cdc7311f31153611888de8a03166c5ae429184c200cc1488aba8997193c2984385ac8a0a7217dc6c117a10a46283872f27b200aa129c3db038609748fc83bb04a6102a13dd4fd0eb1093617d968a80e301740384195899614b2060c16d04f500fe01f94fd04c2007c2838741014a065453683cf0afe0a4406084d304990a4628385ab1e1a150c82a816d153d0936126828382da5d420aad36502da4aac43797290a9a0552126c8eb14c215fc41e40c19c7e15fcba888710a0205b49578814807f1d0400f826110820294536803f0b320eb43cd8ab6807f0eb42bf84d3037e0f1c2cc8ea92e5224fc0e995c92ea21bfc438833d06be0a0c06081670f5a33243c08769057e4f7c52f401f803e00fc1da80a5052209341b58837070a5e5c1f88391167a3a445544291803e3282126c01f04c22aea0f0c32917660a445d6401f807e1edc00f836b0afa1d0405281e1079e20ec26f80470b3a007c59b83b3049a1e6c9558d9b03ca14e40a493888be717cc57a483b80321d0405281e10afa011c3be8a1083c3007c1b583b5120e137c9788391175a078454447b7807e00cc1b5874110860f3c3db84df0afe20ec29c814903760574ba8483b8b3a2cbc42b8d8e8f6f006464645f390ae326a174c06f0be507864388e91159900fe17480730e8202940f087b7007e21742be8047107639a4647485d878e01cc5b08e69159221745448ba8807f15f401f8a69008e2aba3dbc2e90e82078405287b7171d1fd60398e6918e11ede2be80471aad07861748741014a2e8c2ce81e10f050ba63db87f50e820ba42be80470b3a16c443d87dd11b230a2174c7b70e8215fc1e782e911e520f61d9859d11e65d442d8883d06f51fd63a087f50f6d215e1d9879a8feb15fc3fa48379cd225ca3bec49f0ef91ede05287410f6e20dc421885716cd21761dd83ad10e221ec773888090af0eec1d683c7159a215c1f2833d110221c454148579002201c4d09732908702945d2460f89360cf430748378066395401984df0afe0f1c00c974d26d2200440392af106e224c63d8843174120ee1c283cf0b3a23cc49f80c5067a323c3078b32902f031464a47f5879e23cc0628d5a8fbf040c02c80768417200440392af106e224c10589468f8754ac08147b7814a2e523c3c4df00651d062928cac8c1f0eec3e18e80823b16041e4859d10de21c495587ad2536079c94e97790252047401645258fbe1d041b583b50afe02945ba859d0a4a1e1c0a487f5200e4bc41c883c305fa1fcc37f94830a72183c0dd93b102ba19f43db81e48feb0dac0a483b525e20e44b4a47878b3a1e1c73487f48f0f167497883910f0e1fd658183b30f36339a3c3c36b076a5a72292c7410a4a02943ef874116ea1e1c7658ae30766281c2ce857f0b6221c43d68ded187d1e1e2ce8c43140e1e6c1bc8f7b18811d060528b750e820eb42ce83c90f064aac94d81e70f3615fc0df87df033a16c449f8871067a0d243d692af19920dec74d86ff16060ef40a0957b1caa32ca3a0c953014a1f7c5ba859d0afe06742d888710f5a4abc3a08afb07664aeca9286ff197e30f41dd953d195e0f34ba8837b11e51d0672a8c3d197e39a44b98a1d102e32ea1bdc04b06f6073a328c0b91fe117ae1b381810e520cdc32885308aaf05b43c34525803253f43f9447f875a1e6a0e9c57f03a504be1b48179200e049c1c48524814b0294097847f195a59c466344878eaa259a23fc12f0fbd11563979284862717acb58412f862604bc05284551a0a0f5476083b7200e0fc441d872f1a362fd467d8723043e06e48c24455825e3172189c12f10610af6b2f90948423196c1084291890e305a108c723069a0c4c3fa8740825f029415e84552ce21fac1088d630e5e356c4de8607163604bc2468d4a825f16042d6886f2656355469587230b56352c212812f08fe0a443ac919126624942108c21118ed115615e80a52ce21152288c723146911565208c7708aa25cc2c0972910e221bc1dd8d5b11aa144469582c506ce3a42288c85726561c8c6a584251de6155c2884455ace22c6c1de81d9148235546af849f08aa25cc63b48478d32356a420c2611545205e24f8454857b029413082bd15452056a928a9a857b16ac53d94fd153e20ec10f803315761cbc39185472309029605282bd19590fe61a483f8814b0af40528841102e344c40a82a517e9210615e883184c22a5a40bcb0f18ba02d62158f1f10be04cc2af80b4902b166c2c083c72f12121c68842bd814a0af43ef87eb0f521fce397802b19721c8c67547e3868e32e215ec0a50fc61fac30383df0b560af458987a9167a1cbc391875923b20a9457042bd8c0e1ea4397802b084e1cbc0158581078e0f7c2d58759217a0a9461985990e465ca415e8870884f109c65047eb87b20b141b38e308fc71f84061857f04c2299c1e3891b075600cc1f38807106e5ca455d47e184c22a1a3b7c59b166d08461dd876f2ba202841088ad28c0f) (ReplayFast.packedGroup 6 0x43f4376848d1c2e0d7c60e449789aa125c407468581fe575a0f0cba502b20edc19481e117064bc41b581492a8e579a2d6c5ad082a362a2d6c685092e3c2a0c6c6850b0206342d692f510e113560ac8627164e1bdc26a870916362cdcad08415161d1c263b78ae1159a0d7c1e4893e8d930d9c31444d5965e1b242be8b03166e135456646f7964e2cbc0ac81cf0ede15f424b8e1286a30ea415283508d932bf458f8ac5008e2c7234fd32f07263c02249c585092516be1b3876885cb0ebc17243e187920f82251c585094516762c29574844755641114209802a08220e5d763039505c61d485ae821b05c4086444b8792112a27ace690ba1137e33287ea88cb1d04655403f85a600fa00fc2d3003d09860ce826086430c8423241c5838a1b22104c01d0ded073e2fb80a482b3056410484f51d96073c2bf869f1902167424b85b310e24abc98784de839f073c560469f81de314442a8b5a8caf3b2c57a45f38eea4b8a2bdc0ff2c9115465c18b530e0e4c3c32f835915bd13d664d84df09ea16741d8879a8a4b0d64ba1445382aa33ea0acc15918ed0dc630c871282b315440ac84f50b3a15f4292845306e114962be81590a4a13d22a8c15909ea0f240778a0f18a2598c3ff92ab28ee320a1b8ca8906e216ca292c0ef14125edc629415989ea056475680ef075a16743cd878318aa4aac0a19449253605742928c5702aa3134233c2ed08cd14960a18539098a0764a2481bb07120264036876c8167050c7a99449008202ca289cd8b01722932280c551078a22c2270cd2d1915124e385951327421382225c3cf198d0fee2be877c85db05cc176415982b231da0fcc1f91511011e2be8046839f15fc0778b57039e2d747038a88839f2e5c24981cf1e15056627a815907f6137a0acc4f502b215f4597415982b2112a1fdc3c90b3a0fea27ac20916cd13561e780c5091a23e2229c3c903f105661e4859d10c104460ac81c502210826229850100e608243f284f51326135457a450188a603bc2bf8c5d0936286424f8c8c89ab16040778a19191a31743de85b2893716647094469901604dc0dd44538936114c3d780a488a7114c077866508d1114e229849b84121c846504453849a074c05243fb86aa126a104c20919350fd62b287a084130fec1048ec118ed08261fa80730b321f9410484de87f70f7c07785ab09be1a543ac8709223d0fd664d83f502e2029464a83fb191905c620b8ddd01aa156c2b3817702e2188437b865700490dee384837a87eb326c1fa84530af603bc26a87ad10e214044b18c948a031a7c4c844df81de317226ad6b718b90fd622980ef0ede0fd2265c3592a7511fe1b48ee488a7326c12680a515ea5adc3d6880110e2114c63b8ec10d0a2642229cc8b014a15ec23f8453113a165c2d8447fabb602942898c6a88a7144c632444b81de2c3a1fac9e3161e5df4104437b86861cfa16ccda51a7a074e1a182d883a30dac9e341cf892e12345cf410784c229b2077c37b0afe073c1488e5505a603bc00f85990b6221c43d68525079e5d4443788f3018a073c26983cf05a60a440ce8aed0766041a0e7c2d301de02945b3857f03a60b4c0778525079e073c00f8599052216c4ba8887102da4abc1fa85d103a2317a1facaef1bee2b9a0e9c2d3052215fc0778525079e073c00f85990a0e16ac2d8975110e205740b6884f03a6045c0a094d109462c420e7c1cf06f70b4c07780a516cd074e1b585b4839f0b4c0778525079e160440b88f281df132c0e7829101de395457a41cf839e074c07741299172230c955877b02510a0e3d6810683a715fc2ce82d30522134c0ce85b10afe0eb4437887125561eb494d83c90b3a041c3c1412983ca041e95581bf03ce07ec1bd40ef81de041c09484d52f2e11fc5af412983a603be148812901de1744962857908960f243c3828307ea5ca443892af03a10fd669c845317f90a0e1e48291258a15e42ce82830f0e0a4496285790b6221c495783f488970a4409485d1258a15e4ad0859d09aa137c2d8886f2556112a26fc7f505211356148812909be03ba225d36518bd0c5618a8c8c87eb37dc64b41d19bee318a0e7c3f518ed04a608385f316be041c280810710ae2b0208ec3c9076616740df85b12b925d44438804b0f5a4abc66481cf03a20dec3a6874f023a04a403e860509aa00bc10a8e0b111a112c22486868f6f25241f34379826a0be2105c59d0b6221c40df83b30f36332441e40ef841603bc1fa8a0a8417082c78680ef020e0fd41bc44cb820e2d9a1bcc57f16b216742d888710f5a2b9c9ee8c6c84170fd4105859d0afe16c443892af10de4aac14887b70ba203bc1bc8c6e87eb0f4c148836b076a16ac26583f48f6f082c2f9c59d0be5082e07781d38522041cad08b5881df074c077820b1e1a16741d68a490f6e0d7c3cd8a0083a703bc786820b0b3a074c158847f179511c63ac91fc84170a440778141077a0f7c0838b4308e23c341ef820a88e30cf45c282c52d2903be077979f08e21edc1af89f688e30f7c0838b4313ca0d7c1f488072f2611c2077c0ef07be205241bc99f00e9205608385ab0156204c3ac8fb881df03bc0e982b1159d204ebb68b5a8fc3125405c88f886f33decb4683792a52349a3dbc59d0792222a105c20b07d1132eb4d875884774c94265823a8ed30b140be80490269)))) (q (q (ReplayFast.packedGroup 6 0x8a600c85a1076208a41308e0519c509862c28dde84530064af98a2114a20d546de82a5140500ce11481d30066546c0d988b684532e5463b93411abe074c2c284c10b220efc1f581170b4206fc6aa82830892356a0e9c03f0032074a105c019017202dc66e41d38a0e3b8c36340ef80325a9a019c03303a603bca8d81171d9607e467340ef8066074c61e9341045232fa019c1d3006603bca8d81171d9607e45d940ef8066074c5ac8591077e4d041f58227171900ce10581d301de3b2c0198da9044e546a019d51b022e07e476580331b1d03be10580b703a6098405780ee84c34d046af82298b220efc1f58227822e07e2105c1d30416546c08b8ecb03f2294a105c1d3041628ec9a08a0a841716440fc811707d60efc50541d3803208340e941f98982175a0e9c0190e0e28f452b8ecb14a2544c45f87770f2a280a0c6c0e107be24e41138fe682b70064677415980322962083c5a11c0903be6b480e101c6211c80a40a5816e0252023c0191b4100fe00c8d668067056c6cd401f870e07c200cc03f0066056400f80ef00320974148804707b6070c1dd94e723f212bc14f96090afe19f405285990fca16cc43892af059a07e200cc033052202942cc80ef031a041c00c83c50c1d06360198291003e02942cc95a1007e063458d401983f2041c01980ef0522007c12e8047003205641ed81d3014a00fc51a8d4509120a3469941f9806603bc148801f2b42011c12e801902b20f6c0e982ef0149041e01980ef0522007c12e8047003205641ed81d3014a1664ad0803f13c62c6c5898b41020e0adc2bf8ec30b65074e1dd93b902f20d9c3c7946b209105660198291014a007c07783bb03f215fc0198291008e007cad0803f13c62b344a58b1a8067074c16c803302b2082c1144033845216040198a2d1a0a344c4b188710f5a098216cc03310610986b128d10845300fc587803383a600ca105c01f12e60edc0fcc86d1cc5051e0a38468820f12a44f1403f84c2041c1488a97007e039c019c0330f5e01ca0f0c1c102820d9c84880010a39041e083801f02b2046c5d28107014a166400f8159023600fc0e0857d093e16cc438887310f64abc3bb87dd03c22e54166867d1c6a07e45c192cf171212ec5a941f9893602920f0c159023656847658ee317062ecc1bd8b88820f00fc2bf81072f6e039c3f28e2f056230a20e7c25d07ae03c42578154820f041c0e78ee31ab5073e052801f03c2568476581cf08a507866aa8d2b093e155a0e7c0e702b2006405284e105b1055612e83d701e24c2c1188a3109ce09d2083c1bf014a1f8424a80b912c60f34bb5886f020e11246aa8ee31a65041e9958599105a142c222403f83a6273c00f803f020e56845164107803e056408d825d077e02940e08a2d1482041c0a08ea9073a0004abf4107803e28b44fa851d02aa28d2052c159008e25ca00fc261020e007c0fc80a4820f007c052803f82b2011c342401f83a600fc00f8b74807f007c08381cf007e2b344fa8a6d1706133c3d688711bfe2e720e7c107003e2b3400f815912e615fc3d7972903c22e0c2468870820f007c08381cf003e05644b9820b17663b2c5d28b95093e2834155937a8417056400c8973039e007c645887b0fba50ec5ca8ee30985073e4fa801f8dda05644b981cf003e05644b98e73255621bc71f401f82b225cc0e7801f079e05644b9819d13c61ebc105401f803e21643a041cf8f5e1d0200fc1cf003e216c41341cf839e0564077885b0f5e17920e7c1cf04523b2c3764229839e08a424e86ec84530fec1148d54893b0efc52085f31d52055437f953d1469073e24e86f7039e2c0a37bc85b093a245c51189e305a609841e7820a893b127401980730afe5e543a084e119cd1276019807314921bb45298a2302b2138464583cf077e28b4438975102824abc0b68a351dc6387c24e8a408ddb09845568a8d07f6273a2f9c7af145917962f989ca89135ca42f2979e80930eec1b380490b5e0b14848817d091100ce019801902b11a163d78972880f0974203449b8afe126a105c57f041517ce4f5857f11f916c61b9807a8b5b191419b45ab855e0ad45de44d580b6064a24bc3d529c5112e1c4979c882b1c8c69543cba6ae529403281ec865318040f742838e1652aa0fccab1082a2aaa0e9c0470066098455d8047052209843d78a96805b034402d909480070854bbc80030059073e3a096e119cd067e66383cb1a5506366b48a291aa904761418800808f13540ac818d008e04741db8d711aee4ecc0cf411d831a056402385f704fe13542c0819d01ce352c5ce8ead0239011e0c6804702b207e4bd1818d039e3b0469881d31af907e60c681f9008f2e746678d77008e35c20fcc18d02b2073c6a58ccf1ae235dc1e381f883c32e0c24b8599003d06360ac84d50b0206342fb832903c20edc43685b083c3063426a858102b217dc19485b103c221c40ce80e7089627f413f85810239112e9c08b8283c321c495792e309a906360c6874102b2073c26a819d08960ca42c081590b6221c40f08d13091b0dac81a41e18b020ca42d8886f255612349be81e088970ca42c084970896082a24bcb9517062834307418d89aa063419485810be5063626a818d1d8216b20c6c4d5092e06346aa90132d95063624b85ab0eb213541d78581113a576c3428597031a) (q (ReplayFast.packedGroup 6 0x49468e411d879216341d593990c7204743ff4125961e0494a7f85a71a3e0ca425985e6824b049468f84b30623173c29e86952ba6345a092c7570b1a0eac0de84b31706168468881250a7a163c2f3856506222fd2092cd170d2a1c142609529024a43e2188c10906be20049cc4171880657340b842e38e463832101c033040601ca146c01918b2544c64c42839c764f12101d5d504065742059c0b30b2200cc039853b050602cc01980730b4a14ec14686950b22172cadb86e1021e19b42c8803300e656dc0d988a72d4636ca146c28d01650b464f782918dfe218c7679278851b16440198073097256da141d3ff098a3d4c4cf9564816700cc03980b300c7006403142338d2a447a114c0192af1089e00c86950f2d07f621a853083c300646394151803207f468183591815046e00c8d80821f0294417803300e63b041df81c102a209741e98ee32a9625f404e812d03c2101c11388230da24bec71a82750236043c1d2422787a61bec981875525f63a3a0f0c0a502a2552c77183bf07a60974417803300e63b040e0853b000a1d541d2882305220b420a8c0a5006601cc0a8853b0b4a1644adb85cb0ea612e20e8c7050e0e2fba0a8c0a5105e05441138ee3094a01d40e88f9928f6257a0e8c005014a00cc0398ec1044e3b8c0ac8151094a0784b1b83bf0382005cb8981d11f320fb41d280e128f612dc372826d29d907464178ee3094a086c1df94df072605fe0e8817e844f006411441e182a202944178ee32b6a129410d8f99037205fe00c8241186d0546052882f006601cc76081e1023604cc0bf815083f355549d8417f83c200cc039817f0aa90786052882f00ea00cc03983bf03b305fc0da805f07d6157473d41d18db625fa0a8c02501c21f4208dc85f077e0fac0ea855311cd02961df80a503b200cc03985a50b2214ec2e5811b07d656dc3708695036619b208dc0a50b2200cc03985a50a7656e2052c019077e0764031c6952cfe24ba019c0a5077a00cc0e88019014a56ec1de806303b21744119822680c7006405295bb077a00cc12e811b03c208cc1698063051902960fc8c5d006602940a883b907a6546c099813f29ea13640e0825d1dc61a9c98182d112a905460fc8c5d006602940fc8591011a0efc9a083eb022e341414183c9145a16843d9808b1a22054468941f986223b2c01980a52a36045c31583cf07621c1c0fc8d3d17660b041a182e31c490f3ea8d81171d9638040fc8c9a8623111401980a5079e0c4422f93412b862d9ca068e0288bf117c08d8c6b07f2326a22fcb8907f22eca229c5a72c750c461e78507014a111439783c90b420d541d4850706225d0401586391a7a143c29e888321c511161e780a529fe11149a08b6707920d546ef976f0b121ffc28992ab279d1116052844529fe16445d981f9022e0fac1df8b66888b0f241aa8ddf2e8216246c743cf814a0f3c9a08c76879f16441e78c7687f71cbc01543cf877e0fac08b81f91abd029616c80190a0e0294363437b803230da177c01917710a4600b93ad2d1502967718707014a05de00c8ca4814b0064019803f0762046c3f48355014a16246cb40a5a5c21d3204ac0191a520c445c8403380660254add8cad012a56ec0198177145a3b2c31595bb1dc62e0c68b80a519f505de04a95bb00660a44a7f82ef0652050c0bb43299a2e0fe467d42ef812a00cc1774291812a00cc14882ef012a56ec0198b83075a041a177d5bb1a090a4604a95bb006628b2141cb7d1bee074e9d084a2812b0064019809508ca0b345104095806602540e983d525e20b620e9c507006602540e9872f01de1d6416c8f0d044e00fc15591d8844f006451e822714a1074e00c889d0ab64b1468e4095803200cc14182911d96369c019828305223b2c0e9815900320dac283872f01de527c04a8b871b8a2d3a04ac019016e02546a141d38032074c68a429180c60a42141cee3003200cc141823302b10b6600c8d1c8523006414842cd803208ca148c28304660a3600c8f0d14a10a0e00c8d0300320eb451581071701074e00c8a2b19f202945c0406383a6018a113c01907f228ca0e9c019046627cc7498a3280c7006467c8e93170100ce113806303a600cc0bb814319cd018e113828300c600cc0e994ff02ee045c0a1828d0556284a141c03303a618ac11381770286357a113c03303a6089c0bb4203870e548a0bbc5910b4e229c25083ea80c700cc0e985910c5653fc2d382d3077e117c9a0885f07d600540bb966f022e0ca41e1806300ca080c1418a5305560a361d887070a0234f2141c833055614441aa8eb28407141c397869511ca10548c7907d249a4a040db8203060e480a0e9c01903a633ba130c0191a85074e019850703a60f7c3ac81590556098439780ef23b10986aeb826126821cccae1426180320aac1ef875905a6475a114c20d14b1063600c875c806708a40c68033141a0ec41aa826126825cfc0fb83e30a9e1ffc99589c7175a3bcc5ce4261941a5d141aa8dbd176506362d08033141a0ec41aa82291c0a5d046739341031908a6114859104c24d0450c426194a607e408b8903143108a600c8033076257cc1148b7313e60aac1aa81f71176153c3ff932b17362eac05d8ef28453006401995f30b4208a400c83b106aa38141f28cdd0ffe4aacb104229803200cc11493411429) (ReplayFast.packedGroup 6 0xf0c1e5979921c6171487742bd85f20d8415087ef19d6333c212848f0b3e0af458183ab0fe60f941ec87ff103e22ba15ec7ef07390a8617c82e3057a024c3f782a10a6e339a150c7ef2bb632e43f7834719ce335c2c784c50bde2c0c150858b021220021a3d40319cd0af617187ef151a115c17c87ef06fa0f3caed9013068e404c15e8af888af0df41e795db0fde066465c834119590f3e3f78cea874b1fbc670437d89820be41be82e301261fbc667840f12122c0c1ced55918950d1e1a38b5516050df63f78cd685f31fbc66342e385c61fbc670837d07fe2c0c66b82f9199d0df63f782e30c66333c6708cd719d6134ca7f840f084a4d5c6758cb90e5e196439192470836483a171c7ef06fa339c31994ff0fde14f439093570e5e32e467082e319d50df63f78cce85f312641e742bd8fc62d52136c3c92bed099e50584b318e908062318fda83b705d409b95ac8357432498490c681bb1d940e381c300b203720c4c7532a3d04ee1ce800105f1004e315813b02b2004c1ea85a903e206145b580fd104904ee1dc83d5002616a40738ec12cde530a089c7870682119207ec037006a0baa01ec81702b1004e42d801300e600cc1dc969f002600f41ea81f10ab60af498e403d802601cc01983d5077207040c480fd2cee156c2b4931d224a00f43018081074a33d41f840fd802601cc01981890c56186ca7e87ba8027044c009813b212a13dc06886cf01f904ee0098099013e180407e96770ab618f207ec01306fa035442980d10c3603f431585430275004e1ea83b903aa076c2ad967703e20334009813f032d044e1ea83b9022607540ed855b113a59dc0f8803708ad044e2a0810d07aa027c31080a30132180c08982cb04ce17c42f4872b0d2504ee09d83d501ce18ac1dc80ef0e5e496c0d5809f0c420264089826d04ce19ec88a85e10bd249fc2109343266e487c8c2923f08b610ec23784aa835707540ed81ab0401216e31586c68f77150c40a87ba82270f541dc81c110b659dc0f8811300260e942b0912490b70f541dc855b0ad225a4892485986be0dea428c8510bad0d5601f885706aa0b6242bc2cd02b12156162803302820ef4786807321221bcc0c09753066d21461b0803e85e70bcc1bb482187760e9441080db014220ca427c34d0ef9210e077826105de1ccc0b6815b043e06b48354841ae8e502a41ec96b12da1af4362928690771334ad689b1071209d225dca6f12da12ea419c3892cd11db60d6876c8a9b01b411c40bd87ae1ca42a64019803202f2418c0191671209e00c96ce8ddf00643774575803215d23bfc0190efd208e00c96848127006404946c780321b1a106c01904190e8e00c83a29033006445948178032413240ac0192cfd1fa600c87e8901f0064b88480780325bfa3fec01919451fee00c96d28feb006471e47eb80322a723f2c0192bfd12ae00c84aa8fc3006453547d180322a123dec01914411ece00c8c468f5f00645b947a180322a2a3cdc01913751e5e00c8a3c8f1f00646c344b1803212c23c3c019196d1e0e00c8cf88efb0064694477580322ec23b7c01915651da600c8d3a8ebb00646ae47478032338a3a2c0191b4d1d0600c8c9c8e7f00645da4733803236b2384c01915951bee00c8b868def00645c846ed80322a82353c0191aa51a1600c8d648ccf006462c460f80322a522f9c0191a29179600c8d028baf006455e45d1803229922d9c01918cd166600c8b628b0700646484581803232222bfc019193115f600c8a768aaf00645f8455580322f822a9c019179d154600c8b4e8a9f00645ff45258032302a289c0191631144600c8b0c8a170064615450780322b72280c019183d13ee00c8a0289c3006459a44cf80323092261c01919a912fe00c8b008977006467644a980323372251c0191755128600c8db0893f00646cb449d803231f2233c4672b8509f6006801704fa199a24dc7572a361d5203fc07f01f65b6a0e7c67d0d1617d40e74495814e36ca246c591258a02ca244c425091e48c2234c7450e8e10b21f0c3ad054a0d741f0445f85520a9451f4445959e02445e34407870e4e2a1d4c0191a860d0c68e43818b2247ea194c125007d02fe05f81e48503333c6b888191aed04a608096c8824b00640948dad024a0a0409483810fde53fc43383290b1a07dc1568cea86532bfc156832887030d5459e92e3118a1f749cc8bb6865307dc2c48b288623234401542bb80322cfa140c125025200646d68b3d1b5e0d5497188c50fba4e6445f87ed09662edca7f85a71a82179c2c18da48253049409492e3118a1f7414082bb003232942fb8cef06a230da15dc01906aa4b8c46287dd27322ee2140c12925c622fc4288deb118a1f7445c81bd062253fc3f7832905760a02194c7ef0b4e53fc25985e705031fc41aa83a919ce34f480988bb0e460a02188c35502524b8c46287dd273216342a88b9c82531c1c5978589261e22fc3bb8ae10a4a2c9a092cd1b0032347409286b1161e04a4a7f82bb065104a6188848307021a540948b7d16f62de45bb83cf8d06112478a412982521c1488f85c522090e0629e858f09a616340de86b102522dec5bc8b770b3e1a0c22489150ffa196421287fb16d2103425f838109f64c2491b41298b1a0eb40ce83c90b420474094835f10362fb2188c6b10eae0c42092cd1b0032))) (q (ReplayFast.packedGroup 6 0x18b407a80dd01a6033c1f7815506d253f41eb82970da21b54257833b262a0b2c53e84190a2a560c312415587ae05540e782970f9a0cea07ac1ab034e18b41eb80f50c66099431e96d484cb06ac0d382330c5a03d422e863306d253f41eb826507ee0e2ca8e86a1262a14544c192bb0cfa1bfc84385f90c961b5c2364265a9fa06ac98a81a7046618b407a845d062e18cc0e4836907ae0fbc15f871d053e26bc1cf83a10dc21b7c28a92bb0dfe421c132864b943e189228ac0930b1a230c3bd8f3d0ccd0afe36c846c81eb07241b494fd07ae0c8c14c889b053a0e2c98a951f0daa428c28a406781aa425415f806706460e2c131866301ea547a316d4fd06d25b9c172c0932a1a199a15fc3d701aa42541918e6a84670afca7e823305ca069c0d594fd07660cf438387a31a2d0b960d5836901250afea7e81ab0d2a069c0e4836900120cf41eb83ef05ca205495d88bf0fda18b4307876f02563bd471b8e39057e4e1c3e8462d8356069c17294fd102a4aec45f87770d2a07241b4833d001215243a190451192197c32542e5835653f434a81a70ea60b942e2866b07f90b963a994fd0d2a07241b480090b1a0cf413f80e70c5a347c383930f11861dec34682e50256545481f892110991a3647f8ab48c5b53f434a81c906d2002419e862d156e543468b462d81261c14426812320861b1481f41a7a9fa069c587862d0d1a1d4c0d38b4115c21c1c3ca88ab255e5b8c59741a78d261c1c1d8862d0d1a1d4c3f383150e9622fc3d281ab06d2024c3a9849b067a045c0d346938fce53f462e468daa9621ac57a467b8626502a31ec1ff134d18ce0d5836929fa5674069845c8c5b0aec315c7e702ed06ae0d5807b086605dc3a98ca6835753f421986230d622f4c32d870706b206aa311d4fd086631722bed50d0fc1145628385572a1a15f2127c553049e423c82f908489630f5caae445d87ae1452063c45d018e3e9425842dd85ba3aea30dc3bb06250b7616e8045256918564fd82488913122448c86b50d724a22301d47f0b9517de2f2875d06821df22f9c03f078e056a2f7c759102a561a089c7a102261d1a2c5c1230be50b7e2c582de850f459c9008287233516c615d9625093d089e3ac822689f71fd43cb87bd054a13ea0c6c0d1031a1e5a240c4811ad116162ae940886030eec180454ba2e6461428790688a6723eca0745278e5e00ac27bc20f18650fd633583f489571a0c6fd881a89330eb4b0b4489a5264a3435f926a8903211c6634465904a3aba22bc125181d062e1cf818a889f0494472440b91ce56da1fac3a322250ae60b982b885c3097c04d8089089e1a3216dc1490f810a4e036806f020203fc46982e8834306842a5829284cb0f5c132419787925b2a0b8c55305660782068c17101a21ac416d80231bba0b840cb843685c3377406a83d50eaa569c72c83f685b71ac43aa86b101c61bbc0b896d723a6100c3d9417185b61bbc0b842db8d620e941ed80d505c24c0498182db04ba1a6c358875b0d6212d41089269079f1a0c24f42db8d621d6c16d83a485c31ac43ad83a508160b6e35883ce82e31ac407182da81a305c435880d1049a01bc0d781b503721bbc07182e107aa42541f881f107ea2092170c75b05c10b6e3ad911a82e3115c35880d105b61d540b844038552154a0b8d6ef00f63c441d18170879f1ff434884b5042249a2170c57523a50b6e1d280d10d62084425a875b05b60e8c93242db874a03443588211096a1d6c97b953724d649a437785f70ff9084624784990f1d05c6077866b252103461e7853b29fe1ac41d2821101a214f431987ef01c64d5c232853b0e5e0ab41708d411b3e100c0b888a51a361f74add8b3d07560b6a170c2e11a6e109424485c52495119635886991bc212041fc8d9a879f1ac410880d1055a53fc3f783cf08ca1cbc2558de12c9a1202255c7ef01c619ac8e344818d3234da108c46529fe084406887ef0d62211c07183cf0e5e1054335928a882b10546b144658a76115a1d2c3a50235115eaea86a3019a13341744347855a0d1a20bc4170ab63c7a09fc6330b4e1644367813f104a29c21e7c659074b1ac43f78a1b01c6446c35882110ead0e7650d962a86fb1b048e9434f8e4634c2150c62d1b3d0846009860d01a2169c358866b0422227417c82a10d3221246148b37055253f46898505024240f2150c7ef0d62038c335910c84230a843f7860d02ba034410886b101c619ac88682f98cb24be2108c69904210a861ea8ec12bb60a84171c9670b610a8600282e328061fbc35880e30cd63bb4066860d03860be42e0851908a219d441e834712da126424780cd0c2a0a8464143478d62038c3358a1b26210be676080cd0c2a1ac433586350a0a00e417c86910a660edc4b289612e9626b217cc6b101c6596a171c0ff1dd90af629384810aed08463588de11852084469b42a1876e1e244d6426fa6c6188a068c2a104de001415e858f1dda033406885a70386576c262857708a210bc2f885e90e5a254215ec2a11dda02c400987ef19c233ac667859f091e10945818cd7103611249a4426f8542004c17187ef01260e9417c82bd0b0a335c5818cb90892206c0de95db117209bc67542f999ce0d3c5f28b030cb6213215ec7ef19cd0a863f78ce105c6024c3f78cd708920a843f78ceb199e10942478659057a) (q (ReplayFast.packedGroup 6 0xf9c24c8c792cfa1ffc400867f255607ec3d681e51be205ac0b3807d0052002c10a80f70ec2041c05c825b089a1e043fc86f105aa1daa052d5592b760292096c41f2f7e1072062c3fb069e35f2050c0d30eb2120c0508e6f034902863ac8005012621443188e9d259e154c0f083ad0fd20f9457a849d0b0220141248edb0cbe20a4223404d809a05543ac404d825a028411783d7009a1c740bf8135058a0d9c07f93532d2901360b981c702aa028409680c50dae0d9c11881a7009a53a40c48e4e834f0d9c127417382aa028409680c506ce08bc09a82e905da05cc2da40c5818a0404ae1853f0bdd05fe0aa812d018a028411783d70e3a03fc14f838b08020094099816382020752096c155000a1a04364832881430f5c050825d034d02861eb81a702aa0e2c0508367018a04040d981d4818b04940f040a184c63bac174409d813a0284bd1816281435e8c050836b2b424bc40368235018a101c23094830e5e03bc130815b1b8a0dea062c06d01424bc41c8836b076e031404d827106f10316062812d0dbe1b6c368868b0d1219f405092f107260edc4ef97a32b4201b411a83c3072e0e541c8967106d60274139810301ca021c363817f01622cac17e86ff0e9222e495582ef1c7607a40ae81cf03760c0c29c9746839f0bf40e786f30a7222420e7c653085a131c37a85950aee165c0f3417f82920bdc130837b02b61d141a68705050d04b63aa80c4814302849798393076e4f1cbd1809d018a01b4037823503f2022c080807f039e09d40bf84a12a6e090409641cf9dfa5b1c10d81d927c6128425d883d04220e72050c0c501421d52096c507099e0c8428040a1818a0fb4050825d2f46095a050c12d0142073c08081d8839f04b404d80a1013a5e8c06282bb00da040417481b30372527c0d6807f212a073c36d883b0e5e210c1bd41cf8116073c33e8f96839f20ec372949b039d076613896bf0d3904b61db812d2d9209e2096c25f073204b40d0c2e9099a078a096d7a30d8d0276313882f1d960edc0878033028256941b58073013a520c0968025109620e40ec40c58342031434f8158818b06840ac83b72a3e056c1db94f104c20edc1fb807b06d60cf4a8f96d729e20e4c1c882bb05de0b64411804705821d4406295690e8a1ccc29c81db2c6e40341c9879d05be555420342df80b211820d0c0e70342039cb6b83b729e20eba0d0cdc3021d058e1308159059a058c0bdc70705b1058e0b181590eb2068416683af0eb21b1c031911f0b5205ecb81941483430d540ac82cd1201058e1d7815907aa0aec1d883190bae058c2d4963b05be127a0b1c3430e6603bc0b181a087633b0436343af85760bbc0ac82cd05b20ebc4038047285e127a1acc15d1c4d084e34582130e1e54c219dc64126d502a61da80a8852f0a5cb24432f8e0e347a190c58d095507fe0ff8820863b0f4c221420b8eb203bc22a40bb84161ebc05d84a2863720043d685b08533101c14c4319859a0b62114c22903c10c5e0558fa71c56160218ac27f054a08d4af6430da62e176a0afc15f04c10b9671d86ca85c71d7c1fa418d831a1a12165c5f70dd90afe1d982cd1bda5ae42f2429b86ce215214bc06d07a60e641c5826307e20ba4266876c852b0c3421a426584ba034c1e9800504ca568412bc2572c910996219825d01a60f4c1b9960b138252c4230425780de03ec4be41cf907e073a119c58503c701b43b641cfa146306a0d5c3d307ee0e2c069857b00f606ac0dc85ce8357034c1e982e2834f03fc14c41898bc63e82069c15501a622dc21981ab194d0376189942a81a7055406983d3064a06241db88892616226c45e930101ba0c820c4c33d034e0624069871915ea1c1cacd41ab834e0624069871907621c1c0d583690126073c26588ab255e4b8c9a38b2e839f543457041ab83121c1c35880d30e3210cc18a938d117e1ddc265843317a5069e0c483d302aa034c38c84d929be1f9c19e81a70e0e0c549c688bf0eee0be439e41a782aa0f4ca6f833d09b2062406987191b320ec4383858916490626a7e818904ba31720c4c15507a653f40c4888918b906260698623064a0f4c14c80dd0536191c18d94fd18ba1a941db961a82ab53f416c849f2dfa18ac461877b02ee5e8c04988ff0575019e315815501a60f4c03387711bba0cbc735415587a6095cb738af529fa1d54b7782e481eb543416c40f185b20d641bd40d381a606ac1b494fd034e024c07886b12a1a055433580f52226171487f4155834e53f40d583690466024c0c480f12a1a16341d9833d28061ac433580f521e642d4361874f1a3622fc0b0900281eb196432d8bea81e3069ca7e81ab06d208cc04987ef14f2500c0aa950d1a3e1d4c07a85cf293603c20e4d1c50d6a471a0c4d4fd0fde2e0c0d381ab06d2543404940f587a612cc07a415580b618ca07ac1890ea61b9c1c586e90c220a6c3b1866881e32e0c6898d1b1a1a0584212853320a1034e1eb80f502aa034c1fb83892a9602c40d581a70c5a0da4a7e80f106760a5c28a89830cfa03fc37340f1aa960724033836929fa03c20aac0b10356069c0e4862d00ce0da4a7e83d70732097414a833b01e30574049866711fe15f43d58e3b03c5034e0d583ef01ea03741eb80d306322552069c1ab07de03d406e83d701e2034c14d80050639034e0d581a70466) (ReplayFast.packedGroup 6 0x4fac0fe420b8d2a205412182059d6a39820fcc67b1dbe4c5434a8815039f45248c1823f237d068626284ff0ab6262a09ec36f037206b41a6815900da068409e94830415068611d86c6827b0dec16f834d02b201bc036813d07760ba40d085ff08c209e401f87fb0c4e0dec0e781030162033433e833d08ee1c2427081f90b46292a0e7c4b50dba1b7c88941a18bfe118413c8a7d039e3b24170413d869a05641bd82df04aa0dbc01f813d03720b8c87f81dd29d60a7436a84bc827b06b4011806d00de03ec0678a7d2b4a08140d0813d06b21bec39f83f90ee90d662d98af50a121d0212ac1e106f60cf43d985b3049a087c3fd83ad07c620143ec82df04a90d361a7834c851b027433392e30cae0a321abc695102a42e21a7c09d02ed0d36166836e8693342c75f408d8cba02321a3c48f01190cfe242808c8643129c046431d8882023218cc43f01190c4621e808c860710ec04642df8cbe0232118c231246d0b565488c8c83170e840c5429b8a76102a133c26703c109f61df827c80ab18ec02a40f1a62603c2063c441018d0a1e27a829a84df534c13741f5833a07d209fc133027d0a061ef812484e70a9c22f427181ce1232136c0e70165067e809819e82770e3c09d41098b1a0422131c3d708fd096e0d78f1284af11a444c422d88d2182202ac055102208b2129c58f03d6131495a864d09fa4d540069564849b1ecc1528552846b0acc1568bbc846341dc2879278845f0c4482a40b7816e27445a240b7816e02e45ee421b8b4a180a10ac491011908469af97732c5213a4387899f083d07e625f82a50a25072641e896d039225b435c86bf239904a61588128826f0ac46364129856a0a9c6624043806e04040368149026e010c2ff81288327016cb2988b5032507de53e829c83d320fc04641d98022005c03b41cf88c229f408141bf87a20dca0d2c4610b6d05fe0438102826300e402f888302620eec03a80770206520c25982e1004904c621a85df2d790476046891f21bd0436212808c81f30ad42a940d5aa1a0c62033c7051239008e3f78ddd0046035403385dd0fde035403383db07e20e2c18e40d58fde034425080d504a605da06ac7ef01f2093404981071bba043438a80d505b240b415d40f9849a1fbc07c841702ed03e615d85d70b1a00fc3fd879905b1035606a824d06e9035606a8ddd0fde034425083db021a19941918377014239ac12980f88237103c04640f1a63a02ca062c5030f923042054c2cd01e102360468d4b023602a40f4811d2a1e500c3a981d9097102a60e7817f02622c9c47f8d0d034a2aac0548131164e05fc7468d788153031408d858f02fe04c4593904b022e04740548537098a13ba062c17f02622c9c0628117209503160628d31023606940988b27256a1bfc95d8aab037e22e20bfc7b5118a046c0988b2702fe1d4c6c1881b1ae105fe0f4817f023507a60e78131095a2c9a0f1d74702c107661d28a78839f069455541bfa5562e74ad4937e834b06946e1811d02360694a8786952a5a447a0d3c3cd285d06960d28753023506960d28ec1023906966b88131164e2e746408d832d66291c132828082ff543c08e41318262004c5ce83b9023605fc3a983f707a234c41e1951b022e164408e8d772a82168c4c7809282ff360c08d813102fe35c42c481a50e925b8c37f8705023a34344348d78834b1624a7a808b118220d46f18d7682ff1a0c6b84173a17a1b0488941319a960236098808d068e333a098c131011a046c1ef817f164e12340498361034a04746678d710556023466783c70b1205cc0fb8d0c82e7046c2c48173067e36fa0d2c131148d05fe0988a47011a35c4b1287ad100219844708bd882e702340bf4131826202346c1817302ff333c6bc83c72a7105ce08d84b30236500c08e4131811a333c1528c1a811b3204098808d173a05cc68681a5164e047408d84f312ae1ee40bf41a58792046c07383df091a2aac0d3840882e7046c0468b9d04ba001409880e707be0eec0b98b270382123428e8aab1a620eb4ad486ca82e702345ce811d000a05cca4180491a620f2408e811b112e0d2440097410349069e3ff92ab02fd05ce0988173155505feb108d76826302345238c81173a046caac8b27000a0f24b658d0d077604c419e83490c5234c205fc5a3079202fc9e2408d82361fbc523808d02fd06964ab8d7882ff0f6c08e95d115562c9c0b9cd712c4a1eb440084131835023608d808d190105b6b43961882c34a0c93d87352509047608e816d164e35f40b98aab02fe3434090835b034a2e740b08e26834b05cc555817f1a1a0d6c0b68b270242046c1ac860c82ff53f40624173823a0314bd18c80823b04746a5416d818a04746a58ee302361644892811700262e746be8aab00f2034c60d8ccf06c6577208ecc1b1afa046c1af811d173a03140b6882b077e32020b6c0c5164e0d7c6be811d173a070c08d800529fe2aaca868d0d02da0f1c66792cf190105b61af8d7d023a2e7408d94ff15560eb41f288030f4a59d408d83d908a504761d683c919be1684ba08aab0c7235e40b68d3102e62c9cb65811c82e7119c019416b9026279a0b3ce2b1909055616c874502560aea083c10706ba0d5c2f241078a4a0d4c2ab407d80fa1744307812b0edd01f6418858b0a2100a62c685a1079206fc1d6826d108a))))) (q (q (q (ReplayFast.packedGroup 6 0x5e406e82f1022a051a06ec17901ae2664073885706d2098c0a380dd102a4412178c0e701b3215c03140d785e2039caeb80d701b222742ad856502f2266442b83db0a7e11e4176880b0372039ca2580350076140c1a4822901ba098a1a4c83301ba0cd2178c9990d8d0996073807284ab0ad45a44239896619aa119d333066d08c6a01822fa1e243fc441831921c5082e87e90df063a0c0c0fe911283a7255c57a41238246074a102c7b9255640d43ff834a83a7074ca9441fd8f1643ba0efc7e50a4a1f9442741b3880e4ce2095c53b050104560dc81150cd6077c095808d21fd04ae0ef81ad034203cc060836b0366546c1b4833d03fa0be45708bf518061634971956b117e04ac3bb8c2d14ea1cf20fec6ff256a07420efc115187206e40d681a101e60dac08a80c103be16941a482df01e60da40dc81ad03420dac08a80c103be4c943358585098a29e434a832f2eaa08148e441df8b4a19acaa48695065e30e416f910e818306e40d080f3022a3c440d6860d06d2077c17c82df018230c20efc0f303be045433581ad037209543358daf186642d41548ceb04ca32820efc0f3022a19ac0d081ad0c1a0da40dc80731e22030411891bb24f24cccbaa87d3041d030611982f905be0304600416b87265b24203411581e60dac0d981a12a3606b41b481b90ea6556c1ad81150b963c442b2834d182a220c3a985cf092a183497280730d2a05aa08ac0f3034206e40d6875306b6220c0d9951b2ab6173c24a860d25ca0dac1b4858f00e61a5408a816b82d61b7436b81dd1dfa0a747258277128a152c8058a7282d71d4c0b04115837206b407981a10ea60d6c78840f3834206cc079836301e600ec08a807500be06b40dc8073071e08ba08ac0f3022a06840dc81b3096608e2079c1fd022a03cc0d081ad037206cc0ef816b0966094c44181f910820bc20b5c1b30372068408a816b03bf163c60a85650b0a13142e588830dc207e20b5c1fd022a03cc10581a1035a06e40d9837906ce0e741cc954103be56dc24a86df290a05aa1cec1b3037203cc0fe837906ce06840d6823b073301cc441872f045d0de634a82f189ae2eca08ac1a1035a06e40d981150cd603cc0dc823321fd077e4f490b282d705ac0558fae81e703cc33582f1034206e40d981df047316141a641df81e612e4178803b00a6256c0ef820b034206e40d9806d020215cc20f935f04ee0a6c2ef861f0ada13241748243011208e4ba590a305022f0a178c2f101e619aa178c1df0372220c0fc41df834206cc1b181b9035a068411d825301e619ac2d281b303f2017c685948b282e10d4ae585df0e36077c03780ff05261c7c76882190545077e0dc80f30cd607e4a0b805f2916077c97297551fde0a5417841f983f243fa1b7d0d3063a43c2178ced1214602dc4fc42a3a1462ef2079c0f303be06840dc81b305460dbc1bc839925ca03fc07d806f2ab616142e986db05360a3c1788d5087330de41b781ad03720e641bc836f110603cc0d081b900e6355caad84b31aa21b5419f85ec8733220c830822e86f30dbc44181ad03720de487f822f03f200ec1c7c189083d0de61b780f3034201cc6048d5709660b7c6a8833f21e50dbe15180f303be082c0d081ad0372094c11d84b3092a550497286e11fde0dbc6038d4d14720b7c0488fb086df02e45204363807604b2151c0f303be082c0d081ad03722b5c58a82df0546094c11d84b32a824b944ed86e10ca10a8e58a8883162e08fe08690e281e7077c10581a1035a06e40d980f325ca03fc037858504a608fc441812514fa0d9c293872f0fe608bc15282a31b3d07e6871831121a503ce0fc888301e6082c0dc83630e5e06241b38f9905021e3487f43638342082c0d681b9045e01cc03684b3024a1614ba4846b194107e6079820b034206b40dc85a504a612cc24a823b2a821b6436f81f90a62017cbaa871f21660d6613b95bc83f30cf4a408d0b1da20a74aa4835913a903ce0ef820b034206b40dc81b3067a039c0fc92e501e50d6eaa0823b8aba239c6858b6e81e70f2411d8fef017203cc7078d8a83f3039c03981df035a06e444192e5045e3fbc38c80b918520b7c0fc42f19a9e0bc469196e106ce33f2079d7411661015e04880b9091603cc3c8879325561eb402b947686b30eac9cc88012b12294a1a6c03b05361072157d23d24b20c0c90e429b8b1e2032139c3190622485212ac8830461094e2d2858506660a6a121ca7d0ce508feba48fff06dd08ee2d282532a9108ce16f82f916a1082e0d0848d036616441f58389114e06e40808099046507f60d981b9035a068408ac1151d5e07f4b0c4129841604a44ff8273143904a609482af17ad082e606812914b507f60d981b9035a068408a85a703e20f6cb438eae822b169c0f883911d5e01bc07f88250b0a04520d0c13d06d205540ac81b9034200fa0fcd0ff039f418401541a186f60ac4859415586f604f41b48367037206cc0e789870eb2068416f8155222619ec76f41558d2a20540aa9046834301b40dc81b3034217ba0e7c13d06ce01b40dc82df03f21a5440a92771dfa19ac3c5841b039e48f490e890b0606013492c41f9827a0d9c036836903660bb419481a18c42512209ec6c7069a056409e836b013a4c54036837b035a06e40d9823b03f2082c0d0831303fa4d5444841fd8626) (ReplayFast.packedGroup 6 0x15cc03581a703b601ac2c7818f058a158c2ad855d047622540c3852b0096054c19687290e4e3724b4c82572d2d076e035853b030208ea0d3d1090b86042e1b790fe80d7215c035818106ce26340358181031e156c2ae852d0a721652035c1a7031e076c03580d301421d6421a86490c861ba2035c1db00d6042c3ac81e2821735bc21c810a83c7076c0358895222642f4854824706f5076e0c781e30142069c0f181eb0dc20fcc2f9818f0dba165415d857910a2076c88b803f0096127c81384ed1ae907ae0c7859529fa1d640ed804b09da0472025c55b0aba012a0f1c27b03c6069c37580df03b607ac3948727064a139c216861d0456154a0f5c55b0aba14ac2a484ed032d078e0f181a70ab615740ed81eb0cd2185c1098327064a14b42a484f1041d084e0ed81a70ab6157429585350a9213c4191820f84263b642a941eb83c6076c0d385630ac2157c2ad855d0e5218fc29585350dce152427284f1063e3704173830083c71d640f187290c8a042a0f1c2c50eb219a41da83652ee1065e0cb81e321aa0c0c87241e3863a0c6486741db87e62144b1741a78ac21d54017c3f3034e19ac1d191ff239621442ba86c9005e07820d3c36505c5063e2c88593034e0a1c2a4855b0aba063c1938332839b089412b418f8b261644a7e82870a921d642ad855d0a5e14ac0c7935b03c64d520d8c3bd1eba1d9cb9741a78b2253f414388510b22164ca7e82870a9211c207bc75d02361a9a025d3d30a5500be250875f0aa60acc9b6402987565d9c4008029206a1d02005c04b039a0f9440087ff037a09244a681fb0c0a1c0401780f70016223416187db0fee1fe433884590d0d057e8f791dd0622479a03ec0d102be0bba004c69500fa00248224197a1c2434418890f2831b46ec0b7d1a1062246aa0abc387288d04ee07680e7026f027418b40d7859a09b205cc2eb2f62055a05bc5e50e0e0c32053cc7705622f4a048c0d72c81015e073807900ae029c06b80e725ca53b202bc0d7012a04a407392e500ae02e47f7405781ce035c972809501da04a413880a702de0244ade8057052a04da048c0ed01ce035c9728115012a04a413880a702de063436986dd027605d4a4f80b7048202447ce413b8dba039c97297552ea63b2405b813a831b039c06b92e5012a09dcba9814f016e3fba0b7c0e725ca05ba0bad361070e4ce20b7c0e712b64afc02e805726be09da02bc0e72b7a0afc5a1829d00ae1114574413783ba07e2048c13705562f6c0488ad0829f3b2412e8298826f301c56b8b4917ee30141d981a680af0ac409b8c6f00ae2bd2053c0ed025209c40738035014e01d209dd01d203e0c4481240b981720adc158813a8173053c05c82551725053e60382b51ab104ee61380b916a102de05b82b102dd04a604a81290056065c09d8115028e4c1c0c6413b829e065c0d880ed2682163c1db8129012a039c09d85a503d613140ba811507e20e4c1ca8397041e15da0cbc19701d904a60768129032f045445b4129829e56d4076809501ce06c4252941b04d2076c0cb9327042e19b41b583ed0252447a10bc1b1076e04541f841978e5e16942c784c5032e51a471a41db8d5224a47248be2832f1cbc262950f2682163c2d28577032e0e441c983ed03b6083e1db9469276209d404180a70f95065e39784a525e24fb416e414f81da045445b8095029e19b40c68269005506369749104829f03b408a88b707a64bc404a8313289a4c240a3c02b218a1ce487f413b81ce01cc397802b05e20ad4107412983a20ad419740ed869e0376073885704da035c0cb80e710ae09b406e4095825214e407680e710ae025404e813b1dc6199c2bf96e115e904ee094853901da06e407388570d2a20541d490c8825303b404a812906d21b1a094c13b012a03b409486c6827703b404a80e710ae02740c48f99042e093a076c095037222dc29d826501da00ac094818d041e10cc15a872318d104a680383d1071206bc19a40ed812a06e445b853b04ca1cbc80383b72f66053a019c03300e503a6768815a812b039c0da81af0372025429e853b04e203a409d80ed2e8e08a449380752c32005405387bf29da16fc2dc81470252089432a8710828f4b3c0a3422981ce56f40a3942b11d103b607382ff080a512cba980ed070e0eec3e740edaaf6051a074c09504e214f406b80e70d2a08a407492e51fe903a607380ed01d243e424a8fb48453074415888e4812b06e406b80e710ae08cc136853900e6039c42b822909f602540cbc2b10aa2155c0cb8506812b0d5442b85e50a4a025438382df07ae432486389710c36502a119c0e706aa215c0dc8226842b0c0c7f4416d842a368a07cd3ef0465035e07c80d701ce098c0b68eec84c70d2413180f88693035c073816d2ba904a607387d7025106c62d58c49054e2f420c6c7f300560a9c10740f981ae05dc0ad82ab013a00fa06bc0d70362128415b818d013a03e2178c7231a890afe15f82b1056a31d215fcbd1056e2f0a0d8c3db2ba253fc0a380e707b6574403985a701ae0f2c335814f04ba10cc1db81b113be07e20a7c66b057e19ac5e88bc905f2053a15fc2b519260b7c0a7c10d21c9035e1ed80d729fe574415f88b7029e3c4421342bf81ae0f6cae88263a9fe051e07380730e5e00ac20a82b1041d037628982bf0d4d035e4cc86c701ae)) (q (ReplayFast.packedGroup 6 0xfc405741079ade1d5a057c0af031903de52d8347149d03d652097b5146903ae29b85a503021b34bd740e98a760d6a06bc47b21b20c4488640a1878e0d4c4bb400b8966002c0bb404d809a034c25980e90eb2152493d85ef058a02840d8922105be035a074c04d001612cc370841b0a9248840758580809b03a425980a101fe0a5408084b305da01bc02682e9030214e44bc824281d303a425885930202570c0eb814d00ed03a6080838b2bd5027e07f8384801703dc074809f0016505c25980ff020206848de80f526be3bfc083948503661b64086c151021a47fa083c101237a002c07480ff01ea3bfc07b84b30dbe041a086d1e5062247b2083c1a106f6433485e8251222503de074800b01fe040462d80f58dfa05d2077d50d0aad03a6005805d1216221407f84b3282e03a450f8c5b021e422440e837a81d312cc00597ad0bbe0174485888501fe505c0d0806f083e043c1bd90c1215e0944872409f813e0edc259809d01d2028c0ea827d28b103a615d809d014b03d4049409f8966002ca7e809f0dbe1b843c4809d06f61fac16f90c70bfa43fa04fd4fd2a96527a005c4b3025e03fc080800b014a027c4b384070da6043204fc4b301fe04bc04f40a580160edc259810101fe04bc0b583f7013f1b64074400b896603fc097800b013e06840a8875902b646743bc901a813f002c052812f096604e416c400b81fe12cc0058009013e0764077912f07264adc0f685a92ca503be04f84b30016040411280ff025e107c21b807703da017c20386d30dba1b7c08790ee813f12cc00580090342077cb174019a35e0c448d3400b820203fc09784b300160684036806f007e0dec00c8261068a58ba00cc1a100321b4c0744019877609e4203975d0bfd002e25980a5057604bc3588093013e134c01f837b06ba0bbc1d585f307ca1ffc955828310021eb4825811f003238ec0f2811919be1b2c169800b1be1027e04985f3007e0dec1ae809e814b040409784b3077e058c00f86272e563c7c01b850500ee09bc2ae855b00be09f407785490eb248848e180a501ae0a9407b40ef820e53f4296872f01de206483c41398576024c2f98c4f007d04be07f8101029d049e40387e90ded043e0938311215a43640878fe8824f44347f890b5021f0a2423d84a8821b00840ad4107813a1522075c11b0afd035e285811b0a010296261811b0e8d0266add810e80130264004801302b204ec04c80a48013002404c819d014b0f64aed8073008e0f2c2a3823e8013024c04c803f02b2002405280ed06aa0c6c1f440a59e1a09b204cd5db004602642f987590012060c15d80d109420f640e180a510a2035c01f87330756313c12483e50b1a0b6433e87ff204e0b14023932b0116167c07586970a3e049c0868106824f1bac0bb863f0399041e241847d0892127a075c6e30f16151c086924081af02640048183014a175a04cc02307b2150404c812f0125030e1c48330813353f4aed800903060aec04c833d05b216340de81210e66127c0bd804708924c3cacd859f117222fc41687a50a1a068a04cc3d925e605da004c0c3003e0264aed800881870264a7e95db044102661ec95d10186007c04c40c389be59c406c409982f20f64061900706d2049c225864f01ae056429f809881af008c2a640c386520362052c4df0651027e3a28b550bad026607692f1102a223a004c8150a860022048cfc9232a03ac807401f8026024405a80a50b4e1644101813f114e0fac04f80990c02007a05ac091002602d406b80c303e6056205ac0b510ae043a061c0910026035c0ac80230186136c30383ff1cda154c2c085830afe199c3d9874109820d442cf87dd0ab10246048810710ae02d40bb410781220e0409c814b033e0664412819308c90246083809101ce067a048c10701ce02440f086352cca016c0f785a90d8d078608380e7012218d4ae79664820f041c049801306ee078485541f380460932083c091020e028c01181f3049b093406141f3813e164435681f2820f067c0ac409184ca067c0098093020e09940ac80911385099604980130046099405a8107018609344e142658b4e1644a7988a714e20e1c06680370c5d07ce31a810103e63abc2fd83ea83c3004c0fa419f833e016c2089665114d067e2d38eaf03e201641c394c282271d640a8970e8187004c0f040b580265cac2158f1f016a045c2ad85790126030c08396f7033e044c2ab854f0b3a142a0cfc0370d55044e0618023016a10acb9580130516041c0cf836d0596044c15283151b7e1e0c385876884c73764a468257a1ae442c18890e6826310d42ef8101026253a20b8c1710941095612a825724860c0c92e4257863a0c449174255a446482c18c9212849f486c9398311247105b6190816c8477209c8e942338e0e2692115d0d70606439a114d24d060648a210bc1970b8a07e2109c38b070e592414f94790f4d083e2c88f1f194107ae2ef8985002a4d52044c367058a0224339839307165a540d4966a83c7583c3db41338266229a0edd69905fe5d1c334418f8ae611e41a6412d85e236ba05ed4cb025a4cda025c1db009601e2035c573030d012e05e806b0b1e012c2df85730b82061e86f90fd060643ba05ec04b0a4601ac2df95db03b6017c03b800f006a040c21a80bd01c9054e86f9113063a43f2025c06b0b1e) (q (ReplayFast.packedGroup 6 0x370a014c025003e024c04e86910ffa3b2c34a88152529007e0498025003e5e9c15d8009101e007c0098159013a00a406983d30b3216342d9866707660a3438383cd05820d0c45c956b0fee55cc95587f1022e09642bf8e250e824d4429c804702ba56fcb474029803e00a40ad809d0092009425084030b66154c333821f0cb61c1c8ac91c9062608da014c01f06d2012a00fc01f005200bc031402986ce00bc014406380260ca40ac4029860a0aec01284a10012004c0ac803f05de0a043bf8028809b056c01284a10552208c8ae404b804a569a024c0250cd5011e009815902aa06ea012c025003e00241778261100e011c15d801302b200241778e3b02ee027405185d705d6045c4c74047804a0024177880704c2007c009815900961ee49b28733008e38ec9be937f03ce056c04980b10091012e00f87ad255e37c4971898301160b6433e83b502ee09e4a42825f0026056400580090f8501261e98296804b05dc012803f29fa0124025804d014a0aea026c3b700260564069804900160024051972b1bea075413e96f701c9012e024802510a21bb43ac802500261794a8682bb077e0564051870700161ac4b958f1f03aa1d7434a8579022e124c7f0926f018e08ca024c0252f4600fa012c01302b2002c004804902ee189c15d858d05de377c01282d901620814141404987be00f62eb8047007a056c00482ef0f360eb4054801f002605641bd835d07ca1ffc40092ab050602c40bb87730576009405f804d094100f600482ef26fa4aac3ff83e106f5009615d801302b23a243d6880101520eb442c83e4803f077c0098159003e0554b174003807e12843ad803d0eb600fc00f80250012098402482ef00260564782827f00060aec3408176800738ec25083ad002600242c681e32ece05a40b287ff10024aac0fd87ad017e000c14140498efe00fa01ec03d055a056a016c75b0091007e004803f05de098400f85d6804b0024093401f875a0b92004c01f0026056406884a10012009401683d512ce1b1c36d849716d60614412878902ed00b6038804a804b01c401680250026056406884a100160024363849716d6061429188250076065a016c8510eb2018a012c01302b20344250800b001201c4025802d0d8e125c5b58185019a009401d836f21fe43c4869935b0606438a038c01f0012004c0ac87a90d8d012e025800906e9018e05a82bb0026056401185f301a2128400586eb0cfa092401f404b802605640118009293e004c0ac801f254e0024011875903be208c8b5401f802605640048023003e0aec2c6817700e2018c049804b02b603bc15280b70ef9018e0bb801f0026056404e83290e42018a038c177003e004c0ac8071013a0ca4390835680e305dc089804b80120f541b992f2802702bc02580ed01ce004c09b404b8026175c06a82ba8027012c0ad80af0026012c05d80e701c23f9c153837a809702bc1dc801301ce4f1c166804b275a5c6c0389693017101c605783690279012e05782cd009602bc43582cd07724f1c0e08071134e0dca038c20d015e21ac16683b901ce03f4038829d0daa023c1bd40af81ce01e406e963281531fa400487fa80973b2c05440498aea00f6071823a805f00f4025802f096e002c3aa403d8096001401781810b4a14ec2e180af007a26346f9954916de00dc024856d022202cc0788ee129a6030e33581f8815f03ac025802f0b8614ec2d28005030200f402480ff00de26346f98b6f0ada1334088809184120ba2025c18101d200bc025800b0969012e025950f02b203b485e404b830203a4b7780d8805f00bcab3803d009602443e0814902a258ba048c02f009602440c0803d131a5dcc0c34091807a0544113404badde00be0c0804b0a7602443ac83d1005e01b406980c3200d00be017804b0a7614e40da87591b120564054c0ed06ad02461b48758811319a47cc85ac809706040258531011202bc01e809100da034c846944281230f4401e94df013a00240ac92e5015603b40548090815f1d64044c18104a5012e0c0803d1319010e3b3841f130a13e2017c02f01d63d7434a802f0a7600140579626805f00bc02181810eb25344069836928860c4c2a6404382b203b40218355034242aa021c8570d2a0da40c0898d0a7206040838530805f00bc01ec36901e500be025803d0d2a0014017803d0096010c34a97470302002c044830f0a9a0cda044d3271b921864375404381b20f444b38694807b012c0c08539007a505c2988107030214e4aa485690ab614c43948727098a5bbc02181490e1e00bc27e842d2002002c06f4043a7d65abc086403d8a7213140258181066e1c0c39380892a92156c2b4810f007a128401793eb2d5e1c4c1b8970d09fa090498084890086154a087c04b03021c0c19b87270e520224083800b021e0b149f3860b0d5d043eb5783710dd5041e29c872702b203b416d93eb2d5e0632044c1811319012e29d818106b5012602595410302520c29d85a506ce2634296856d0ade012cadb8df3028a01242f5810f2f5a041a024c367058a05f402480251b66014c044410f80960d9c0c0898d2b6e1b842b98216815f060429d85a506ce263429685710a62012cadb835b028a17acadd948305ea0bdca3885af015e3b8400586e1092a0d640c640af86ce263443e8107065650dc02e854d0bfe) (ReplayFast.packedGroup 6 0x138c0078080821706d41ee40e3927605fc98640bf838602fc0f88065137e0f6ca39851a803f038c00f807102a1038e00f80710cd6256c071814e803f007c086810b00f10436086810b12b612e40a7805311050436085895b0dbe1b6c0a78079006e220a085c95b0eae1b6c074c00b0215038e335804912b625d421a81f8817719ac04e80bb004b009421181f88177027401d84211012106c01780250846129478482d08097027405984c5024e06a4366403781760274059813d0095009601280e9013a016c02f802f01c607e2012c09d022a009401b81bb021a14a444a8146821b0274871402581660274012807481db02cc04e8025011e13144cd883681d302cc04e802501d2266c95f40e981da02cc04e802501d2045486040ed883602cc04e802501d200ec91b88090e7648f2074c03b25dd039636286c324e5038e29886410166065206cc00f002a01d205dc8950175027e13b809e817702cc04e810d0a5602ec25280b3013a04347cc852a817702740c0810d026d026e007886481230f14451408b898a049a042d25924ee0c7490e4081a61a15da029c09d00c6007c06c80b5013a4d8c09e401f8db654da00dc06d004a1594059935700a6006c040814f020e050c097401b80a601b401280b326ae007c00d8697010202149ab80e4810b1b94a44814e8103174c029806d004a02cc9ab8061a1a6438c18190f08037014c031801b2256440a00dc05300da009405993570122045400f80fb00a6018c036801b01c603a43ab401b804a02cc00d806f00da4d5c029814f0842062408a880905a1006e029806300e2045400f808b004a02cc2b585690ab61594037806d0176026c04081310396045c0a4828115ce01841e0858d00362f0c3da8241118a5a24a1b82910e99007e029802500de021400f856508e604c407681490cf5007e0428053003d03960729253237648dc23786bd1b45039617c9500812349d492b8319247502160298025010a15cc031806d01664d5c335813e810b014c2b9806300da00940599357027e014c03180710ae6040c048808500da009405993570db62104157844f2582027e1478c8c8123014c081806300da0094059935700fa159408a806f01ca024403880bb0db6053404f8841055e113c09a948503b65a64a7440bb80a6009403680b326ae1594031814d027d027e23c8130812301b40128565029a024402980cc8123014c036802501664d5c08a80bb029d014e01285670ab6027c080806f00a604cc048409f8052027c08a8025007a01ec005806d01664d5c2ad8d69024a08440fc409f801619ac08a8025007a01ec080806f00a6002c03680b326ae01f42b585690ace15940ab897512b64d2c0c68159013e5eb40aa94e92d8e3734135829313460ae4ba441558482055406189650776115a04fc00b12ea027c1eb867726721a3a0acc619031205820abc115004a00f403d810100de014c005806d01664d5c2b3855b0aca055c0c68573083e08440a695c326020a043398481216d055e012803d00de002c03680b326ae055c20f93012cb5055e12786c124f5055611a8bc282a325d421a414f829e484490483192431053e0a7922d0622494a0a7c303063a48da074d3c701a65a240ab400181d2000205ec0bd000104ce099800081330264000414d831e00020a5c20f0001051645480008283074c000413f842e000209ec1a7000104ae095800082770d6c0004139af5e000209bcb6f000104c614d8000825f0d340004127982a0002090c2530001047e10d8000823306ac0004113ab1e0002088c90d0001043e2328000821b161400041079222000207ec889000103de443800081e7096c00040ef8b8e0002076cea5000103ae4a8800081c318dc00040dfaa36000206eceed00010366adb800081ab53cc00040d1915e0002067d50f000103369f88000818f29e400040c3aab2000205fceaf000102ee8988000817322dc00040b7914e000205ad403000102ce2d28000815f16ec00040a98b720002052c5370001028e29e8000813b14ec000408f8b1e000203ec5a7000101c63a9800080c7173c000404d8b9a0002025c5c9000101262e28000808f1704000403f8b7e000201ec5bd000100b62c88000805308e400040258002009408a90e30052179c87885730606434a014c001216612cc08080c312b6174c9af91010f3e43fc13b82fa804b2254000806f00da00942f385c90ae6069a012c0010966014c080948d282e10d438f897502623b4413b82a2803f08c4000401d8002067438b84d511f6132414d4013a2163ec423190d480135584000400382da03da000c02902ee007c012801302b2000c15d82232e56000413083410e89000600082d88007000416c801f004a128409083cf15b500060128003005a53f40048001000600743c29597004a038c3aa804d0042155200ec025003a1d541f9401d8006009401f4001800605dc1dd801f033a0094004801302b2003c00a801d038e097c0d28001007a1f540c8803f81c6209c00f80250942004c0ac875500fa41ea01ec003004a00b2001c1770776009400981590006033c1704003807a05dc009815904ba009400183d7096258b40ff403d87a600942434029807e0f7c00f819d0079007e2eb801f0026056431380250d221ff40148339004a05c4014c01f0126009401481410936)))) (q (q (ReplayFast.packedGroup 6 0x2c03c4023a1ea00a48858081063a008c86b40298f16174c115402380be00ec0434021815e02f200bc00b024e46ca008c0171106438c008800b21fe0c64878401d86ee237c1ba40118ba6004200cc46f00a9005e0088573001602d2008c0110016053c00e8017003246c4810925301f653840319257003e1aec01140198016007400b8019005203ec01080628053409418e901c8043007c0728022803b0044005814f0052220c00e821d0162002c008814f0c920a740108019050a005c05a89752e8e596c042870519c900a60058011086a053a011c8f11b310086008801d0016005c0a784350016087405891b124a6091c1428649053a495c35d8be2803b002c00e8905003a008418e8011282e45fa010c01d282e45b200ec00b0022053a00cd1bb063a468200bc0e90023002c44a80608017005c008800b0032225421a8883291a25d4052965a8033004400580210ba600ec4ad841f003a4c0400c401d8042174c4ad80110092596c00e8021804200a409f4021801619ac08e4019807a008401f4017801619ac00880190046005c0218049291a00f2021c0192376005c01180190022523488686b72215005e00b939f03f2008c00c8011009200f40248017273e008c008817304c5008e00c801f2225006600b939f0022002c021801f12ea013c21a80190d76008a027c00b28cd010e021826300221b04027948d0031013e024948d02dd010e008804f00860082027c011007e010e024965a807f4a4c35d91ce807b008494440279b16046c6cd4017802e00a4889801100164c0400b80290042177c01386bb239e4d8c21a8018804f00440059301002e00a401085df25264d8c21a8023a44e0c44925402180421acc1be4021a51a1adc8e5401780164c040088049003e19acb2d4011802e004400ec00b00764c0420f40178022002c97b8011002e002c0808d99003a0124a468130803b004400e81f900164bda00ed48d0021005e008800b2df1004e86c90cf08f63fa2008c021007604040108013002e009c9af800b083e10748fb85e1011e09dc0088b6500fa008c624801d11da2094264892c803b03447684011801600849af810123ee09dc64980e7018e099c20e80170022024c00e80d5028a161c1c383a71a3e1c740508c48803b039c063826700162bd41d683612bf24e6464f81411001005e005801101264d7c063810101ce003420e91f704ee00fc01e84c509d6005c00e833d04ce327c5e08b64802f003400b805b021d00f601f800d083a023c00a841f0c3e13fc0029109007a3a14021403f801a10740478015083e2614054804909c63a7449640118202006c06d809d273e10742f185e1002213440714021802600a421a802100920472010c02903f1004e0058d99020217a408b803f015201240798133000a004ca0b888300be145c0e2802701c624b40fb88ed0042333486f4013822e00fc0058975020202a407980291b32040400980e704ae03fc09a831101ae3fa48568fa921b20a2402780c91da904d67d58463219d035e18880d71fd104ce0808117014a220c005803f015203cc024897500523664098c01321de0c4486f4117822e505c2ef802912b207e208bc11701fe402a097c0b3011e1314496411781fe0a740058cf081c702a401f80e281e717a42ef939f083e138c071c00f001a0014228975881a308f4068409783820e341cf809704ea5e6a06dc0a30035036682990510606413a05ec0ef110643f410590ef0632174c889404d80fa018c026808f0a89021e29080bc8103442c87a831921cd014e0088382803f014c00f8069003e0124032895b2a6e065a032c053003e011c024867d000a17d4032851901c64e4c007930c80cb1b6c043801f0092065c00f80650a8a19f42fa80af008e001404091f6810f014c034801e80cb014c0d7801e80a7007c05780470092045c36d895b00ca024c0438053014603640da81b90146065c99993ef2eaa090419b82ff140a13dc0e8809523a9036633e85f50c321c449c280d92619030e09890da810f007c03280930092014c441801f00ca024c05181170092014c4ad86d10db601c40dc81b500de04bc092808711ca0bfc6e68e1f05fa1cbc16480da810f01b40da81b90092014c33e85f5015e011c099872f0312030c39580f30be2274c174846b010e08b2061cdc10c9e030c3818e1f050104ce03681b50372028c02480530da21b6c05780470266036c09596c703a2030c05b83eb0482370407d86210426153206dc06f00da0bfcbb48dcd09ce580c70f86530722036c38e949e826701b402989d3059e030c174846b0502021c1cd9760825f028c33e85f5015e011c02486190e22038c9c2406580ca045c00f8049008e1b6c4ad8133025d04960928135063a0c0c9224135a41a0c649124133832e19f42fa800501c6146a098d0f9063a443a097c01f022e012436d895b017f220c0cb406592b6045c36886db00e2007c05780470092065c0328883000a19f42fa8197014a146c0ce867d000a505c49d812f1da20a74a768a1d13aa0d8430a4065800a007c0248047015e045c36d867d0bea256c05f819700ca04c4990851a8263045c36d895b003e01244df8196817f02fc0cb412f8cea4c3449d81c5001e21da093d1a90622467a092d26104e648ca08bc95b02a254dc09f410da46a498c18892168103) (q (ReplayFast.packedGroup 6 0x3c01d803d007e003c0498041005201f400380e08083367c1d68d9b054202440918d3702222cda01fc03d0052003c05a80931b360d8404880312bb634da01ec0711ab500ee6cf80379ab62ac45e28bac8063366c2ea8bac805f00a400584b8805b003c03c4029801e00a2012c5450021007600580bc801f007401785d3216600dc01d8031004a00bc36e800f001600cc0538495018200b44db8277080e19a419d8efc806f00ec02b80368077003c012802f0dba1b840058033149a002c910927d092a080201bc025005e1b848e1402f801e220c01781f88063045405c402f801e00ec20f861f03120ff2012c025001e220a012c01d03d2174c0078883004900b632289b70cd1009600e8060801f009404e8011001e070401680f10132041c01e9375025d003e0178025001e4e7c2528025001e3d7420d809d07f9003e067802f013a01c4007801113c600441d984c5011e042440080f4801f0014012802f013a02cc04789d9001e04e407584a512560af2012c031013a0092018c037007e00bc04e86e1112a04ec08f81a9035a19043968895023e372437c8031008900fe04e804b011600442088138803b010404e803f1106028c2b98049003a010c0248fb921be445c23190bd012a2932022c067223d010e36e811c808300fc00e809d0066125201fc09d003a06e4051803f0082010c218878b2e8e1c32021c09d00e606bc3984041814615cc020403f814615cc01f8041a7de065c04e9060807f028c2b9809d008200740dc81af007e010cba3940b027d010e04e80a3037206bc01f8573008608a403980d90a1e43aa021c09d014606e40d7803f0ae600ac39b8050807f15cc039843101f21e2cba380c3007e00aa020c09d1106007402181af013a01cc020802a808702740518189273e082a00ec09d009e010c051800b0ae606e40048059003a41848fa89130089007600e97210249013e051800b0ae606e40d78009013a015434a804f0f1641840e7805b23e241c4392889e80b71cdc87c405580aa028c0058573037201b40da809d00b202fc17f803129d60b1c23040598016028c04e805a80ab0194051800b0ae606e405c806f036a002404e805500b2016eba38841010d016600582ff080a4b0410c94530312220c00e810d0e6e049202ac0b70146002c004809d0d2a113c87c4053805a01c40894045a456493c181926e80831f1c82d403d8082011405b4039a0a2415c18c9052806b001c2a24023a8ea01a40cb40078146001c03c401d80aa057a003c0a51106001a00cc00b0206017c6ea4007800e19ac0058019032d001e00c800b017a007c0518007001b016c01c809e800f002c00c8197006a028c049800b017a007c003801900e20074006912b007a185c334864501f610dc01190f7213e42c400580e721c203640658fec807b3c3400580bd003e001401080a3014a01dc5ea979b09ca042ca98401d801600f2006c00b017a01c400c80070146024c00e800d007b5b041bb81f5007a03ec01a94b9211647748b190191bca479a006c08f0016007405e80830ada006400f802100b2003402980c50852502a02ccf0d001602f4041856d003e023c056805903164a9202cc0830c2e10a4334401d801602f400f86790dc9006600580bd003e028c01d805b26be0014047802109c60062003c00b017a007c0028021011e022400384e326be00ec00cc41f0bc2025c49a8576800f02944418007001602f403880158cd6065a003c0a3014202140038f0d00b2356c19f8d54800f029405180890142002c04980bd003e10dc011808520c203ec895807700ba0a7402f8015015a00ac76887f3066e007472f82f300320c0c22d8feb000e43a2042c07700be0212050c0350113028c02d800b007600e405e801f013d010e02f804280b7002c3ef40218016008202ac05506060c748f440598ba60f7c00483770f8a2254028d0bf0606430200cc0090032436a018c2fd05fe0eeca754019a1ae181486c866f0016006402d805d00b24274768805100be036200cc00b00ee53dc01a809e80130274051803103720024044841b0f16028405c81af03ba166c0158415003244ac86f401989ee0d7c8c9906f23b647848af82a50616143c00c40a18cd602260518573013a013a043c431032d013e00580be801300240dc80a3013a002c043939f009d021e2ef8009014602742188573010b002c0cb4055a3be0c648ed40098372015405c80310146027420d81b5035e022430996990c2e0214095800920c2112a042c8e5208244fc8f191a504960b5c5f440558cd6028c2b980548103028c2b9405583720274005804f835e03e40cb403f8e0a1c8c69e4031813a220c18e830321ca00fc181809d110606bc82881b9036a06740278613205e43ac01890c0809f06e40d786691f3202243228d33009e0c241839174809f375c8b0403f813a00fc441830308b6439a021c00b0f16526c374403f803e027401f8883063a0c0c924403f803e0c0c04e81fc802f010c00b800b007e0954a4681c88087002c02140178016005c021c41b039200ec21086b12601005e005803f0392005c36186bf23460c0ca4691ac802f002c01f80170d8243ca00bc00b0392523400b403f8d6219aa01ec00b06ee081c8ca400f921e02cc499808f098a15dc0f5841f001e00342174023833a440405280230053) (ReplayFast.packedGroup 4 0xe08a807b006606bc01880330146012400f8925002e01cc9cf81890005007e01888830066003c02480148007000c3984017822a00cc004800b0062003c3358023002e510c397801f025a13dc0468ac6803f47cc83a917d23720914bef4017802e527cb258ef6802f00cc00b80df036e39da001c00f0005005e01980a30062003c01d800b0012034c08c95a1003e1a543978017025a0cbc936403b806600c4007800300763804aa5837f02520124858403b801e00cc00180a30d2202ac01b90f51f5a285c71581671b321c1417c90f9260e43ca019c01b006600ec80383b7143100ee018801b06fe00ce01d80310036045403980332dd602ac03f83b701ba401c3978129033625143c593728077045403d801f27623ebc018801b00660b5201bc00f097100c6076800f0175009e01d8031007a00fc68983f31a6e00dc6cd80290f62009c67084dd293e30a4382821f22dd00fe1698031007a003c01f81bf00f500fe01880fd192900ee0188029007e003c01b854500a6024c2068040806f00a401e80bc806300f4014800f007603dc6ad803101de00dc0214031801e024c1b0803d005200ec07b803080772cdc00780932b0200f40148d9b01de013401d4043829601ca01fc03d007d010659b8d9b0e0a1764746403f8052018a01ec03f00e2))) (q (ReplayFast.packedGroup 3 0x67403c40098012024a000c02300160004014866b02a500a602f948b0016225437440238016061c000c0010016008c07785728047005400e4001800201e2001c0030125007e7f682151fd5003e0078092803b00740124013884600a409f86d5004e004c18185ec8037003c01a401780ee01d400ac011001f06bc00a40098012003c25c80150242003c335822e802b0004007809d0092220c00a809d1106002400080490372028c20d939f282200e4441841b00e6005c0c4802a802f143c0824009801e006c3358081013a0004441813e800300040048036800300040078063014615cc44180148013006c004800b21f9) (q (ReplayFast.packedGroup 2 0x1c005800900021b5400680fb004e17b400f801308e90036002866b00021b6c00a800700160032004c895000b00440008047000a006c0038009002a04fc00c805f0a2e1d9404d8016800f004400385728013004400a80b300420092000c00b00c6000400480150a460072004c00b017a01aa000c0010012) (ReplayFast.packedGroup 1 0x178003000200140074003800600160ce800480030334000802c800b01e4000c0050cd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36266 : (runProg 6 (evenMask 217) (s36266,get4 s36266 0) p36266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h22 h44 h60 h62 h63 h64 h68 h80 h84 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36266 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,Z7086,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4792 u84 84),Z7727,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5359 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6134,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R (R Z7398 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z1149,(R (R Z4957 u22 22) u102 102),(R Z7830 u44 44),Z1149⟩,⟨Z2001,(R (R (R (R Z5472 u22 22) u63 63) u100 100) u127 127),Z2001,Z2001⟩,⟨(R u62 Z2742 62),(R (R Z6320 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u68 Z392 68),Z4165,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u68 Z392 68)⟩,⟨Z1358,Z5110,Z1358,Z1358⟩,⟨Z2186,Z5602,Z2186,Z2186⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z6484 u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z548,(R (R Z4555 u100 100) u102 102),(R Z7614 u44 44),Z548⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3349,(R Z6672 u64 64),Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R Z7145 u44 44),(R u65 Z30 65)⟩,⟨Z942,Z4821,(R (R Z7753 u44 44) u64 64),Z942⟩,⟨(R Z1762 u100 100),(R (R Z5386 u84 84) u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,Z3829,(R (R (R Z7416 u16 16) u44 44) u80 80),Z285⟩,⟨(R Z1199 u88 88),Z5007,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2046,(R (R (R Z5498 u22 22) u63 63) u127 127),Z2046,Z2046⟩,⟨Z2817,Z6350,Z2817,Z2817⟩⟩,⟨⟨Z471,(R (R Z4256 u22 22) u84 84),(R (R (R Z7488 u16 16) u64 64) u80 80),Z471⟩,⟨Z1393,(R Z5150 u100 100),Z1393,Z1393⟩,⟨Z2223,(R Z5653 u100 100),Z2223,Z2223⟩,⟨(R u60 Z3008 60),Z6536,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4608 u102 102),(R (R Z7645 u44 44) u88 88),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R Z5278 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3432,(R Z6900 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,Z7254,(R u65 Z68 65)⟩,⟨Z991,(R (R Z4858 u63 63) u127 127),(R (R Z7781 u44 44) u64 64),Z991⟩,⟨Z1830,(R (R Z5423 u22 22) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6238,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,Z3877,(R (R Z7435 u16 16) u80 80),Z317⟩,⟨(R u29 Z1255 29),(R Z5058 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z5536,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,(R Z6402 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z497,(R (R Z4336 u22 22) u102 102),(R Z7532 u44 44),Z497⟩,⟨Z1416,(R (R Z5189 u63 63) u127 127),Z1416,Z1416⟩,⟨(R Z2290 u100 100),(R (R Z5697 u63 63) u127 127),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z6576 u44 44),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4719 u63 63) u127 127),(R (R Z7671 u44 44) u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1552 u126 126),(R (R Z5315 u22 22) u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2473,(R Z6054 u88 88),Z2473,Z2473⟩,⟨Z3488,(R Z6958 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,Z7310,(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),Z4909,Z7805,(R u93 Z1077 93)⟩,⟨Z1942,(R (R Z5446 u22 22) u103 103),Z1942,Z1942⟩,⟨Z2651,Z6280,Z2651,Z2651⟩⟩,⟨⟨(R Z350 u103 103),Z4032,(R (R Z7453 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1329,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1329,Z1329⟩,⟨(R Z2162 u44 44),(R (R (R Z5565 u63 63) u103 103) u127 127),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2883,Z6440,Z2883,Z2883⟩⟩,⟨⟨Z519,(R (R Z4420 u63 63) u127 127),Z7579,Z519⟩,⟨(R u60 Z1432 60),(R Z5216 u22 22),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),Z5738,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,Z6622,Z3317,Z3317⟩⟩,⟨⟨(R Z745 u16 16),Z4761,Z7693,(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5335 u84 84),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z6092,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3546,(R Z7035 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7099,(R u1 Z12 1)⟩,⟨(R Z905 u22 22),(R Z4800 u22 22),(R Z7734 u44 44),(R Z905 u22 22)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5367 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),Z6146,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3794,(R (R Z7402 u16 16) u80 80),Z244⟩,⟨Z1158,(R Z4971 u103 103),(R Z7836 u64 64),Z1158⟩,⟨Z2033,(R (R Z5476 u22 22) u102 102),Z2033,Z2033⟩,⟨Z2764,(R (R Z6326 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z414 1),(R Z4194 u22 22),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u1 Z414 1)⟩,⟨Z1370,(R Z5119 u103 103),Z1370,Z1370⟩,⟨Z2203,(R Z5610 u100 100),Z2203,Z2203⟩,⟨(R u60 Z2962 60),Z6496,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z555,(R (R Z4560 u100 100) u103 103),Z7620,Z555⟩,⟨(R u93 Z1485 93),(R (R Z5257 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z5792 u102 102) u103 103),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3378,(R Z6688 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7169 u64 64),(R u1 Z40 1)⟩,⟨Z959,Z4831,Z7766,Z959⟩,⟨Z1787,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z1787,Z1787⟩,⟨(R u49 Z2576 49),Z6198,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3855,(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z296 u102 102)⟩,⟨Z1208,(R Z5017 u100 100),Z1208,Z1208⟩,⟨Z2050,Z5515,Z2050,Z2050⟩,⟨(R Z2836 u103 103),Z6360,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z477,(R (R Z4280 u84 84) u102 102),(R Z7494 u44 44),Z477⟩,⟨Z1401,(R Z5159 u102 102),Z1401,Z1401⟩,⟨Z2235,Z5658,Z2235,Z2235⟩,⟨Z3045,Z6546,Z3045,Z3045⟩⟩,⟨⟨(R u68 Z593 68),(R Z4636 u103 103),(R Z7652 u88 88),(R u68 Z593 68)⟩,⟨(R u29 Z1501 29),(R Z5286 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R Z5849 u63 63) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3439,(R (R Z6936 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R (R Z7293 u16 16) u80 80),Z88⟩,⟨Z998,(R Z4869 u102 102),(R Z7786 u64 64),Z998⟩,⟨(R u45 Z1873 45),(R Z5427 u22 22),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),(R Z6248 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z3946,(R (R Z7441 u16 16) u80 80),Z323⟩,⟨(R u93 Z1287 93),Z5067,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R Z5542 u100 100) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2864 u64 64),Z6412,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z501,(R Z4351 u22 22),(R Z7549 u44 44),Z501⟩,⟨(R u60 Z1420 60),(R Z5197 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5709 u100 100) u103 103),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6584,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z671,Z4737,(R Z7675 u88 88),Z671⟩,⟨(R u29 Z1556 29),(R (R (R Z5319 u22 22) u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2483 u80 80),Z6064,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3495,(R Z6971 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3739,(R Z7325 u44 44),(R u65 Z129 65)⟩,⟨Z1127,Z4931,(R Z7811 u64 64),Z1127⟩,⟨Z1948,(R Z5450 u22 22),Z1948,Z1948⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R Z6298 u16 16) u80 80),(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z356,(R (R Z4048 u63 63) u127 127),(R (R Z7457 u16 16) u80 80),Z356⟩,⟨Z1336,(R (R Z5092 u22 22) u100 100),Z1336,Z1336⟩,⟨Z2170,Z5572,Z2170,Z2170⟩,⟨(R Z2891 u88 88),(R Z6454 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z529,(R (R Z4467 u63 63) u127 127),Z7586,Z529⟩,⟨Z1445,Z5222,Z1445,Z1445⟩,⟨(R u109 Z2320 109),(R (R Z5749 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3321,(R Z6630 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z750,Z4770,Z7699,Z750⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5341 u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6106,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3563,(R (R Z7072 u16 16) u80 80),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R Z7110 u88 88),(R u65 Z21 65)⟩,⟨Z926,(R (R Z4805 u22 22) u103 103),(R Z7741 u44 44),Z926⟩,⟨Z1733,(R (R (R Z5373 u84 84) u100 100) u102 102),Z1733,Z1733⟩,⟨(R u113 Z2549 113),Z6156,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3813,(R (R Z7406 u16 16) u80 80),Z262⟩,⟨Z1167,Z4980,(R Z7842 u64 64),Z1167⟩,⟨Z2037,(R (R Z5483 u22 22) u103 103),Z2037,Z2037⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6334 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4219 u102 102),(R (R Z7477 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1383,Z5131,Z1383,Z1383⟩,⟨(R Z2210 u44 44),(R (R (R Z5624 u63 63) u102 102) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6508 u44 44),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z559,(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7632 u64 64),Z559⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),(R Z5802 u102 102),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,Z6704,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u1 Z44 1)⟩,⟨Z980,(R Z4840 u102 102),Z7772,Z980⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5404 u84 84),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2586 49),Z6210,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z300,Z3863,(R (R (R Z7426 u16 16) u80 80) u88 88),Z300⟩,⟨Z1218,(R (R (R Z5035 u63 63) u103 103) u127 127),Z1218,Z1218⟩,⟨Z2056,(R Z5524 u103 103),Z2056,Z2056⟩,⟨Z2840,Z6366,Z2840,Z2840⟩⟩,⟨⟨Z484,(R Z4314 u22 22),(R Z7506 u88 88),Z484⟩,⟨Z1407,(R Z5165 u103 103),Z1407,Z1407⟩,⟨Z2239,(R (R (R Z5671 u63 63) u100 100) u127 127),Z2239,Z2239⟩,⟨(R Z3049 u124 124),Z6554,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z601,Z4659,(R (R Z7660 u44 44) u88 88),Z601⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5293,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5865 u63 63) u127 127),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3455,(R (R Z6940 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,(R (R Z7298 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1007,Z4884,(R Z7796 u64 64),Z1007⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5434 u22 22) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u113 Z2617 113),Z6258,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z4000,(R (R Z7445 u16 16) u80 80),Z331⟩,⟨Z1304,(R Z5074 u84 84),Z1304,Z1304⟩,⟨Z2133,(R (R Z5551 u102 102) u103 103),Z2133,Z2133⟩,⟨Z2868,Z6420,Z2868,Z2868⟩⟩,⟨⟨Z506,(R (R (R Z4368 u22 22) u63 63) u127 127),Z7564,Z506⟩,⟨Z1424,(R Z5204 u84 84),Z1424,Z1424⟩,⟨(R u45 Z2301 45),(R Z5719 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6604 u44 44),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z695 u16 16),Z4751,(R Z7683 u88 88),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5323 u22 22) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2487 u80 80),(R Z6074 u44 44),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3501,(R Z7000 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),Z3759,Z7345,(R (R u68 Z188 68) u84 84)⟩,⟨Z1140,(R Z4939 u84 84),(R Z7817 u64 64),Z1140⟩,⟨Z1984,(R Z5458 u22 22),Z1984,Z1984⟩,⟨(R u49 Z2688 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R Z4120 u63 63) u127 127),(R (R (R Z7461 u16 16) u44 44) u80 80),(R (R Z374 u4 4) u16 16)⟩,⟨Z1347,(R Z5096 u22 22),Z1347,Z1347⟩,⟨Z2175,(R (R Z5583 u63 63) u127 127),Z2175,Z2175⟩,⟨(R u49 Z2913 49),(R Z6462 u88 88),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z539,(R (R Z4511 u63 63) u127 127),(R Z7596 u64 64),Z539⟩,⟨(R Z1462 u124 124),Z5229,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2324 109),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z6644 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R Z773 u80 80),Z4777,Z7709,(R Z773 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5347 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6114,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R (R Z7076 u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7120,(R u65 Z26 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4812 u22 22) u63 63) u127 127),(R Z7748 u44 44),(R Z932 u84 84)⟩,⟨Z1758,(R (R Z5378 u84 84) u100 100),Z1758,Z1758⟩,⟨(R u113 Z2553 113),Z6170,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z275,Z3824,(R (R (R Z7410 u16 16) u64 64) u80 80),Z275⟩,⟨(R Z1195 u88 88),Z4991,(R Z7852 u64 64),(R Z1195 u88 88)⟩,⟨Z2042,(R Z5489 u22 22),Z2042,Z2042⟩,⟨Z2797,(R (R Z6342 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z460,Z4235,(R (R Z7484 u16 16) u80 80),Z460⟩,⟨Z1389,Z5143,Z1389,Z1389⟩,⟨Z2219,Z5638,Z2219,Z2219⟩,⟨Z2999,Z6524,Z2999,Z2999⟩⟩,⟨⟨Z563,(R Z4602 u102 102),(R Z7637 u88 88),Z563⟩,⟨(R u93 Z1493 93),(R (R Z5269 u100 100) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,Z6887,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3680,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z985 u84 84),(R Z4851 u103 103),(R Z7777 u44 44),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),(R (R (R Z5414 u63 63) u84 84) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z6224,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z309,Z3873,(R (R (R Z7431 u16 16) u80 80) u88 88),Z309⟩,⟨(R Z1223 u22 22),Z5042,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R Z5531 u63 63) u127 127),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2846,Z6382,Z2846,Z2846⟩⟩,⟨⟨Z491,(R Z4327 u22 22),Z7522,Z491⟩,⟨Z1411,Z5173,Z1411,Z1411⟩,⟨Z2272,Z5687,Z2272,Z2272⟩,⟨(R u60 Z3061 60),(R Z6566 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u68 Z611 68),(R (R Z4692 u63 63) u127 127),(R Z7665 u88 88),(R u68 Z611 68)⟩,⟨(R u93 Z1529 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2466,(R (R Z6044 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3462,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3718,(R (R Z7305 u16 16) u80 80),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1042,(R (R Z4897 u63 63) u127 127),(R Z7800 u44 44),Z1042⟩,⟨Z1934,(R Z5438 u22 22),Z1934,Z1934⟩,⟨(R u60 Z2645 60),(R Z6268 u44 44),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z343,(R Z4019 u103 103),(R (R Z7449 u16 16) u80 80),Z343⟩,⟨Z1322,(R (R Z5078 u84 84) u100 100),Z1322,Z1322⟩,⟨(R Z2157 u44 44),(R Z5559 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2874,Z6430,Z2874,Z2874⟩⟩,⟨⟨Z510,(R Z4388 u102 102),(R Z7572 u88 88),Z510⟩,⟨(R u60 Z1428 60),(R Z5211 u22 22),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5728 u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z6612,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z720 u80 80),Z4756,(R (R Z7687 u64 64) u88 88),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5330 u84 84) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z6082,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3512,(R Z7020 u44 44),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u84 84) u100 100),Z3763,(R Z7381 u44 44),(R (R (R u68 Z192 68) u84 84) u100 100)⟩,⟨(R Z1145 u88 88),(R Z4948 u84 84),(R Z7821 u44 44),(R Z1145 u88 88)⟩,⟨Z1995,(R (R (R Z5464 u22 22) u100 100) u102 102),Z1995,Z1995⟩,⟨(R u113 Z2719 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4155 u102 102),(R (R Z7465 u16 16) u80 80),(R (R Z379 u4 4) u16 16)⟩,⟨Z1354,Z5103,Z1354,Z1354⟩,⟨Z2180,Z5593,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R Z6472 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4535,Z7606,Z544⟩,⟨(R u29 Z1468 29),(R Z5238 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R (R (R Z5773 u63 63) u100 100) u127 127),Z2329,Z2329⟩,⟨Z3335,Z6660,Z3335,Z3335⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4785 u84 84),(R Z7715 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5353 u84 84) u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6124 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3616,Z7089,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4794 u84 84),Z7730,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5362 u63 63) u84 84) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6136,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z227 65)⟩,⟨Z1151,(R (R Z4958 u22 22) u103 103),(R (R Z7831 u44 44) u64 64),Z1151⟩,⟨Z2030,(R (R (R Z5473 u22 22) u102 102) u103 103),Z2030,Z2030⟩,⟨(R u62 Z2748 62),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4175,(R (R (R Z7470 u16 16) u44 44) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1359,(R (R Z5114 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2187,Z5603,Z2187,Z2187⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z6488 u88 88),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z550,(R (R Z4556 u100 100) u102 102),(R Z7615 u44 44),Z550⟩,⟨(R u29 Z1475 29),(R (R Z5246 u63 63) u127 127),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),(R (R (R Z5785 u63 63) u100 100) u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3372,Z6674,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,Z7148,(R u65 Z32 65)⟩,⟨Z943,(R (R Z4825 u63 63) u127 127),Z7754,Z943⟩,⟨Z1765,(R (R (R (R Z5389 u63 63) u84 84) u102 102) u127 127),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6184,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z287,Z3830,(R (R Z7417 u16 16) u80 80),Z287⟩,⟨Z1200,(R (R Z5011 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2047,(R Z5499 u22 22),Z2047,Z2047⟩,⟨Z2820,Z6352,Z2820,Z2820⟩⟩,⟨⟨Z472,(R Z4264 u84 84),(R Z7489 u88 88),Z472⟩,⟨Z1394,(R Z5151 u100 100),Z1394,Z1394⟩,⟨Z2224,(R Z5654 u102 102),Z2224,Z2224⟩,⟨(R u60 Z3009 60),Z6538,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R (R Z4619 u63 63) u102 102) u127 127),(R Z7646 u88 88),(R (R Z589 u4 4) u44 44)⟩,⟨(R u93 Z1498 93),(R Z5279 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),(R (R (R Z5834 u63 63) u103 103) u127 127),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3433,(R (R Z6902 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7269,(R u65 Z69 65)⟩,⟨Z993,(R (R Z4860 u100 100) u103 103),Z7782,Z993⟩,⟨(R Z1839 u44 44),(R Z5424 u22 22),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2604 113),Z6242,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z319,Z3878,(R (R Z7436 u16 16) u80 80),Z319⟩,⟨Z1278,Z5060,Z1278,Z1278⟩,⟨Z2107,Z5537,Z2107,Z2107⟩,⟨Z2856,(R Z6404 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z498,(R (R Z4338 u22 22) u103 103),Z7533,Z498⟩,⟨(R u60 Z1417 60),(R (R Z5193 u22 22) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2291 u124 124),(R (R Z5701 u63 63) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6578,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4720 u63 63) u127 127),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R (R Z5316 u22 22) u84 84),Z1553,Z1553⟩,⟨Z2475,(R Z6056 u88 88),Z2475,Z2475⟩,⟨Z3489,Z6962,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,Z7311,(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R Z4911 u100 100),Z7806,(R u93 Z1082 93)⟩,⟨Z1943,(R Z5447 u22 22),Z1943,Z1943⟩,⟨(R (R Z2675 u100 100) u124 124),Z6282,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4035,(R (R (R Z7454 u16 16) u44 44) u80 80),(R Z351 u103 103)⟩,⟨Z1330,(R Z5088 u22 22),Z1330,Z1330⟩,⟨Z2164,Z5567,Z2164,Z2164⟩,⟨(R Z2888 u88 88),Z6444,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z522,Z4444,Z7580,Z522⟩,⟨(R u60 Z1433 60),(R Z5217 u22 22),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),(R (R Z5742 u63 63) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,Z6624,Z3318,Z3318⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4767 u63 63) u127 127),Z7694,(R Z746 u16 16)⟩,⟨(R Z1628 u64 64),(R Z5336 u84 84),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2508 113),Z6096,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3547,(R (R Z7068 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,(R Z7100 u44 44),(R u1 Z18 1)⟩,⟨(R Z906 u22 22),(R Z4802 u22 22),Z7736,(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5368 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),Z6148,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3797,(R (R Z7403 u16 16) u80 80),Z247⟩,⟨Z1160,Z4974,Z7838,Z1160⟩,⟨Z2034,(R (R Z5477 u22 22) u102 102),Z2034,Z2034⟩,⟨Z2773,(R (R Z6328 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z415 1),(R Z4196 u22 22),(R (R Z7474 u16 16) u80 80),(R u1 Z415 1)⟩,⟨Z1380,Z5121,Z1380,Z1380⟩,⟨Z2204,(R Z5613 u100 100),Z2204,Z2204⟩,⟨(R u62 Z2965 62),Z6500,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z556,(R Z4563 u100 100),(R Z7622 u64 64),Z556⟩,⟨(R u93 Z1486 93),(R Z5260 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2338 45),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3382,Z6692,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3660,(R (R Z7188 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z960,Z4833,(R Z7767 u64 64),Z960⟩,⟨Z1788,(R Z5398 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2577 49),Z6202,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3859,(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z297 u102 102)⟩,⟨Z1209,(R (R (R Z5020 u63 63) u100 100) u127 127),Z1209,Z1209⟩,⟨Z2052,Z5516,Z2052,Z2052⟩,⟨(R (R Z2837 u103 103) u127 127),Z6362,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4296 u84 84),Z7495,Z478⟩,⟨Z1404,(R Z5160 u102 102),Z1404,Z1404⟩,⟨Z2236,(R (R Z5662 u63 63) u127 127),Z2236,Z2236⟩,⟨(R (R Z3046 u124 124) u127 127),Z6548,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R (R (R Z4647 u63 63) u103 103) u127 127),(R (R Z7653 u44 44) u88 88),Z594⟩,⟨(R u29 Z1503 29),(R Z5287 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,Z5853,Z2435,Z2435⟩,⟨Z3451,(R (R Z6937 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3704,(R (R Z7294 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1000,(R Z4872 u102 102),(R Z7793 u64 64),Z1000⟩,⟨(R u45 Z1885 45),(R (R (R Z5430 u22 22) u63 63) u127 127),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2614 113),Z6252,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z325,Z3979,(R (R Z7442 u16 16) u80 80),Z325⟩,⟨(R u93 Z1292 93),Z5068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z5543 u100 100) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2865 u64 64),Z6414,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z502,(R Z4355 u22 22),(R Z7550 u44 44),Z502⟩,⟨Z1421,(R (R Z5198 u84 84) u100 100),Z1421,Z1421⟩,⟨(R u45 Z2297 45),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6588,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z688,Z4738,(R (R Z7677 u64 64) u88 88),Z688⟩,⟨(R u29 Z1564 29),(R (R Z5320 u22 22) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2484 u80 80),Z6066,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3496,(R (R Z6981 u64 64) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,Z7330,(R u65 Z130 65)⟩,⟨Z1128,Z4932,(R Z7814 u64 64),Z1128⟩,⟨Z1949,(R (R (R Z5453 u22 22) u63 63) u127 127),Z1949,Z1949⟩,⟨(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R Z6300 u16 16) u80 80),(R (R (R Z2679 u84 84) u100 100) u124 124),(R (R (R Z2679 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z357,Z4073,(R (R Z7458 u16 16) u80 80),Z357⟩,⟨Z1341,(R (R Z5093 u22 22) u102 102),Z1341,Z1341⟩,⟨Z2171,(R (R Z5576 u63 63) u127 127),Z2171,Z2171⟩,⟨(R Z2892 u88 88),(R Z6456 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z530,(R (R Z4468 u63 63) u127 127),(R Z7587 u64 64),Z530⟩,⟨Z1451,Z5223,Z1451,Z1451⟩,⟨(R u109 Z2321 109),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,(R Z6632 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z767,Z4771,Z7703,Z767⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5342 u84 84) u100 100),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2512 113),Z6108,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3564,(R (R Z7073 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z7111 u44 44) u88 88),(R u65 Z23 65)⟩,⟨Z927,(R Z4806 u22 22),Z7743,Z927⟩,⟨Z1735,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6160,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z265,Z3816,(R (R Z7407 u16 16) u80 80),Z265⟩,⟨Z1172,(R Z4981 u100 100),(R Z7845 u64 64),Z1172⟩,⟨Z2038,(R (R Z5484 u22 22) u103 103),Z2038,Z2038⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6336 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4223 u103 103),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1384,(R (R Z5137 u63 63) u127 127),Z1384,Z1384⟩,⟨(R Z2211 u44 44),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6512,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z560,(R (R Z4591 u102 102) u103 103),(R Z7633 u88 88),Z560⟩,⟨(R u93 Z1490 93),Z5264,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z5803 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3393,(R Z6708 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R (R Z7196 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z981,Z4844,Z7773,Z981⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5407 u63 63) u84 84) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),Z6212,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z302,Z3864,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z302⟩,⟨Z1219,Z5037,Z1219,Z1219⟩,⟨Z2076,Z5525,Z2076,Z2076⟩,⟨Z2841,Z6368,Z2841,Z2841⟩⟩,⟨⟨Z486,(R Z4316 u22 22),(R Z7509 u88 88),Z486⟩,⟨Z1408,(R Z5166 u103 103),Z1408,Z1408⟩,⟨Z2240,(R (R (R Z5679 u63 63) u102 102) u127 127),Z2240,Z2240⟩,⟨(R (R Z3050 u124 124) u127 127),Z6556,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4671 u63 63) u127 127),(R Z7661 u88 88),(R u68 Z605 68)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5297 u63 63) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6030,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3456,(R (R Z6941 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3712,(R (R Z7299 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z1013 u4 4),(R (R Z4888 u63 63) u127 127),(R Z7797 u44 44),(R Z1013 u4 4)⟩,⟨Z1925,(R (R Z5435 u22 22) u103 103),Z1925,Z1925⟩,⟨Z2626,Z6260,Z2626,Z2626⟩⟩,⟨⟨Z332,(R Z4011 u100 100),(R (R (R Z7446 u16 16) u44 44) u80 80),Z332⟩,⟨Z1307,(R Z5075 u84 84),Z1307,Z1307⟩,⟨Z2136,(R Z5553 u102 102),Z2136,Z2136⟩,⟨Z2869,(R Z6424 u44 44),Z2869,Z2869⟩⟩,⟨⟨Z507,Z4377,(R Z7567 u88 88),Z507⟩,⟨Z1425,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1425,Z1425⟩,⟨(R u45 Z2302 45),(R Z5720 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3310,Z6606,Z3310,Z3310⟩⟩,⟨⟨Z696,(R Z4752 u84 84),(R (R Z7684 u64 64) u88 88),Z696⟩,⟨(R u93 Z1581 93),(R (R (R (R Z5326 u22 22) u63 63) u84 84) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z6076 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3503,(R Z7008 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),Z3760,Z7359,(R (R u68 Z189 68) u100 100)⟩,⟨(R Z1142 u88 88),(R Z4941 u84 84),(R Z7818 u44 44),(R Z1142 u88 88)⟩,⟨Z1986,(R Z5459 u22 22),Z1986,Z1986⟩,⟨(R u113 Z2708 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4132 u22 22),(R (R Z7462 u16 16) u80 80),(R (R Z375 u4 4) u16 16)⟩,⟨Z1348,(R Z5098 u22 22),Z1348,Z1348⟩,⟨Z2176,Z5587,Z2176,Z2176⟩,⟨(R u113 Z2921 113),(R Z6464 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R (R Z4512 u63 63) u127 127),(R Z7598 u44 44),Z541⟩,⟨(R (R Z1463 u84 84) u124 124),Z5230,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R (R Z5762 u100 100) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z6648 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z774 u80 80),Z4779,Z7710,(R Z774 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5348 u84 84),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z6118,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3575,(R (R Z7078 u16 16) u80 80),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7127 u64 64),(R u65 Z27 65)⟩,⟨(R Z933 u84 84),Z4814,(R Z7749 u44 44),(R Z933 u84 84)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z6173 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z276,Z3825,(R (R (R Z7411 u16 16) u80 80) u88 88),Z276⟩,⟨(R Z1196 u88 88),Z4995,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2043,(R (R (R Z5493 u22 22) u63 63) u127 127),Z2043,Z2043⟩,⟨Z2803,(R (R Z6344 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨Z465,(R (R Z4251 u63 63) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),Z465⟩,⟨Z1390,(R (R Z5147 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2220,(R (R Z5642 u63 63) u127 127),Z2220,Z2220⟩,⟨(R u60 Z3002 60),Z6528,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z564,(R Z4603 u102 102),(R Z7640 u88 88),Z564⟩,⟨(R u93 Z1494 93),(R Z5272 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3418,Z6892,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,Z7206,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z986 u84 84),Z4852,(R Z7778 u44 44),(R Z986 u84 84)⟩,⟨Z1819,(R Z5418 u22 22),Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z6232 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z310,Z3874,(R (R (R Z7432 u16 16) u80 80) u88 88),Z310⟩,⟨(R Z1224 u22 22),(R (R Z5046 u63 63) u127 127),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5533 u102 102),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2847,Z6384,Z2847,Z2847⟩⟩,⟨⟨Z492,(R (R Z4330 u22 22) u100 100),(R Z7524 u44 44),Z492⟩,⟨Z1412,Z5178,Z1412,Z1412⟩,⟨Z2275,Z5688,Z2275,Z2275⟩,⟨(R u60 Z3067 60),(R Z6568 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4705 u63 63) u127 127),(R (R Z7667 u44 44) u88 88),(R Z614 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5309 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2467,Z6046,Z2467,Z2467⟩,⟨Z3463,(R Z6947 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1065 u22 22),(R (R Z4900 u63 63) u127 127),(R Z7801 u44 44),(R Z1065 u22 22)⟩,⟨Z1936,(R Z5439 u22 22),Z1936,Z1936⟩,⟨(R u60 Z2646 60),Z6270,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z347,(R Z4020 u103 103),(R (R Z7450 u16 16) u80 80),Z347⟩,⟨Z1323,(R Z5081 u84 84),Z1323,Z1323⟩,⟨(R Z2158 u44 44),(R Z5560 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2877,Z6432,Z2877,Z2877⟩⟩,⟨⟨Z511,(R Z4392 u103 103),(R Z7575 u88 88),Z511⟩,⟨(R u60 Z1429 60),(R (R Z5213 u22 22) u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3314 u126 126) u127 127),Z6616,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z721 u80 80),Z4757,Z7688,(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5331 u84 84) u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),Z6086,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3524,(R (R Z7021 u44 44) u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u84 84) u100 100),Z3764,(R Z7394 u64 64),(R (R (R u68 Z193 68) u84 84) u100 100)⟩,⟨Z1146,(R (R (R Z4951 u63 63) u84 84) u127 127),(R (R Z7822 u44 44) u64 64),Z1146⟩,⟨Z1996,(R (R (R Z5465 u22 22) u100 100) u103 103),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4156 u102 102),(R (R Z7466 u16 16) u80 80),(R u68 Z380 68)⟩,⟨Z1355,Z5104,Z1355,Z1355⟩,⟨Z2183,(R (R Z5597 u63 63) u127 127),Z2183,Z2183⟩,⟨(R u113 Z2939 113),(R Z6474 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,(R (R Z4549 u63 63) u127 127),Z7608,Z545⟩,⟨(R u29 Z1469 29),(R Z5239 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R Z5774 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3337,Z6662,Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4786 u84 84),(R Z7716 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5355 u84 84) u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2522,Z6128,Z2522,Z2522⟩,⟨Z3595,(R Z7083 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3617,Z7092,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4798 u63 63) u84 84) u127 127),(R Z7731 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5364 u84 84) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2527 49),Z6140,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3784,(R (R Z7400 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1154,(R Z4961 u22 22),(R (R Z7832 u44 44) u64 64),Z1154⟩,⟨Z2031,(R (R Z5474 u22 22) u102 102),Z2031,Z2031⟩,⟨(R u62 Z2751 62),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z406,(R (R Z4187 u63 63) u127 127),(R (R (R Z7471 u16 16) u44 44) u80 80),Z406⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨Z2188,(R (R Z5607 u63 63) u127 127),Z2188,Z2188⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z6489 u64 64) u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z551,(R (R Z4558 u100 100) u103 103),(R Z7616 u44 44),Z551⟩,⟨(R (R u29 Z1483 29) u61 61),Z5247,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5790 u102 102) u103 103),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3373,Z6676,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3653,(R Z7152 u44 44),(R u65 Z34 65)⟩,⟨Z953,Z4826,Z7756,Z953⟩,⟨Z1770,(R (R Z5392 u84 84) u103 103),Z1770,Z1770⟩,⟨Z2574,(R Z6188 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z290,Z3832,(R (R Z7419 u16 16) u80 80),Z290⟩,⟨Z1206,(R (R Z5013 u100 100) u103 103),Z1206,Z1206⟩,⟨Z2048,(R (R (R Z5502 u22 22) u63 63) u127 127),Z2048,Z2048⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6354 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z475,(R (R Z4273 u84 84) u100 100),Z7490,Z475⟩,⟨Z1395,(R Z5153 u100 100),Z1395,Z1395⟩,⟨Z2225,(R Z5655 u103 103),Z2225,Z2225⟩,⟨(R Z3025 u63 63),Z6540,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),(R (R (R Z4620 u63 63) u102 102) u127 127),(R Z7649 u88 88),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R u93 Z1499 93),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),(R (R Z5842 u63 63) u127 127),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3434,(R (R Z6932 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R Z7275 u44 44),(R u65 Z70 65)⟩,⟨Z994,(R Z4864 u100 100),Z7784,Z994⟩,⟨(R (R Z1840 u4 4) u44 44),(R Z5425 u22 22),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3879,(R (R (R Z7437 u16 16) u44 44) u80 80),Z320⟩,⟨(R u93 Z1281 93),(R Z5063 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5538,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2859,Z6408,Z2859,Z2859⟩⟩,⟨⟨Z499,(R (R Z4340 u22 22) u103 103),Z7537,Z499⟩,⟨Z1418,(R Z5194 u84 84),Z1418,Z1418⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5704 u63 63) u127 127),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6580,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4733,(R Z7673 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R Z5317 u22 22) u84 84) u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2478,Z6060,Z2478,Z2478⟩,⟨Z3491,Z6966,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3737,(R Z7313 u44 44),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4916,(R Z7807 u64 64),(R u93 Z1083 93)⟩,⟨Z1945,(R Z5448 u22 22),Z1945,Z1945⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z6294 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4036,(R (R Z7455 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1333,(R Z5089 u22 22),Z1333,Z1333⟩,⟨Z2165,Z5568,Z2165,Z2165⟩,⟨(R Z2889 u88 88),(R Z6448 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z524,Z4451,Z7582,Z524⟩,⟨Z1440,(R Z5218 u22 22),Z1440,Z1440⟩,⟨(R u109 Z2318 109),Z5743,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R Z6626 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z747 u16 16),(R Z4768 u84 84),(R Z7696 u64 64),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5339 u63 63) u84 84) u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6098 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3559,(R (R Z7069 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7106 u64 64),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4803 u22 22) u100 100),Z7738,Z907⟩,⟨Z1712,(R Z5369 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2531 49),Z6150,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z251,Z3810,(R (R (R Z7404 u16 16) u44 44) u80 80),Z251⟩,⟨Z1164,(R (R Z4978 u63 63) u127 127),(R Z7839 u64 64),Z1164⟩,⟨Z2035,(R (R (R (R Z5480 u22 22) u63 63) u102 102) u127 127),Z2035,Z2035⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6330 u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4203,(R (R Z7475 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1381,Z5122,Z1381,Z1381⟩,⟨Z2205,(R (R (R Z5616 u63 63) u100 100) u127 127),Z2205,Z2205⟩,⟨Z2982,Z6502,Z2982,Z2982⟩⟩,⟨⟨Z557,(R Z4574 u100 100),(R Z7629 u64 64),Z557⟩,⟨(R u93 Z1487 93),Z5261,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z5796 u102 102),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3385,Z6696,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R (R Z7191 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z962,(R (R Z4837 u63 63) u127 127),(R Z7769 u44 44),Z962⟩,⟨Z1789,(R (R (R Z5402 u63 63) u84 84) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6204,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3860,(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z298 u102 102)⟩,⟨Z1210,(R (R (R Z5028 u63 63) u102 102) u127 127),Z1210,Z1210⟩,⟨Z2053,(R (R Z5520 u63 63) u127 127),Z2053,Z2053⟩,⟨(R (R Z2838 u103 103) u127 127),Z6364,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z480,(R (R (R Z4310 u63 63) u84 84) u127 127),Z7498,Z480⟩,⟨Z1405,(R Z5161 u102 102),Z1405,Z1405⟩,⟨Z2237,(R (R Z5663 u100 100) u102 102),Z2237,Z2237⟩,⟨(R (R Z3047 u124 124) u127 127),Z6550,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z599 68),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7654 u88 88),(R u68 Z599 68)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5291 u63 63) u103 103) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5856 u63 63) u127 127),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3452,(R (R Z6938 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3707,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z1002,(R (R (R Z4875 u63 63) u102 102) u127 127),Z7794,Z1002⟩,⟨Z1894,(R Z5431 u22 22),Z1894,Z1894⟩,⟨(R u113 Z2615 113),Z6254,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,(R Z3991 u22 22),(R (R (R Z7443 u16 16) u64 64) u80 80),Z328⟩,⟨(R u93 Z1293 93),(R (R Z5072 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5547 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2866 u64 64),Z6416,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z503,(R Z4356 u22 22),(R (R Z7551 u44 44) u64 64),Z503⟩,⟨(R u60 Z1422 60),(R (R Z5200 u84 84) u103 103),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2298 45),(R (R Z5717 u102 102) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6596,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z689,(R Z4743 u103 103),(R Z7678 u88 88),Z689⟩,⟨(R u29 Z1565 29),(R (R Z5321 u22 22) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2485 u80 80),Z6070,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3498,(R Z6994 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3756,(R (R Z7336 u44 44) u88 88),(R u68 Z172 68)⟩,⟨Z1131,(R (R Z4936 u63 63) u127 127),Z7815,Z1131⟩,⟨Z1981,(R (R Z5455 u22 22) u102 102),Z1981,Z1981⟩,⟨(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z6301 u16 16) u80 80) u88 88),(R (R (R Z2680 u84 84) u100 100) u124 124),(R (R (R Z2680 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z363,(R Z4083 u100 100),(R (R Z7459 u16 16) u80 80),Z363⟩,⟨Z1344,(R (R Z5094 u22 22) u103 103),Z1344,Z1344⟩,⟨Z2173,Z5577,Z2173,Z2173⟩,⟨(R u49 Z2895 49),(R Z6458 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,Z4487,(R Z7590 u44 44),Z531⟩,⟨(R Z1460 u84 84),Z5224,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2322 109),(R (R Z5754 u100 100) u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R Z6636 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z771 u80 80),Z4773,(R Z7704 u64 64),(R Z771 u80 80)⟩,⟨Z1639,(R (R Z5343 u84 84) u102 102),Z1639,Z1639⟩,⟨(R u113 Z2513 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3566,(R (R Z7074 u16 16) u80 80),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7114 u88 88),(R u65 Z24 65)⟩,⟨(R Z930 u84 84),(R Z4808 u22 22),Z7745,(R Z930 u84 84)⟩,⟨Z1736,(R (R Z5376 u84 84) u100 100),Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6164,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z269,Z3821,(R (R Z7408 u16 16) u80 80),Z269⟩,⟨Z1186,Z4986,(R Z7847 u64 64),Z1186⟩,⟨Z2039,(R (R (R (R Z5487 u22 22) u63 63) u103 103) u127 127),Z2039,Z2039⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z6340 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z455,(R Z4224 u103 103),(R (R Z7481 u16 16) u80 80),Z455⟩,⟨Z1385,(R Z5140 u103 103),Z1385,Z1385⟩,⟨(R Z2212 u44 44),Z5633,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z2995 u124 124) u126 126),Z6516,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z561,(R (R Z4592 u102 102) u103 103),(R Z7635 u88 88),Z561⟩,⟨(R u93 Z1491 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R (R Z5806 u63 63) u102 102) u127 127),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3395,(R Z6712 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3675,(R (R Z7199 u16 16) u80 80),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z983 u84 84),(R (R Z4848 u63 63) u127 127),Z7774,(R Z983 u84 84)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5408 u84 84),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2588 49),Z6220,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z306,Z3866,(R (R (R Z7428 u16 16) u80 80) u88 88),Z306⟩,⟨Z1220,Z5038,Z1220,Z1220⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z5526,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2843,(R Z6376 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z488,(R Z4318 u22 22),Z7513,Z488⟩,⟨Z1409,(R Z5167 u103 103),Z1409,Z1409⟩,⟨Z2241,(R Z5681 u103 103),Z2241,Z2241⟩,⟨(R u60 Z3054 60),Z6560,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u68 Z606 68),(R (R Z4689 u63 63) u127 127),(R Z7662 u88 88),(R u68 Z606 68)⟩,⟨(R u93 Z1527 93),Z5298,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6034,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3458,(R (R Z6943 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3715,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u1 Z104 1)⟩,⟨(R Z1014 u4 4),(R (R Z4893 u63 63) u127 127),(R Z7798 u44 44),(R Z1014 u4 4)⟩,⟨Z1930,(R Z5436 u22 22),Z1930,Z1930⟩,⟨Z2628,Z6262,Z2628,Z2628⟩⟩,⟨⟨Z334,(R Z4015 u102 102),(R (R Z7447 u16 16) u80 80),Z334⟩,⟨Z1317,(R Z5076 u84 84),Z1317,Z1317⟩,⟨Z2146,(R Z5554 u102 102),Z2146,Z2146⟩,⟨Z2871,Z6426,Z2871,Z2871⟩⟩,⟨⟨Z508,(R Z4382 u100 100),(R Z7570 u88 88),Z508⟩,⟨(R u60 Z1426 60),(R Z5208 u22 22),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2303 45),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z6608,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z718 u80 80),Z4754,(R Z7685 u88 88),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5328 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2493 49),Z6078,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3505,(R Z7009 u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),Z3761,Z7375,(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨(R Z1143 u88 88),(R (R Z4942 u84 84) u100 100),(R Z7819 u44 44),(R Z1143 u88 88)⟩,⟨Z1987,(R Z5460 u22 22),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4136,(R (R Z7463 u16 16) u80 80),(R Z377 u16 16)⟩,⟨Z1352,(R (R (R Z5101 u22 22) u63 63) u127 127),Z1352,Z1352⟩,⟨Z2177,(R Z5590 u103 103),Z2177,Z2177⟩,⟨(R u113 Z2927 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,(R Z4519 u102 102),Z7603,Z542⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5234 u63 63) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z5764 u100 100) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3331,Z6654,Z3331,Z3331⟩⟩,⟨⟨Z776,(R (R Z4783 u63 63) u127 127),(R Z7711 u64 64),Z776⟩,⟨(R Z1655 u80 80),(R (R (R Z5351 u63 63) u84 84) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z6120,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3579,(R (R Z7079 u16 16) u80 80),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7130 u44 44),(R u65 Z28 65)⟩,⟨Z936,Z4815,(R Z7751 u44 44),Z936⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R (R Z5382 u84 84) u102 102) u103 103),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2555 113),Z6178,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z3826,(R (R Z7413 u16 16) u80 80),Z281⟩,⟨(R Z1197 u88 88),Z4997,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2044,(R Z5494 u22 22),Z2044,Z2044⟩,⟨Z2806,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2806,Z2806⟩⟩,⟨⟨Z466,(R (R Z4252 u63 63) u127 127),(R (R Z7486 u16 16) u80 80),Z466⟩,⟨Z1391,(R (R Z5148 u100 100) u102 102),Z1391,Z1391⟩,⟨Z2221,(R (R Z5646 u63 63) u127 127),Z2221,Z2221⟩,⟨(R u60 Z3003 60),(R Z6532 u64 64),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z565,(R Z4604 u102 102),(R (R Z7642 u64 64) u88 88),Z565⟩,⟨(R u93 Z1495 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z5823 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,(R Z6894 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R Z7232 u88 88),(R u65 Z66 65)⟩,⟨Z988,Z4854,(R Z7779 u44 44),Z988⟩,⟨Z1821,(R Z5420 u22 22),Z1821,Z1821⟩,⟨Z2600,(R (R Z6234 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨Z314,Z3875,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z314⟩,⟨(R Z1225 u22 22),(R (R Z5050 u63 63) u127 127),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5534 u103 103),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2850,Z6388,Z2850,Z2850⟩⟩,⟨⟨Z495,(R (R Z4332 u22 22) u100 100),Z7525,Z495⟩,⟨Z1413,(R (R Z5182 u63 63) u127 127),Z1413,Z1413⟩,⟨Z2281,(R (R Z5692 u63 63) u127 127),Z2281,Z2281⟩,⟨(R (R u60 Z3074 60) u64 64),Z6570,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4707 u63 63) u127 127),(R (R Z7669 u44 44) u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z5313 u22 22) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2469,Z6050,Z2469,Z2469⟩,⟨Z3464,Z6950,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,Z7307,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1070 93),Z4904,Z7803,(R u93 Z1070 93)⟩,⟨Z1937,(R (R (R Z5442 u22 22) u63 63) u127 127),Z1937,Z1937⟩,⟨Z2647,Z6272,Z2647,Z2647⟩⟩,⟨⟨(R Z348 u103 103),Z4023,(R (R Z7451 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1327,(R Z5083 u84 84),Z1327,Z1327⟩,⟨(R Z2159 u44 44),(R Z5561 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,Z6434,Z2878,Z2878⟩⟩,⟨⟨Z512,(R (R Z4417 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z512⟩,⟨Z1430,(R (R Z5214 u22 22) u103 103),Z1430,Z1430⟩,⟨(R u109 Z2314 109),Z5733,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6618,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R Z4758 u100 100),Z7689,Z722⟩,⟨(R Z1604 u127 127),(R (R Z5332 u84 84) u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2505 49),Z6088,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3536,(R Z7026 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3765,Z7395,(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R Z4952 u22 22),(R (R Z7826 u44 44) u64 64),(R Z1147 u88 88)⟩,⟨Z1998,(R (R Z5468 u22 22) u100 100),Z1998,Z1998⟩,⟨Z2734,(R (R Z6316 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z383,(R Z4159 u103 103),(R (R (R Z7467 u16 16) u64 64) u80 80),Z383⟩,⟨Z1356,(R Z5105 u100 100),Z1356,Z1356⟩,⟨Z2184,(R Z5599 u102 102),Z2184,Z2184⟩,⟨Z2942,(R Z6476 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z546,(R (R Z4551 u63 63) u127 127),Z7610,Z546⟩,⟨(R u29 Z1470 29),Z5240,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z6664,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4787 u84 84),(R (R Z7717 u44 44) u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5357 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6130,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z7084,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,Z7093,(R u1 Z8 1)⟩,⟨Z883,(R Z4799 u22 22),(R Z7732 u64 64),Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5365 u84 84) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6144 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R (R Z7401 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1155,(R (R (R Z4965 u22 22) u63 63) u127 127),Z7833,Z1155⟩,⟨Z2032,(R (R Z5475 u22 22) u102 102),Z2032,Z2032⟩,⟨(R Z2757 u22 22),(R (R (R Z6324 u16 16) u44 44) u80 80),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4188 u63 63) u127 127),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u1 Z408 1)⟩,⟨Z1368,(R Z5117 u100 100),Z1368,Z1368⟩,⟨Z2189,(R (R Z5609 u100 100) u103 103),Z2189,Z2189⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z6492 u64 64) u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z554,(R (R Z4559 u100 100) u103 103),(R (R Z7617 u44 44) u64 64),Z554⟩,⟨(R u93 Z1484 93),Z5253,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2336 45),(R (R Z5791 u102 102) u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,Z6680,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3654,(R Z7154 u44 44),Z35⟩,⟨Z954,Z4827,(R Z7765 u64 64),Z954⟩,⟨Z1782,(R (R Z5393 u84 84) u103 103),Z1782,Z1782⟩,⟨Z2575,Z6192,Z2575,Z2575⟩⟩,⟨⟨(R Z295 u102 102),Z3854,(R (R Z7421 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1207,(R Z5014 u100 100),Z1207,Z1207⟩,⟨Z2049,(R (R (R Z5505 u22 22) u63 63) u127 127),Z2049,Z2049⟩,⟨(R Z2835 u127 127),(R Z6356 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z476,(R (R Z4276 u84 84) u100 100),Z7492,Z476⟩,⟨Z1396,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1396,Z1396⟩,⟨Z2231,Z5656,Z2231,Z2231⟩,⟨Z3041,(R Z6544 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),(R Z4631 u103 103),(R (R Z7651 u64 64) u88 88),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1500,(R Z5285 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R (R Z5846 u63 63) u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3437,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3699,(R Z7291 u64 64),(R u65 Z71 65)⟩,⟨Z996,(R (R (R Z4867 u63 63) u100 100) u127 127),Z7785,Z996⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5426 u22 22),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u113 Z2612 113),(R Z6246 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z3881,(R (R Z7438 u16 16) u80 80),Z321⟩,⟨(R u93 Z1286 93),(R Z5065 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z5541 u63 63) u127 127),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2861 u64 64),Z6410,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z500,(R Z4343 u22 22),(R Z7546 u44 44),Z500⟩,⟨Z1419,(R Z5196 u84 84),Z1419,Z1419⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5708 u100 100) u102 102),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6582,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4735 u84 84),(R Z7674 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R (R Z5318 u22 22) u84 84) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2482,Z6062,Z2482,Z2482⟩,⟨Z3493,(R Z6970 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3738,Z7314,(R u65 Z128 65)⟩,⟨Z1091,(R (R Z4920 u63 63) u127 127),Z7808,Z1091⟩,⟨Z1946,(R Z5449 u22 22),Z1946,Z1946⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6296 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z353,(R (R Z4047 u63 63) u127 127),(R (R Z7456 u16 16) u80 80),Z353⟩,⟨Z1335,(R Z5091 u22 22),Z1335,Z1335⟩,⟨Z2166,(R (R Z5571 u63 63) u127 127),Z2166,Z2166⟩,⟨(R Z2890 u88 88),(R Z6452 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z525,Z4452,Z7585,Z525⟩,⟨Z1442,(R (R (R Z5221 u22 22) u63 63) u127 127),Z1442,Z1442⟩,⟨(R u109 Z2319 109),(R (R Z5746 u63 63) u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z6628 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R Z748 u16 16),(R Z4769 u22 22),Z7697,(R Z748 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5340 u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6100 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3560,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R Z7107 u88 88),(R u65 Z20 65)⟩,⟨(R Z908 u22 22),(R (R Z4804 u22 22) u102 102),Z7739,(R Z908 u22 22)⟩,⟨Z1723,(R (R (R Z5372 u63 63) u84 84) u127 127),Z1723,Z1723⟩,⟨(R u49 Z2532 49),Z6154,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,Z3811,(R (R Z7405 u16 16) u80 80),Z256⟩,⟨Z1165,Z4979,(R Z7841 u64 64),Z1165⟩,⟨Z2036,(R (R Z5482 u22 22) u103 103),Z2036,Z2036⟩,⟨(R Z2783 u102 102),(R (R Z6332 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4215 u100 100),(R (R Z7476 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1382,(R (R Z5126 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2209,(R Z5619 u102 102),Z2209,Z2209⟩,⟨Z2992,Z6504,Z2992,Z2992⟩⟩,⟨⟨Z558,(R (R (R Z4587 u63 63) u100 100) u127 127),Z7630,Z558⟩,⟨(R u93 Z1488 93),Z5262,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3390,(R Z6700 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R (R Z7193 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z979,(R Z4839 u100 100),Z7771,Z979⟩,⟨Z1791,(R Z5403 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2579 49),(R Z6208 u44 44),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3861,(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z299 u102 102)⟩,⟨Z1211,(R Z5030 u103 103),Z1211,Z1211⟩,⟨Z2055,Z5521,Z2055,Z2055⟩,⟨(R (R Z2839 u103 103) u127 127),Z6365,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z483,(R (R (R Z4312 u63 63) u84 84) u127 127),(R Z7501 u88 88),Z483⟩,⟨Z1406,(R (R (R Z5164 u63 63) u102 102) u127 127),Z1406,Z1406⟩,⟨Z2238,(R (R Z5664 u100 100) u103 103),Z2238,Z2238⟩,⟨(R (R Z3048 u124 124) u127 127),Z6552,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z600 68),Z4655,(R (R Z7659 u64 64) u88 88),(R u68 Z600 68)⟩,⟨(R u29 Z1506 29),Z5292,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5859 u63 63) u127 127),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3454,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3708,(R (R Z7297 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1004,(R (R (R Z4882 u63 63) u103 103) u127 127),(R Z7795 u64 64),Z1004⟩,⟨(R u109 Z1917 109),(R Z5432 u22 22),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2616 113),Z6256,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,(R Z3992 u22 22),(R (R Z7444 u16 16) u80 80),Z329⟩,⟨(R u93 Z1299 93),(R (R Z5073 u22 22) u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,Z6418,Z2867,Z2867⟩⟩,⟨⟨Z504,(R (R (R Z4367 u22 22) u63 63) u127 127),Z7554,Z504⟩,⟨(R u60 Z1423 60),(R Z5203 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2299 45),(R Z5718 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6600 u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4750 u63 63) u127 127),(R (R Z7681 u64 64) u88 88),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R (R Z5322 u22 22) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2486 u80 80),Z6072,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3500,Z6996,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3758,Z7343,(R u68 Z178 68)⟩,⟨Z1139,(R (R Z4937 u22 22) u84 84),(R Z7816 u64 64),Z1139⟩,⟨Z1983,(R (R Z5456 u22 22) u103 103),Z1983,Z1983⟩,⟨(R u49 Z2682 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R (R Z4119 u63 63) u127 127),(R (R (R Z7460 u16 16) u64 64) u80 80),Z369⟩,⟨Z1345,(R Z5095 u22 22),Z1345,Z1345⟩,⟨Z2174,(R (R Z5580 u63 63) u127 127),Z2174,Z2174⟩,⟨(R u49 Z2901 49),(R Z6460 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z536,(R (R Z4509 u63 63) u127 127),Z7594,Z536⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5227 u103 103),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2323 109),(R (R Z5757 u100 100) u102 102),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R Z6640 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R Z772 u80 80),(R Z4774 u100 100),Z7706,(R Z772 u80 80)⟩,⟨Z1645,(R Z5345 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3569,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z7117 u64 64) u88 88),(R u65 Z25 65)⟩,⟨(R Z931 u84 84),(R Z4809 u22 22),Z7746,(R Z931 u84 84)⟩,⟨Z1737,(R (R Z5377 u84 84) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2552 113),(R Z6168 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3823,(R (R Z7409 u16 16) u80 80),(R Z270 u22 22)⟩,⟨Z1193,(R (R Z4990 u63 63) u127 127),Z7849,Z1193⟩,⟨Z2041,(R Z5488 u22 22),Z2041,Z2041⟩,⟨Z2787,(R (R Z6341 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z459,Z4227,(R (R (R Z7482 u16 16) u64 64) u80 80),Z459⟩,⟨Z1388,Z5142,Z1388,Z1388⟩,⟨Z2217,(R (R Z5637 u63 63) u127 127),Z2217,Z2217⟩,⟨(R (R Z2998 u124 124) u126 126),Z6520,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z562,(R Z4595 u102 102),(R (R Z7636 u44 44) u88 88),Z562⟩,⟨(R u93 Z1492 93),(R (R Z5268 u100 100) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R (R Z5810 u63 63) u102 102) u127 127),Z2382,Z2382⟩,⟨Z3412,(R (R Z6886 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3677,(R (R Z7200 u16 16) u80 80),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z984 u84 84),(R Z4849 u100 100),(R Z7776 u44 44),(R Z984 u84 84)⟩,⟨(R Z1815 u100 100),(R (R (R Z5411 u63 63) u84 84) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2589 49),Z6222,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3868,(R (R (R Z7430 u16 16) u80 80) u88 88),Z308⟩,⟨Z1221,(R (R Z5041 u63 63) u127 127),Z1221,Z1221⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z5527,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2844,Z6378,Z2844,Z2844⟩⟩,⟨⟨Z489,(R Z4319 u22 22),Z7516,Z489⟩,⟨Z1410,(R (R (R Z5171 u63 63) u103 103) u127 127),Z1410,Z1410⟩,⟨Z2269,(R (R (R Z5686 u63 63) u103 103) u127 127),Z2269,Z2269⟩,⟨(R u60 Z3056 60),Z6564,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z607,(R (R Z4691 u63 63) u127 127),(R Z7663 u88 88),Z607⟩,⟨(R u93 Z1528 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6042 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3460,(R (R Z6944 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3716,(R (R Z7301 u16 16) u80 80),(R Z113 u4 4)⟩,⟨(R Z1015 u4 4),Z4894,(R Z7799 u44 44),(R Z1015 u4 4)⟩,⟨Z1931,(R Z5437 u22 22),Z1931,Z1931⟩,⟨(R u60 Z2637 60),Z6264,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z340,(R Z4016 u102 102),(R (R Z7448 u16 16) u80 80),Z340⟩,⟨Z1321,(R Z5077 u84 84),Z1321,Z1321⟩,⟨Z2156,(R (R (R Z5558 u63 63) u102 102) u127 127),Z2156,Z2156⟩,⟨Z2872,Z6428,Z2872,Z2872⟩⟩,⟨⟨Z509,(R Z4383 u100 100),(R (R Z7571 u44 44) u88 88),Z509⟩,⟨Z1427,(R Z5209 u22 22),Z1427,Z1427⟩,⟨(R u45 Z2306 45),(R Z5726 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),Z6610,(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z719 u80 80),Z4755,(R (R Z7686 u64 64) u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R Z5329 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),Z6080,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R Z7017 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),Z3762,(R Z7377 u44 44),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨(R Z1144 u88 88),(R Z4947 u84 84),(R Z7820 u44 44),(R Z1144 u88 88)⟩,⟨Z1990,(R (R (R Z5463 u22 22) u63 63) u127 127),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4151 u100 100),(R (R Z7464 u16 16) u80 80),(R (R Z378 u4 4) u16 16)⟩,⟨Z1353,Z5102,Z1353,Z1353⟩,⟨Z2178,Z5592,Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R Z6470 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R Z4520 u102 102),(R Z7605 u44 44),Z543⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5237 u100 100),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3333,Z6656,Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4784 u22 22) u84 84),(R Z7712 u44 44),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5352 u84 84),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6122 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3589,(R (R Z7080 u16 16) u80 80),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,(R Z7138 u44 44),(R u65 Z29 65)⟩,⟨Z941,(R Z4816 u100 100),(R Z7752 u44 44),Z941⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5385 u84 84) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2556 113),Z6180,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z284,Z3827,(R (R Z7415 u16 16) u80 80),Z284⟩,⟨(R Z1198 u88 88),(R (R Z5001 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2045,(R Z5495 u22 22),Z2045,Z2045⟩,⟨Z2810,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z470,(R (R Z4254 u22 22) u84 84),(R (R (R Z7487 u16 16) u64 64) u80 80),Z470⟩,⟨Z1392,(R (R Z5149 u100 100) u103 103),Z1392,Z1392⟩,⟨Z2222,(R (R Z5649 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u60 Z3007 60),Z6534,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z568,(R Z4607 u102 102),(R Z7644 u88 88),Z568⟩,⟨(R u93 Z1496 93),(R (R Z5277 u102 102) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,Z6896,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R Z7235 u88 88),(R u65 Z67 65)⟩,⟨Z990,Z4855,(R Z7780 u44 44),Z990⟩,⟨Z1824,(R (R Z5422 u22 22) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2602 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z315,Z3876,(R (R Z7434 u16 16) u80 80),Z315⟩,⟨Z1254,(R (R Z5053 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2083,Z5535,Z2083,Z2083⟩,⟨Z2852,Z6392,Z2852,Z2852⟩⟩,⟨⟨Z496,(R (R Z4334 u22 22) u102 102),Z7528,Z496⟩,⟨Z1414,(R (R Z5186 u63 63) u127 127),Z1414,Z1414⟩,⟨(R (R Z2289 u100 100) u124 124),Z5693,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6572,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4708 u63 63) u127 127),(R (R Z7670 u44 44) u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z5314 u22 22) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2472,Z6052,Z2472,Z2472⟩,⟨Z3467,Z6954,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,(R Z7308 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u93 Z1076 93),(R Z4905 u84 84),Z7804,(R u93 Z1076 93)⟩,⟨Z1940,(R Z5443 u22 22),Z1940,Z1940⟩,⟨(R u60 Z2648 60),Z6278,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z349 u103 103),Z4031,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z349 u103 103)⟩,⟨Z1328,(R Z5084 u84 84),Z1328,Z1328⟩,⟨Z2161,(R Z5562 u103 103),Z2161,Z2161⟩,⟨Z2880,Z6436,Z2880,Z2880⟩⟩,⟨⟨Z518,(R (R Z4419 u63 63) u127 127),Z7578,Z518⟩,⟨(R u60 Z1431 60),(R Z5215 u22 22),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),(R (R Z5737 u63 63) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z6620,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z724,(R Z4760 u103 103),Z7691,Z724⟩,⟨Z1606,(R Z5334 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6090,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3545,(R Z7030 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3771,(R Z7397 u64 64),(R u65 Z221 65)⟩,⟨Z1148,(R Z4953 u22 22),(R Z7828 u44 44),Z1148⟩,⟨Z1999,(R (R Z5469 u22 22) u100 100),Z1999,Z1999⟩,⟨(R u62 Z2736 62),(R (R Z6318 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u68 Z386 68),Z4163,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u68 Z386 68)⟩,⟨Z1357,Z5109,Z1357,Z1357⟩,⟨Z2185,Z5601,Z2185,Z2185⟩,⟨Z2946,(R Z6480 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z547,(R (R Z4552 u63 63) u127 127),(R Z7612 u44 44),Z547⟩,⟨(R u29 Z1471 29),Z5241,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z5779 u100 100),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3341,Z6668,Z3341,Z3341⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4788 u84 84),(R Z7722 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5358 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6132,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z7085,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36266 ok36266)
