import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s31843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 99517413531813) (lf 9297933715856727310360) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 9298023804341949300790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68726792233005) (lf 1062950674377408544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11342651529) (lf 963859941058854942) (lf 11342651529) (lf 11342651529)) (node (lf 1062952877763674276) (lf 8264916051025648255006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12396644407632502292552) (lf 1130537656284774412) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 135805189939383) (lf 107764488110136) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1220629) (lf 963865988708352046) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 100066833055798) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509769) (lf 16846274670) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195157) (lf 1153056760912593012) (lf 3195157) (lf 3195157))) (node (node (lf 48929945329673) (lf 963880284506996808) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 7527082325669036064814) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 6789140487533087719438) (lf 1925349) (lf 1925349)) (lf 3457353))) (node (node (node (lf 1597587) (lf 783709902542848024) (lf 1597587) (lf 1597587)) (node (lf 100616656707719) (lf 8264952076524132401176) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101460473106039078920) (lf 900825483825446976) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449960527) (lf 16509747232) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887797121270128132100) (lf 105564391891008) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 7896017198347805163550) (lf 131404458746023) (lf 131404458746023)) (node (lf 12470512451469747699730) (lf 137999849668640) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1693418338862825528) (lf 9003074058645175894072) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12147925125) (lf 918833285130903604) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 1135030262674980960) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765570287955020955674) (lf 1130538762775740532) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3277089)) (node (node (lf 119309428007061) (lf 1135019269370642508) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123837) (lf 8265006131814288850990) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 9076870019049658892302) (lf 7852597349) (lf 7852597349)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 107212584894488) (lf 10000375941) (lf 10000375941)) (node (lf 101716168319113) (lf 900803493592891416) (lf 101716168319113) (lf 101716168319113)) (node (lf 1053954476615417994) (lf 8265060189303468556360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906709713) (lf 7969741127546529169444) (lf 15906709713) (lf 15906709713))) (node (node (lf 43432789794827) (lf 783720897659125804) (lf 43432789794827) (lf 43432789794827)) (node (lf 3557187603) (lf 7527172388865490616350) (lf 3557187603) (lf 3557187603)) (node (lf 134154513055892) (lf 1130533259848810532) (lf 134154513055892) (lf 134154513055892)) (node (lf 210014640652382) (lf 129756331606096) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 100615985504407) (lf 963870386754863158) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 8264952087519248678956) (lf 4362543159) (lf 4362543159)) (node (lf 6376054863) (lf 114358336749576) (lf 6376054863) (lf 6376054863)) (lf 3244337)) (node (node (lf 18144022421519) (lf 756691609017630744) (lf 18144022421519) (lf 18144022421519)) (node (lf 516143) (lf 9298167915131978907694) (lf 516143) (lf 516143)) (node (lf 16443547813) (lf 828744798566613014) (lf 16443547813) (lf 16443547813)) (lf 3162467))) (node (node (node (lf 747680011046158471) (lf 783715955963707422) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 15772016811) (lf 810740302507048990) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 9298167937122211463254) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 9076897052742051069988) (lf 8389566517) (lf 8389566517))) (node (node (lf 14026907785) (lf 107213927071788) (lf 14026907785) (lf 14026907785)) (node (lf 93091568025198314593337380) (lf 810742502201393196) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568621101206) (lf 1130534360702631992) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326211) (lf 135255768875116) (lf 3326211) (lf 3326211))) (node (node (lf 7896026205551489900678) (lf 105564055650368) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 900814488709169196) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12986944728738600517664) (lf 7969732107153134878732) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506491)) (node (node (lf 1297089473536073752) (lf 864783497632940056) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 106115624304824) (lf 9298059832039456702516) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258185) (lf 1153056754604359702) (lf 7047258185) (lf 7047258185)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 7379481339386699038744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 9298059833138968330294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484331) (lf 13153894432) (lf 16980484331) (lf 16980484331))) (node (node (lf 7379454317793297612932) (lf 1008893184392585246) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 1513262256791060552) (lf 137998641659924) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 135805122822326) (lf 129754720993336) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10268876947) (lf 1008901980485607470) (lf 10268876947) (lf 10268876947)) (node (lf 65424633258007) (lf 918839888374759488) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101272217) (lf 1130533262801600592) (lf 15101272217) (lf 15101272217)) (lf 3277079)) (node (node (lf 48932092911641) (lf 1135017065582231619) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056363) (lf 9297969756748374245422) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 9002749776382260445198) (lf 1925351) (lf 1925351)) (lf 3490125))) (node (node (node (lf 2483101701) (lf 878300893584719896) (lf 2483101701) (lf 2483101701)) (node (lf 127005338427527) (lf 7527091320773662916632) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 918839882334961728) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 1071971067906097184) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758472331) (lf 112163273637964) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664260774) (lf 7379517371482252951582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 138002668584992) (lf 16309215443) (lf 16309215443)) (node (lf 2072827) (lf 114362363281476) (lf 2072827) (lf 2072827))) (node (node (lf 17044108140563) (lf 963869282075697204) (lf 17044108140563) (lf 17044108140563)) (node (lf 135801968320663) (lf 7379481350381815316524) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 81372987424776) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 972878684850667668) (lf 123158389325902) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 7896107279136445759534) (lf 1548461) (lf 1548461)) (node (lf 7315693637) (lf 828743699054985236) (lf 7315693637) (lf 7315693637)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 1008895936929988632) (lf 13221666949) (lf 13221666949)) (node (lf 828755251310133384) (lf 918817892102406168) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 1135017065582280776) (lf 59928820162573) (lf 59928820162573)) (node (lf 130857723298000) (lf 1153022670682914852) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 9961593105864873598982) (lf 819749701120606252) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 16308936883) (lf 9298059819944828796958) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856315822162) (lf 1130504672680280102) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1720439936224313406) (lf 17181573200) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118209782161559) (lf 1008906383028650038) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 7527091331768779194412) (lf 3825639449) (lf 3825639449)) (node (lf 6375989279) (lf 17180983304) (lf 6375989279) (lf 6375989279)) (lf 3375413)) (node (node (lf 104464276177038) (lf 6715326495137909162008) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575583) (lf 819754093462863924) (lf 12953575583) (lf 12953575583)) (node (lf 7986815079) (lf 90170020102166) (lf 7986815079) (lf 7986815079)) (lf 3309923))) (node (node (node (lf 1188989884648439812) (lf 864780749256523806) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3020251173) (lf 92369580572702) (lf 3020251173) (lf 3020251173)) (node (lf 1062963875027697804) (lf 1130511267736879112) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980549861) (lf 107763280150566) (lf 16980549861) (lf 16980549861))) (node (node (lf 13959807116) (lf 1008900880973979692) (lf 13959807116) (lf 13959807116)) (node (lf 101716973625493) (lf 963864889532268588) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 16845930564) (lf 6510288983) (lf 6510288983)) (node (lf 3482023) (lf 17181884534) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301653) (lf 963875879145463872) (lf 31337759301653) (lf 31337759301653)) (node (lf 864792845361676440) (lf 918828887218683948) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123710025179345) (lf 114358605185036) (lf 123710025179345) (lf 123710025179345)) (lf 3408193)) (node (node (lf 1351843) (lf 963862689435271192) (lf 1351843) (lf 1351843)) (node (lf 140750441922744) (lf 9298077846437966217268) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108608430249) (lf 1062939679260966944) (lf 128108608430249) (lf 128108608430249)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 711652308504789016) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 8264925054926368129048) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 9298077847537477845046) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 1071964470836232224) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 1135014319085289502) (lf 11476770955) (lf 11476770955)) (node (lf 7449468967) (lf 7895990176750040891422) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 1130537656821645332) (lf 15101206733) (lf 15101206733)) (node (lf 7986913337) (lf 17181376568) (lf 7986913337) (lf 7986913337))) (node (node (lf 1220755) (lf 819754099167117364) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407855638) (lf 109962437705800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1130533263338471512) (lf 778333) (lf 778333)) (lf 3359007)) (node (node (lf 84628054252196339615170568) (lf 112163272900684) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362575917) (lf 819750794927980590) (lf 4362575917) (lf 4362575917)) (node (lf 1990891) (lf 101164599672846) (lf 1990891) (lf 1990891)) (lf 3211601))) (node (node (node (lf 4630618117) (lf 878307490654584856) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 9297978751853001097240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249731208) (lf 963875879145553984) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 1071975465952673824) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1417357) (lf 117660831776854) (lf 1417357) (lf 1417357)) (node (lf 4362461229) (lf 8264961087021922041886) (lf 4362461229) (lf 4362461229)) (node (lf 14161584277) (lf 138004682096672) (lf 14161584277) (lf 14161584277)) (node (lf 1711436585663037532) (lf 130855037943876) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47832447000599) (lf 1135006073083625524) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8264925065921484406828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 828737101985218568) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 221203) (lf 1008923975214694486) (lf 221203) (lf 221203)) (node (lf 4362592311) (lf 7896125293534955274286) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 90169885884436) (lf 15906709733) (lf 15906709733)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 1134990677303123992) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 963853888912998424) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827885064449117683724) (lf 963882476215320652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986913395) (lf 127554355527716) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 878307491996762156) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 9298077834343338311710) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856315822102) (lf 1130522264866586662) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17248821441) (lf 134154915053656) (lf 17248821441) (lf 17248821441))) (node (node (lf 100615985488007) (lf 1135007169977540662) (lf 100615985488007) (lf 100615985488007)) (node (lf 101717107974297) (lf 9297978762848117375020) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 738667307118886924) (lf 14967038111) (lf 14967038111)) (lf 3522869)) (node (node (lf 999903581552427150) (lf 711652309242986520) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 864796144030826654) (lf 7527136372163099492404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798631) (lf 107762206408726) (lf 7986798631) (lf 7986798631)) (lf 3309929))) (node (node (node (lf 11342520455) (lf 900806791725080606) (lf 11342520455) (lf 11342520455)) (node (lf 7315234853) (lf 6420241643651337650206) (lf 7315234853) (lf 7315234853)) (node (lf 12322848423588720623630) (lf 1130534357481406472) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 2023543) (lf 129753513033766) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 810743601377476654) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 900815594260594734) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401625) (lf 1130533261996294212) (lf 5973401625) (lf 5973401625)) (node (lf 3293449) (lf 9076843033735778336848) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 1008913531800387648) (lf 48930482233367) (lf 48930482233367)) (node (lf 417835) (lf 963864884029276204) (lf 417835) (lf 417835)) (node (lf 123709958062288) (lf 7969930265536739541004) (lf 123709958062288) (lf 123709958062288)) (lf 3522881)) (node (node (lf 1351717) (lf 6641602569237720039448) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 936839987327189024) (lf 7449976939) (lf 7449976939)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 774708756306296856) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 7379508360984463310872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333810761) (lf 8265105215404137693238) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906480301) (lf 15570108448) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 107214062026798) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 7084360459103108497438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206729) (lf 1130517865746268182) (lf 15101206729) (lf 15101206729)) (node (lf 7852597337) (lf 1153035866164822072) (lf 7852597337) (lf 7852597337))) (node (node (lf 1253525) (lf 900818892459933748) (lf 1253525) (lf 1253525)) (node (lf 135802102669491) (lf 1008918477992099916) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 1130537662458789992) (lf 778315) (lf 778315)) (lf 3490079)) (node (node (lf 101715094462601) (lf 1008918473160097859) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 7379562416274619760686) (lf 8389107757) (lf 8389107757)) (node (lf 1990819) (lf 127552879132686) (lf 1990819) (lf 1990819)) (lf 3293523))) (node (node (node (lf 9463472261) (lf 918817891968114712) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402149) (lf 7896071238244798824472) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302231115) (lf 9298122889031309770816) (lf 5302231115) (lf 5302231115)) (node (lf 17248936169) (lf 1108016358136594464) (lf 17248936169) (lf 17248936169))) (node (node (lf 13758472325) (lf 138549740724348) (lf 13758472325) (lf 13758472325)) (node (lf 20401618990) (lf 864777995108745246) (lf 20401618990) (lf 20401618990)) (node (lf 16443285653) (lf 1130504672546062372) (lf 16443285653) (lf 16443285653)) (node (lf 14020088509751603462204) (lf 8707836088069808390212) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 87421443301523) (lf 900827140072210486) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558581) (lf 7379508371979579588652) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 90169080578056) (lf 6510338135) (lf 6510338135)) (lf 3457325)) (node (node (lf 1540244) (lf 1135024762163740739) (lf 1540244) (lf 1540244)) (node (lf 4228309039) (lf 1008901980485697582) (lf 4228309039) (lf 4228309039)) (node (lf 16443613413) (lf 114359142055956) (lf 16443613413) (lf 16443613413)) (lf 3473761))) (node (node (node (lf 11208302727) (lf 107213659291678) (lf 11208302727) (lf 11208302727)) (node (lf 11745468587) (lf 9298122867041077215256) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 9298167931624653324364) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224480056519836713138) (lf 135250937036836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 783713206178758790) (lf 918828887084392492) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568621101266) (lf 16845832248) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195139) (lf 130857453863016) (lf 3195139) (lf 3195139))) (node (node (lf 6715326495144419672198) (lf 900827140743299136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703145) (lf 7896071249239915102252) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332555735073) (lf 1098955282677235724) (lf 53332555735073) (lf 53332555735073)) (lf 3506487)) (node (node (lf 53330676293657) (lf 774711505085366296) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362543137) (lf 9298023803242437673012) (lf 4362543137) (lf 4362543137)) (node (lf 16577847527) (lf 129752439291926) (lf 16577847527) (lf 16577847527)) (lf 3309933))) (node (node (node (lf 11342520453) (lf 918841536971112478) (lf 11342520453) (lf 11342520453)) (node (lf 130303739125925) (lf 7379472335485979164702) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 1130511268005314572) (lf 44535523156041) (lf 44535523156041)) (node (lf 974903) (lf 9076870032243798425638) (lf 974903) (lf 974903))) (node (node (lf 14161191059) (lf 900815587817930787) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 900818892795478068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 16846028880) (lf 5973286937) (lf 5973286937)) (node (lf 3293453) (lf 9076870059731589120088) (lf 3293453) (lf 3293453))) (node (node (lf 18143619751945) (lf 918844280247222339) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548467) (lf 9298122878036193493036) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 738668406630514702) (lf 827459) (lf 827459)) (lf 3227973)) (node (node (lf 10773348927599370608674) (lf 7527046284777389129752) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 882806686598234144) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441021))))) (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 95119098552453) (lf 6641611576436974796824) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512599404548) (lf 7527172402059630149686) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429788191944845590604) (lf 1071957873766367264) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13490135177) (lf 963857187447791646) (lf 13490135177) (lf 13490135177)) (node (lf 1062944631225090188) (lf 9297933719155262193694) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513254010252525640) (lf 1130511268139532302) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 135805928259798) (lf 114361557975096) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29138736029701) (lf 963865983540813870) (lf 29138736029701) (lf 29138736029701)) (node (lf 65424767508519) (lf 963870387090407478) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509721) (lf 16846323828) (lf 123709622509721) (lf 123709622509721)) (lf 3277077)) (node (node (lf 48932092846101) (lf 1008916278633300040) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 810743595673223214) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 90169483231246) (lf 1990885) (lf 1990885)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 878297595049787416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 9297969744653746339864) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013061) (lf 7896107289032050409536) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449960495) (lf 2097184) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155211) (lf 107215269986368) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 8264952079822667284510) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 138001057775648) (lf 1761491) (lf 1761491)) (node (lf 1693418338862694456) (lf 9076897063737167347768) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1220741) (lf 918841538447507508) (lf 1220741) (lf 1220741)) (node (lf 135802102669479) (lf 6641611587432091074604) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827027) (lf 140754334679156) (lf 1827027) (lf 1827027)) (lf 3293473)) (node (node (lf 119309428007049) (lf 117653516173379) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 9298023799943902789678) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 1153052356020912142) (lf 7047258181) (lf 7047258181)) (lf 3490135))) (node (node (node (lf 11074117765) (lf 963859940656201752) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160357) (lf 7896107267041817853976) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679437) (lf 9298077857433082495048) (lf 1679437) (lf 1679437)) (node (lf 17248919761) (lf 101166076067876) (lf 17248919761) (lf 17248919761))) (node (node (lf 25840603750407) (lf 878297596391964716) (lf 25840603750407) (lf 25840603750407)) (node (lf 92487031301390908245950482) (lf 900806792127774750) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154915709076) (lf 1130534359360454692) (lf 134154915709076) (lf 134154915709076)) (node (lf 210014640652350) (lf 130855843250256) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118208171548823) (lf 963870381587324982) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 9297969755648862617644) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 118756383326216) (lf 778327) (lf 778327)) (lf 3260721)) (node (node (lf 86441664369572614550798358) (lf 6346391613663047041048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516127) (lf 7084369478396991160372) (lf 516127) (lf 516127)) (node (lf 15369543845) (lf 10066591766) (lf 15369543845) (lf 15369543845)) (lf 3195235))) (node (node (node (lf 1122313) (lf 810737553727979550) (lf 1122313) (lf 1122313)) (node (lf 15771984011) (lf 819747501761806366) (lf 15771984011) (lf 15771984011)) (node (lf 130305886822541) (lf 137997836353544) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852564533) (lf 1153055656032239652) (lf 7852564533) (lf 7852564533))) (node (node (lf 9530605704) (lf 963864889196724268) (lf 9530605704) (lf 9530605704)) (node (lf 93091568025198314593337364) (lf 819749701456150572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 1130537659237564472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3350935) (lf 17181802604) (lf 3350935) (lf 3350935))) (node (node (lf 7896026205551422750854) (lf 105558351306816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 7896107278036934131756) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12986944728738600452128) (lf 8707691942095406694412) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3522875)) (node (node (lf 303139) (lf 900812294651969560) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 918833285265195060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 828752495148040224) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 7527055291976643887128) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 918834384776822838) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 936856480001851424) (lf 15906726093) (lf 15906726093))) (node (node (lf 1138699) (lf 1008913529518686238) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 7379481342685233922078) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 1130493676355878932) (lf 123709085556937) (lf 123709085556937)) (node (lf 1112522164304265398) (lf 130854232637496) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190675) (lf 1008913530592428078) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 1008911880922333248) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564270233) (lf 1130534362313244752) (lf 14564270233) (lf 14564270233)) (lf 3424537)) (node (node (lf 48932092846089) (lf 1135017070347386952) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004373065187498) (lf 7084369475098456277038) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990887) (lf 9076536752677232869390) (lf 1990887) (lf 1990887)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 819744752580083736) (lf 4630585349) (lf 4630585349)) (node (lf 6715398561535624495238) (lf 819738700300075032) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906121) (lf 7896125303430559924288) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503516619794991923246) (lf 1107999865461932064) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155205) (lf 13087604814) (lf 1155205) (lf 1155205)) (node (lf 1071952929991475342) (lf 7527091324072197799966) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 138003205521440) (lf 14430134419) (lf 14430134419)) (node (lf 2056435) (lf 118760409858116) (lf 2056435) (lf 2056435))) (node (node (lf 17044108140551) (lf 1008905283517022260) (lf 17044108140551) (lf 17044108140551)) (node (lf 7010591510958326464662) (lf 7527055302971760164908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 7969660047360073564168) (lf 2056403) (lf 2056403)) (lf 3309861)) (node (node (lf 972878684850667656) (lf 138549404860494) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 8265042160611307880494) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 9932374036) (lf 7315693605) (lf 7315693605)) (lf 3473755))) (node (node (node (lf 13221798021) (lf 1008889885857701912) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 7896125281440327368728) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 8265105225299742343240) (lf 59928551661581) (lf 59928551661581)) (node (lf 140753462198480) (lf 107763145932836) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10671480971) (lf 878301994438541356) (lf 10671480971) (lf 10671480971)) (node (lf 12282388627) (lf 918821190637289502) (lf 12282388627) (lf 12282388627)) (node (lf 12617996333166656897046) (lf 1130511269750145062) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 17249050849) (lf 127557845188696) (lf 17249050849) (lf 17249050849))) (node (node (lf 100615985488019) (lf 1008906378532118582) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543129) (lf 819749695416352812) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 1153035862943596552) (lf 778271) (lf 778271)) (lf 3391797)) (node (node (lf 122056462221454) (lf 7084261376612771282968) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 7047274535) (lf 9076545764274534137878) (lf 7047274535) (lf 7047274535)) (lf 3342691))) (node (node (node (lf 1188989885655097350) (lf 864777994370547742) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 3020251149) (lf 963862689837924382) (lf 3020251149) (lf 3020251149)) (node (lf 1062963875027648652) (lf 16845438984) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104664461493) (lf 114360350015526) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13959807112) (lf 1008913530458210348) (lf 13959807112) (lf 13959807112)) (node (lf 134702591025317) (lf 1008900885806055468) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348761) (lf 1130517868833275972) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346069) (lf 963877535526600768) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 7896125292435443646508) (lf 499739) (lf 499739)) (node (lf 141302345490649) (lf 118756651761676) (lf 141302345490649) (lf 141302345490649)) (lf 3440961)) (node (node (lf 1368227) (lf 1008898685709058072) (lf 1368227) (lf 1368227)) (node (lf 140750441906360) (lf 963869282075787316) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638241449) (lf 1071946878649925664) (lf 15638241449) (lf 15638241449)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 878288798956634136) (lf 1204359) (lf 1204359)) (node (lf 10846928735012479320070) (lf 9297942723055982067736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 963870381587415094) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906676909) (lf 140750642249760) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624254603) (lf 94569275613228) (lf 13624254603) (lf 13624254603)) (node (lf 7449468943) (lf 8264925058224903012382) (lf 7449468943) (lf 7449468943)) (node (lf 15101206733) (lf 137998775877654) (lf 15101206733) (lf 15101206733)) (node (lf 7986815065) (lf 7969930289725995352120) (lf 7986815065) (lf 7986815065))) (node (node (lf 12147925139) (lf 864790095440904244) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 963880282695057480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 761939) (lf 1130537661385048152) (lf 761939) (lf 761939)) (lf 3408159)) (node (node (lf 84628054252200188107194376) (lf 963882476215304259) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 107761669537806) (lf 1925315) (lf 1925315)) (lf 3244369))) (node (node (node (lf 2483200005) (lf 900809545872900120) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 7379562404179991855128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296242312) (lf 1008911876090347584) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960233) (lf 140751984590880) (lf 16040960233) (lf 16040960233))) (node (node (lf 1679501) (lf 123156577935456) (lf 1679501) (lf 1679501)) (node (lf 167130062766124) (lf 9297978755151535980574) (lf 167130062766124) (lf 167130062766124)) (node (lf 16443449541) (lf 138005084799008) (lf 16443449541) (lf 16443449541)) (node (lf 1711436585663037500) (lf 134153572876356) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 47832447049751) (lf 1135006070465912884) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 9297942734051098345516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 9127067656) (lf 8389402717) (lf 8389402717)) (lf 3260711)) (node (node (lf 12684796045) (lf 1008923970718318659) (lf 12684796045) (lf 12684796045)) (node (lf 4362592303) (lf 8265060175009817395246) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 101165002326036) (lf 16443580645) (lf 16443580645)) (lf 3375457))) (node (node (node (lf 2617434119) (lf 1135014318682636312) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 1008889885857792024) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 1135019264605536332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986896979) (lf 129753378816036) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745353871) (lf 900814494413422636) (lf 11745353871) (lf 11745353871)) (node (lf 1482805) (lf 963857187447881758) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1130533259983028262) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304157438144) (lf 135254426697816) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118208171532423) (lf 1135014320695902262) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719529) (lf 7379562415175108132908) (lf 106115288719529) (lf 106115288719529)) (node (lf 123160269340830) (lf 882782497342226444) (lf 123160269340830) (lf 123160269340830)) (lf 3359031)) (node (node (lf 35736342749209) (lf 7895918115857467949080) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 864790089736650804) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 114359276273686) (lf 16040927463) (lf 16040927463)) (lf 3342697))) (node (node (node (lf 13490004103) (lf 900827138461597726) (lf 13490004103) (lf 13490004103)) (node (lf 7315234829) (lf 6641602572536254922782) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644900102929465358) (lf 1130537656016338952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 974963) (lf 17181229094) (lf 974963) (lf 974963))) (node (node (lf 3422740499) (lf 819750800632234030) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 1008901985317683246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 1130537660042870852) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 1153051260938453072) (lf 3326217) (lf 3326217))) (node (node (lf 31337759301641) (lf 1135012670153392192) (lf 31337759301641) (lf 31337759301641)) (node (lf 417819) (lf 1008900880974069804) (lf 417819) (lf 417819)) (node (lf 140752589668568) (lf 8707836057283482812428) (lf 140752589668568) (lf 140752589668568)) (lf 3547567)) (node (node (lf 29140078338053) (lf 6715389545532692463640) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 9298122882434240004148) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 1071947978161569824) (lf 16040960235) (lf 16040960235)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 774702703288090648) (lf 1335435) (lf 1335435)) (node (lf 100617059377319) (lf 7527082313574408159256) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 9298122883533751631926) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590605) (lf 15838576672) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217674763) (lf 98967322124340) (lf 42334217674763) (lf 42334217674763)) (node (lf 96218744414351) (lf 7379508364282998194206) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712329) (lf 1130522263792844822) (lf 1712329) (lf 1712329)) (node (lf 7852597305) (lf 8781623057767711047736) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516071190661) (lf 900818886352986164) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 123156577386574) (lf 105015777091751) (lf 105015777091751)) (node (lf 778267) (lf 1130537662727225452) (lf 778267) (lf 778267)) (lf 3522847)) (node (node (lf 119307280507017) (lf 1008918479804039244) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 7527136368864564609070) (lf 12953559221) (lf 12953559221)) (node (lf 8929278100447367282850) (lf 129751902421006) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342675))) (node (node (node (lf 10000343173) (lf 918841536568459288) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 8265006119719660945432) (lf 101716168335497) (lf 101716168335497)) (node (lf 15772262603) (lf 9298167925027583557696) (lf 15772262603) (lf 15772262603)) (node (lf 16040927441) (lf 140753461166112) (lf 16040927441) (lf 16040927441))) (node (node (lf 13758734477) (lf 138549740404803) (lf 13758734477) (lf 13758734477)) (node (lf 20401618988) (lf 7896071241543333707806) (lf 20401618988) (lf 20401618988)) (node (lf 134154915823812) (lf 1130511269615927332) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153060609606975676) (lf 1153040265016705092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 100615582834835) (lf 918834384642531382) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 7527082324569524437036) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338127) (lf 101164197019656) (lf 6510338127) (lf 6510338127)) (lf 3457327)) (node (node (lf 1540236) (lf 1135030262339436640) (lf 1540236) (lf 1540236)) (node (lf 4228309023) (lf 1135002771931119662) (lf 4228309023) (lf 4228309023)) (node (lf 15906676933) (lf 118757188632596) (lf 15906676933) (lf 15906676933)) (lf 3490145))) (node (node (node (lf 10134610055) (lf 774708756708950046) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 9298167903037351002136) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 1008923970718318670) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 17181212708) (lf 2007157) (lf 2007157))) (node (node (lf 9597722761) (lf 918841537910636588) (lf 9597722761) (lf 9597722761)) (node (lf 64325255864341) (lf 9298122870339612098590) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917878962176150) (lf 1130517868027969592) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3219847) (lf 135255500439656) (lf 3219847) (lf 3219847))) (node (node (lf 7895918115861830975622) (lf 918839888039215168) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 8265006130714777223212) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287299617) (lf 6789140486433576091660) (lf 53332287299617) (lf 53332287299617)) (lf 3359035)) (node (node (lf 1297089471455674392) (lf 783718704340123672) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11806208975238779568160) (lf 900818886755680308) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 134150485868566) (lf 16040911015) (lf 16040911015)) (lf 3211631))) (node (node (node (lf 13490004101) (lf 89620801503262) (lf 13490004101) (lf 13490004101)) (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412365) (lf 16845471756) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986667575) (lf 1153052357631524902) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 900815593925050414) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1008905283852566580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 16846094424) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 1153055660864077932) (lf 3162383) (lf 3162383))) (node (node (lf 31338296188949) (lf 918844288233209928) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548459) (lf 9298167914032467279916) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 9529720846) (lf 876647) (lf 876647)) (lf 3260741)) (node (node (lf 10773348923200854310916) (lf 774702704026288152) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150469) (lf 864791189248278582) (lf 55530505150469) (lf 55530505150469)) (node (lf 1941613) (lf 12348489760) (lf 1941613) (lf 1941613)) (lf 3473789))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 6715398552731947221016) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758963909) (lf 7896107283534492270646) (lf 13758963909) (lf 13758963909)) (node (lf 13429788191944845590572) (lf 1098979471933243424) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13490266249) (lf 963877533244899358) (lf 13490266249) (lf 13490266249)) (node (lf 1062952877763674252) (lf 6641611579735509680158) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791076940) (lf 16845488142) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 135805928259766) (lf 118759604551736) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1243006692703223812) (lf 1008901980485435427) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65424767508503) (lf 1008906383364194358) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441666201) (lf 16846340214) (lf 119311441666201) (lf 119311441666201)) (lf 3162391)) (node (node (lf 31338296188937) (lf 1008916274136809539) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466539) (lf 7896017207143898185774) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 7969732108252646506510) (lf 1876163) (lf 1876163)) (lf 3391821))) (node (node (node (lf 1089541) (lf 810737553325326360) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 7084369463003828371480) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455598217) (lf 8265042170506912530496) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927759) (lf 972891874627551264) (lf 7449927759) (lf 7449927759))) (node (node (lf 11610988683) (lf 109962438402120) (lf 11610988683) (lf 11610988683)) (node (lf 131404458745999) (lf 9297969747952281223198) (lf 131404458745999) (lf 131404458745999)) (node (lf 1990867) (lf 138001863180320) (lf 1990867) (lf 1990867)) (node (lf 1693418338057388088) (lf 1153055657374416952) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1482901) (lf 98966985883700) (lf 1482901) (lf 1482901)) (node (lf 135802102669463) (lf 6715398563727063498796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827019) (lf 666607513789169672) (lf 1827019) (lf 1827019)) (lf 3178789)) (node (node (lf 828746454143238280) (lf 117660831105102) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 7527172397661583638574) (lf 1548469) (lf 1548469)) (node (lf 7047258149) (lf 738671705165398036) (lf 7047258149) (lf 7047258149)) (lf 3539287))) (node (node (node (lf 13221601413) (lf 963853888912908312) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 8265042148516679974936) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 963880277192065096) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248886993) (lf 8707691955289546227748) (lf 17248886993) (lf 17248886993))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282405043) (lf 7896107270340352737310) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1130537657895387172) (lf 1761367) (lf 1761367)) (node (lf 210014640521278) (lf 134154378182736) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615582834823) (lf 963877534855512118) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 7084369473998944649260) (lf 35737953542169) (lf 35737953542169)) (node (lf 6376054815) (lf 127552476479496) (lf 6376054815) (lf 6376054815)) (lf 3309873)) (node (node (lf 86441664369572614550798350) (lf 6420178589958019465240) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575607) (lf 7379517383576880857140) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 972859988789952534) (lf 1892455) (lf 1892455)) (lf 3228003))) (node (node (node (lf 40133852209157) (lf 810734798842003486) (lf 40133852209157) (lf 40133852209157)) (node (lf 8633859947400709554314) (lf 864783498035593246) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697860) (lf 1130493675550572552) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16980549875) (lf 1153056755543883812) (lf 16980549875) (lf 16980549875))) (node (node (lf 114358739894408) (lf 963864884029186092) (lf 114358739894408) (lf 114358739894408)) (node (lf 93091568025198314593222676) (lf 864785697729937452) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1777753) (lf 1107986671322202139) (lf 1777753) (lf 1777753)) (node (lf 3416479) (lf 17181818990) (lf 3416479) (lf 3416479))) (node (node (lf 1253401) (lf 107215269249088) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 8265042159511796252716) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738332016672) (lf 107761535320076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3350935)) (node (node (lf 319523) (lf 918826693161484312) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 7896125296833490157620) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257865) (lf 11006148640) (lf 15638257865) (lf 15638257865)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 783709903281045528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 7896125297933001785398) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 972885277557686304) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 1134996726899245086) (lf 1006739467) (lf 1006739467)) (node (lf 3154468879) (lf 7527055295275178770462) (lf 3154468879) (lf 3154468879)) (node (lf 14027432137) (lf 1130504671472320532) (lf 14027432137) (lf 14027432137)) (node (lf 7986913385) (lf 134152767569976) (lf 7986913385) (lf 7986913385))) (node (node (lf 10268876947) (lf 1135002774548742190) (lf 10268876947) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 1135012670488936512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622395033) (lf 1130537660848177232) (lf 123709622395033) (lf 123709622395033)) (lf 3490073)) (node (node (lf 84628054144109948558278664) (lf 112155421147171) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 7969741115451901263886) (lf 1892547) (lf 1892547)) (lf 3457359))) (node (node (node (lf 1409392645) (lf 864780748853870616) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707362447522) (lf 7896026202248525037592) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044953874766045380) (lf 8265060184905422045248) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040943791) (lf 140751447654432) (lf 16040943791) (lf 16040943791))) (node (node (lf 11610988677) (lf 117659019796566) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176664260750) (lf 819741998834958366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564352197) (lf 138004279394336) (lf 14564352197) (lf 14564352197)) (node (lf 2056427) (lf 127556503011396) (lf 2056427) (lf 2056427))) (node (node (lf 30238650343447) (lf 1008905279020490804) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 783720898397323308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 6789077433839769534472) (lf 2056395) (lf 2056395)) (lf 3326245)) (node (node (lf 972878684850651272) (lf 138546787237955) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2072765) (lf 9298059828740921819182) (lf 2072765) (lf 2072765)) (node (lf 7852564517) (lf 972858889278324756) (lf 7852564517) (lf 7852564517)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 1008913529116033048) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 8265060162915189489688) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 9298122893429356281928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753462165712) (lf 114360215797796) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 11745222795) (lf 864785697394393132) (lf 11745222795) (lf 11745222795)) (node (lf 16308953267) (lf 7896125284738862252062) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 16845684774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050817) (lf 129756868477016) (lf 17249050817) (lf 17249050817))) (node (node (lf 118208171532435) (lf 1008913531129298998) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288719541) (lf 7896026213243641315372) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 9076770936559321677832) (lf 15101321431) (lf 15101321431)) (lf 3424565)) (node (node (lf 122058542669974) (lf 7379409281792660979736) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819292319) (lf 9297978767246163886132) (lf 12819292319) (lf 12819292319)) (node (lf 7986864231) (lf 101165136543766) (lf 7986864231) (lf 7986864231)) (lf 3178857))) (node (node (node (lf 1188989885655097348) (lf 878307491057238046) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 7315234859) (lf 1008898686111711262) (lf 7315234859) (lf 7315234859)) (node (lf 61028331806735) (lf 1130522262853320712) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980549813) (lf 118758396592166) (lf 16980549813) (lf 16980549813))) (node (node (lf 13959790728) (lf 1135001675037114412) (lf 13959790728) (lf 13959790728)) (node (lf 134702591025301) (lf 810743601713020974) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401673) (lf 972885277557686299) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 8707836094666878156880) (lf 3178761) (lf 3178761))) (node (node (lf 18143619768329) (lf 1008911880586788928) (lf 18143619768329) (lf 18143619768329)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 141302345490641) (lf 127552744914956) (lf 141302345490641) (lf 141302345490641)) (lf 3473729)) (node (node (lf 1400995) (lf 1134999475275661336) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1008905279020580916) (lf 565315) (lf 565315)) (node (lf 15638012073) (lf 1098968476816801824) (lf 15638012073) (lf 15638012073)) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 92369916723224) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109418018) (lf 6715425574329711493144) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 1008906378532208694) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484301) (lf 13959299104) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 107213927809068) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810471) (lf 9297942726354516951070) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712333) (lf 1130504671606538262) (lf 1712333) (lf 1712333)) (node (lf 7986815033) (lf 8560226100085774745656) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268876933) (lf 864790088998453300) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407757334) (lf 1008916278968844360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 1130538760896692312) (lf 761931) (lf 761931)) (lf 3440927)) (node (node (lf 84122774184073) (lf 963882483530252364) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 114358739402766) (lf 1925283) (lf 1925283)) (lf 3342673))) (node (node (node (lf 4630683653) (lf 900803493190197272) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335525) (lf 7527136356769936703512) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045320) (lf 1135012667535769664) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 17248936173) (lf 1071986461069115424) (lf 17248936173) (lf 17248936173))) (node (node (lf 13758734477) (lf 123156577386563) (lf 13758734477) (lf 13758734477)) (node (lf 167130062766124) (lf 7379562407478526738462) (lf 167130062766124) (lf 167130062766124)) (node (lf 14564237461) (lf 138005219033120) (lf 14564237461) (lf 14564237461)) (node (lf 1711436585662906428) (lf 17181474884) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84022336846697872777953286) (lf 864791194952532022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 6715425585324827770924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369933) (lf 972852292208558088) (lf 8389369933) (lf 8389369933)) (lf 3309863)) (node (node (lf 12617678988) (lf 1008923977362178134) (lf 12617678988) (lf 12617678988)) (node (lf 4362592287) (lf 9298077843139431333934) (lf 4362592287) (lf 4362592287)) (node (lf 15638241477) (lf 7969822183543728963604) (lf 15638241477) (lf 15638241477)) (lf 3408225))) (node (node (node (lf 9597689991) (lf 92369916772382) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 1134990677303214104) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 8265105227498765598796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577896691) (lf 130852890460196) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911371) (lf 900814488306475052) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864371) (lf 1008893184392675358) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 1130537658029604902) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 17181638744) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 900825489529700416) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288719513) (lf 7527136367765052981292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 936825693675978764) (lf 1843297) (lf 1843297)) (lf 3408183)) (node (node (lf 53328528793625) (lf 8264852997332330070040) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592289) (lf 7896071253637961613364) (lf 4362592289) (lf 4362592289)) (node (lf 16577798375) (lf 118757322850326) (lf 16577798375) (lf 16577798375)) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 918823944785068062) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 6715389548831227346974) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322920488879339945998) (lf 137998104789004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974951) (lf 8781623047872106397734) (lf 974951) (lf 974951))) (node (node (lf 10134659219) (lf 864786790262095907) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1135002774884286510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287234073) (lf 1130538759554515012) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 1153055658985029712) (lf 3178765) (lf 3178765))) (node (node (lf 48929945346057) (lf 1135012667535679552) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455200006170) (lf 1135001672419491884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668560) (lf 6051198666989325418510) (lf 140752589668560) (lf 140752589668560)) (lf 3178821)) (node (node (lf 55528894341157) (lf 7084324427007554584600) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663171) (lf 9298167918430513791028) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 1107976775717404704) (lf 15906726091) (lf 15906726091)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 878296495538143256) (lf 1597579) (lf 1597579)) (node (lf 96218610196615) (lf 810731501045317656) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 9298167919530025418806) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298226494919463764140) (lf 15972810784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1206988890263601156) (lf 100066833752118) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 131403384971431) (lf 7527082316872943042590) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843409) (lf 1130537656955863062) (lf 1843409) (lf 1843409)) (node (lf 7852466233) (lf 9076770962947600744504) (lf 7852466233) (lf 7852466233))) (node (node (lf 10268876933) (lf 900827139937992756) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091735) (lf 1008923975550238806) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 1108016358136594459) (lf 680011) (lf 680011)) (lf 3178785)) (node (node (lf 101715094446217) (lf 1135019267223158860) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 864786791201767470) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 134149948997646) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 11074084997) (lf 89620398850072) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 9298023787849274884120) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 918844280381472840) (lf 13758980235) (lf 13758980235)) (node (lf 17248936145) (lf 1108019656671526944) (lf 17248936145) (lf 17248936145))) (node (node (lf 1171471) (lf 138551552704636) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 118761350267028) (lf 16845668388) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153060609606910140) (lf 118761215164496) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118207768879251) (lf 918841538581725238) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 810742496161595436) (lf 3825655861) (lf 3825655861)) (node (lf 794719) (lf 7969822176946659196936) (lf 794719) (lf 794719)) (lf 3178801)) (node (node (lf 12617678988) (lf 1135030259721961539) (lf 12617678988) (lf 12617678988)) (node (lf 516151) (lf 8265105211006091182126) (lf 516151) (lf 516151)) (node (lf 15906676901) (lf 127553281785876) (lf 15906676901) (lf 15906676901)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 774706001822973982) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 774711505488019486) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 1135024762163740750) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389566579) (lf 8707836070477622345764) (lf 8389566579) (lf 8389566579))) (node (node (lf 14026924173) (lf 94568939372588) (lf 14026924173) (lf 14026924173)) (node (lf 64324987297813) (lf 9298167906335885885470) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 1130522266074546232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 17181769832) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551489900690) (lf 918839882200670272) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101716973658265) (lf 9298023798844391161900) (lf 101716973658265) (lf 101716973658265)) (node (lf 12986944728738600517712) (lf 7231862344203410636812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803)) (node (node (lf 1297089473536073758) (lf 810740302104395800) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 141300197744825) (lf 7896107282434980642868) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577781927) (lf 1153035863883120662) (lf 16577781927) (lf 16577781927)) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 86866653634590) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 774706002561171486) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 1130533258238197772) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 9076897053841562697766) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 900827139535339566) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 864791195288076342) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 16846225512) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 9076897093423981297774) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233365) (lf 109964249645128) (lf 48930482233365) (lf 48930482233365)) (node (lf 2056381) (lf 7084360467899201519662) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 140747018076174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293509)) (node (node (lf 10773348927598900822020) (lf 7895981166252251250712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940561512800755778) (lf 7896071254737473241142) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 68726792478797) (lf 936849882931986464) (lf 68726792478797) (lf 68726792478797)) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 7084333434206809341976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490495621) (lf 8265042165009354391606) (lf 13490495621) (lf 13490495621)) (node (lf 13429720636300764741676) (lf 140749836845088) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 110512261243017) (lf 1008895937332641822) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763625100) (lf 6715398556030482104350) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791076936) (lf 1130534357884059662) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 135805928128694) (lf 127555697705016) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10182836929063844724740) (lf 1008901984982138926) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 900825489865244736) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 2097403) (lf 15101272265) (lf 15101272265)) (lf 3211543)) (node (node (lf 48930482233353) (lf 1008916280780783688) (lf 48930482233353) (lf 48930482233353)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 8560027918612425900046) (lf 1876131) (lf 1876131)) (lf 3457357))) (node (node (node (lf 872488965) (lf 810731500307120152) (lf 872488965) (lf 872488965)) (node (lf 127005875364007) (lf 7379517368183718068248) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 9298059838636526469184) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927727) (lf 1062963868517138464) (lf 7449927727) (lf 7449927727))) (node (node (lf 13758472331) (lf 112161461657676) (lf 13758472331) (lf 13758472331)) (node (lf 855780147877691534) (lf 7084369466302363254814) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728659) (lf 2056224) (lf 1728659) (lf 1728659)) (node (lf 1693417238545760312) (lf 1153056756886061112) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 7084333445201925619756) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 6789068426640514777096) (lf 2056415) (lf 2056415)) (lf 3195173)) (node (node (lf 972861642219094152) (lf 123151745400899) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091061) (lf 900815588220796974) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 747678904554356756) (lf 7852630117) (lf 7852630117)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 963877532842246168) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160329) (lf 9298059816646293913624) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 1008916274136858696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153052362330144976) (lf 9002839860469435924516) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 9961448981879698046982) (lf 878300894926897196) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 8265042151815214858270) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1130538757407031332) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014103650366) (lf 135253889826896) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118207768879239) (lf 1008906378532012067) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543157) (lf 7379517379178834346028) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 129751499767816) (lf 778319) (lf 778319)) (lf 3195187)) (node (node (lf 86441664369572064459407374) (lf 6641539518842936737816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 7527091336166825705524) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 1107967979624333334) (lf 7449944167) (lf 7449944167)) (lf 3260771))) (node (node (node (lf 1188963496369373188) (lf 819744752982736926) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 900812295054622750) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 1130504670667014152) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 139104664576181) (lf 7969822193439333613606) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114358739894408) (lf 1008900885470511148) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702859493557) (lf 900814494748966956) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287348809) (lf 1130538758749208632) (lf 53332287348809) (lf 53332287348809)) (node (lf 3449251) (lf 135256305746036) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768341) (lf 963875884313002048) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495894168) (lf 9298059827641410191404) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12986944727638820388896) (lf 7969876222341210996748) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3375425)) (node (node (lf 417827) (lf 92369177919512) (lf 417827) (lf 417827)) (node (lf 140750441922748) (lf 8265060178308352278580) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257833) (lf 972867685371379744) (lf 15638257833) (lf 15638257833)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 734173610880778264) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 7895990173451506008088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 8265060179407863906358) (lf 57729796874309) (lf 57729796874309)) (node (lf 16980484325) (lf 1062957271447273504) (lf 16980484325) (lf 16980484325))) (node (node (lf 9597722763) (lf 1134993975838007326) (lf 9597722763) (lf 9597722763)) (node (lf 3154436111) (lf 783713201815928862) (lf 3154436111) (lf 3154436111)) (node (lf 14027432137) (lf 16845537300) (lf 14027432137) (lf 14027432137)) (node (lf 7986913369) (lf 135252279214136) (lf 7986913369) (lf 7986913369))) (node (node (lf 12147925139) (lf 1135002771931029550) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730989123407855654) (lf 918844286421270600) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 1130538760359821392) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3522841)) (node (node (lf 84628054252200188107210772) (lf 112155421147203) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362575925) (lf 7527091332868290822190) (lf 4362575925) (lf 4362575925)) (node (lf 1892515) (lf 1153012773601722382) (lf 1892515) (lf 1892515)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 864774695835664408) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 8264961083723387158552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 972891882211803272) (lf 9298077853035035983936) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16040911023) (lf 1062968266563715104) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472325) (lf 117659019165763) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176664227982) (lf 7896026205547059920926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352149) (lf 138004547862560) (lf 14564352149) (lf 14564352149)) (node (lf 2072701) (lf 129755526299716) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 1008913530995081268) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7895990184446622285868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 137453853360330) (lf 82472499068936) (lf 137453853360330) (lf 137453853360330)) (lf 3162407)) (node (node (lf 253979) (lf 138551552344142) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 918829986730311726) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 1062930883167911956) (lf 6778560549) (lf 6778560549)) (lf 3539291))) (node (node (node (lf 1543626759) (lf 1134996726496591896) (lf 1543626759) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 9298077831044803428376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 9298167929425630068808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140753327947984) (lf 118758262374436) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10671480967) (lf 864785690951942188) (lf 10671480967) (lf 10671480967)) (node (lf 16308920467) (lf 8265060166213724373022) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419557713788950) (lf 1130517866820010022) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224555201) (lf 130856380121176) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 118209782145171) (lf 1135007172595253302) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974313) (lf 8264961094718503436332) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321375) (lf 1153055654153191432) (lf 15101321375) (lf 15101321375)) (lf 3473717)) (node (node (lf 122058542669966) (lf 7526983234382605828120) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819226783) (lf 7379562419573154644020) (lf 12819226783) (lf 12819226783)) (node (lf 7449927719) (lf 7969822184643240591382) (lf 7449927719) (lf 7449927719)) (lf 3211625))) (node (node (node (lf 10268778631) (lf 900809546275553310) (lf 10268778631) (lf 10268778631)) (node (lf 3020201997) (lf 1134999475678314526) (lf 3020201997) (lf 3020201997)) (node (lf 12322920488879407095882) (lf 1130533257969762312) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1135041812513980596) (lf 127554489745446) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 1135014320024813612) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 819750800967778350) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 1130531062973005892) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 9076770976141740277840) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188951) (lf 1008911876090257472) (lf 31338296188951) (lf 31338296188951)) (node (lf 516123) (lf 9298077842039919706156) (lf 516123) (lf 516123)) (node (lf 141302345441489) (lf 129751768203276) (lf 141302345441489) (lf 141302345441489)) (lf 3506497)) (node (node (lf 1466531) (lf 6420241640352802766872) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 1135006070466002996) (lf 614467) (lf 614467)) (node (lf 1049465172316979368) (lf 828753594659684384) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 107213659242520) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 7084360455804573614104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 1135007169977630774) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484269) (lf 14496235552) (lf 16980484269) (lf 16980484269))) (node (node (lf 909820592747806859) (lf 95668787241006) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 6715425577628246376478) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206729) (lf 16845553686) (lf 15101206729) (lf 15101206729)) (node (lf 7986683961) (lf 9076734934150581715000) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147957909) (lf 878307492533633076) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957927) (lf 1135017068535447624) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 1130533264412213352) (lf 778323) (lf 778323)) (lf 3473695)) (node (node (lf 101715094462613) (lf 1008918477656555596) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107765) (lf 9297978763947629002798) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 118756785979406) (lf 1990851) (lf 1990851)) (lf 3277139))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 92919941079177) (lf 864774696573861912) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 8265105220901695832128) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960209) (lf 1099008059235991584) (lf 16040960209) (lf 16040960209))) (node (node (lf 11610988677) (lf 123158389915744) (lf 11610988677) (lf 11610988677)) (node (lf 20401471532) (lf 7527136360068471586846) (lf 20401471532) (lf 20401471532)) (node (lf 16443449493) (lf 1130494776941264932) (lf 16443449493) (lf 16443449493)) (node (lf 1711436585126035516) (lf 7969930296323065118788) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84023517546404981246148614) (lf 864791188510081078) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7084360466799689891884) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1062924286098145288) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 1212556) (lf 1135024764781297750) (lf 1212556) (lf 1212556)) (node (lf 532543) (lf 963865983540903982) (lf 532543) (lf 532543)) (node (lf 15638241445) (lf 107762072190996) (lf 15638241445) (lf 15638241445)) (lf 3440993))) (node (node (node (lf 10134560903) (lf 92369580482590) (lf 10134560903) (lf 10134560903)) (node (lf 3154485291) (lf 8265105198911463276568) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 9298122895628379537484) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911367) (lf 900827139401121836) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 1134993975838097438) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 1130511270958104632) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 129757942218856) (lf 3187075) (lf 3187075))) (node (node (lf 118209782145159) (lf 900825483422752832) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107875993) (lf 864785691690139692) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332555800657) (lf 1062926485121400844) (lf 53332555800657) (lf 53332555800657)) (lf 3424567)) (node (node (lf 53330676293663) (lf 9297870665461944008728) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362575905) (lf 8265006135112823734324) (lf 4362575905) (lf 4362575905)) (node (lf 15638257831) (lf 127553416003606) (lf 15638257831) (lf 15638257831)) (lf 3244397))) (node (node (node (lf 10268778629) (lf 918821190502998046) (lf 10268778629) (lf 10268778629)) (node (lf 90673421238057828838834188) (lf 7084324430306089467934) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712209) (lf 1130493675819008012) (lf 1712209) (lf 1712209)) (node (lf 974935) (lf 9076770953051996094502) (lf 974935) (lf 974935))) (node (node (lf 12013707411) (lf 864786796906020910) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 864790095776448564) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 140750642249755) (lf 6510288921) (lf 6510288921)) (node (lf 3244301) (lf 9003083083436616695896) (lf 3244301) (lf 3244301))) (node (node (lf 48932092846103) (lf 1135014321366990912) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 140752589619408) (lf 6051207674188580175886) (lf 140752589619408) (lf 140752589619408)) (lf 3195205)) (node (node (lf 55528894275589) (lf 7379472332187444281368) (lf 55528894275589) (lf 55528894275589)) (node (lf 1728707) (lf 7379562420672666271798) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 140748628738080) (lf 16040943819) (lf 16040943819)) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 783715955561054232) (lf 1335443) (lf 1335443)) (node (lf 127005338443943) (lf 7896017195049270280216) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 7527172407557188288576) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 16375513120) (lf 1957999) (lf 1957999))) (node (node (lf 1207006482449645572) (lf 107214598897718) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131403384971407) (lf 810734799580200990) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 137999715434528) (lf 1728595) (lf 1728595)) (node (lf 7047159865) (lf 1153040264211398712) (lf 7047159865) (lf 7047159865))) (node (node (lf 12147957909) (lf 918833290969448500) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 1135024765116842070) (lf 135802505339063) (lf 135802505339063)) (node (lf 614427) (lf 1130538762373087342) (lf 614427) (lf 614427)) (lf 3244321)) (node (node (lf 119307280490633) (lf 1135019264605519939) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 7896071250339426730030) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 8781623034677966864398) (lf 7315726437) (lf 7315726437)) (lf 3408215))) (node (node (node (lf 13221568645) (lf 83568118751256) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 7527172385566955733016) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772246155) (lf 7896125307828606435400) (lf 15772246155) (lf 15772246155)) (node (lf 17248919785) (lf 91270471270436) (lf 17248919785) (lf 17248919785))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 9298023791147809767454) (lf 3691421747) (lf 3691421747)) (node (lf 134154915823764) (lf 1130522264732368932) (lf 134154915823764) (lf 134154915823764)) (node (lf 1139548161054703804) (lf 127557308317776) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 87421443301511) (lf 100066497511478) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 7896017206044386557996) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510338079) (lf 107761266884616) (lf 6510338079) (lf 6510338079)) (lf 3211569)) (node (node (lf 1302559) (lf 1135030264486920288) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9298122879135705120814) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 134150351650836) (lf 16443547845) (lf 16443547845)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 11745452171) (lf 783718704742776862) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1135030259721961550) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679221) (lf 8781623046772594769956) (lf 7852679221) (lf 7852679221))) (node (node (lf 14026924169) (lf 94563235029036) (lf 14026924169) (lf 14026924169)) (node (lf 93089501971846011145191444) (lf 783720904437121068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108004270019068054) (lf 1130533261190987832) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293443) (lf 130857722298476) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 918841539252813888) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288604825) (lf 7527172396562072010796) (lf 106115288604825) (lf 106115288604825)) (node (lf 106389051217826615441096736) (lf 90169349013516) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3440955)) (node (node (lf 10625756967207516225560) (lf 819747501359153176) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197728441) (lf 8265042163909842763828) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 9076770944255903072278) (lf 1908841) (lf 1908841)) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 107212987547678) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 7895981169550786134046) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395977) (lf 1130534357749841932) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805995245751) (lf 1153055656166457382) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 945853788350218387) (lf 918829986596020270) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772796951) (lf 900819992307105846) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384921) (lf 16846258284) (lf 14564384921) (lf 14564384921)) (node (lf 3326223) (lf 1153055660998295662) (lf 3326223) (lf 3326223))) (node (node (lf 31337759285257) (lf 963880277192015939) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 7379508373079091216430) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 6125057700878335901710) (lf 1892581) (lf 1892581)) (lf 3342661)) (node (node (lf 88255274414894044026257412) (lf 8264916047727113371672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 8265006136212335362102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68726792478765) (lf 972878680487821344) (lf 68726792478765) (lf 68726792478765)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p31843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c61188317862e0e2a827c5d90d053ebe0f282911f5d3eb67d685e29f1300fc2138ff29ef714f47c4432983d60ca47bd423383d608cc0e4504d83d60c8c2ee822c9f0b07ac7c2440187da168c200504b83ca0a5c10b504987da100210cc1e504313f1e02f81eb06523f1a270c1e509c1411e2e58ff6a08b168c2e385e29f0b17747c2503b8caa177434147d38fa61bca3edc19d2075019e37680668e6f1cdc2be87650f951f0e257852e8c5718ac2be87db0fe21f0a0b4c05302d11f563f887d48df71fbc37d504384e616a4225900aa0831cbc15b503f803203627d5c1e51f5540f60cf903b807602223efc62b0e6e1d943ef4003800604d23adc8030eb60dd281cc4a701fd40de0f2828f00d61bb41095035939a40cc5044ff783ca3fda819c3cf039140c61e481c8a05f1954342502d832a0222815c0cd004540a62a890278792073a812c03b007206da811c089007606da810cfcf02be407e1e6831ea03b14a429284d8a0370e7c0da501995fe40445835017870a0a9a7d5c21705721cbe7d5872ea02b17bc809c5830d0540461e2832b06f20f82807c5d7047e400621490008e0b1fbc382500787e60114803500d85da0da2036c1e500d9402e2f88606a013129c297500788c61022802c45b0a5d400e0f58230a00316d42f74fff8122008a7dbc1e5009a01b62e88fb680d701ac000806c9f0b0c8c1184197832e3e127fec3ed005610027fdc26107153fe632a86829ddf175c7774ff7851e085a26ac4d50a5d1386148821689bf137c29184e09feb128c26e470986161c22378c7b10de13fce0cd833380ae0222198c33106fe0cca7f8c5b30bdd3e760f18f9c8e1307943844fef83ca0a3c10b80c70dfb1cc43f186fc8e67002c00381588e13172c029821882d3079407881690602086409b82fb8e661f7438442f785f60de417b4fed8a9a15c27f5c1430aa213727f4c119097d3f9e6d68bd907322cda6d6c393071e0e445a14da982c236a40c08dfe82c305fc0c58dac82bb0584009815c9fcb07a402182069fc7141c2b84fe18d9615d239cc7e10e713f7e2e1820e9fbb0ca4192824a9fb703fc01144b1896214ba7ecc6550cdd3f5e32a85bf0cdd3f561bb831f8a9e073a18cc31f06320e2a119c3cd079e08ca7e9c9cb138e0ce44e44fd187960caa7e7c0f502b51f4e3b287d29f9b172c7354fcb824a0bd2344c6a90da51a1e343858b0d113cde79b852e9f9304440dc4fc78bba08ca7e2c80d0ec70dd43b987629f870c4440387578fd61d5a7e0c4b903713efe34286830652136a7dec54f0ae13eee25286589f7307b412d80229f6f0c0c10c4fb5878e0f827d9c1eb0bb6166a376c7c10dd93ec611d85db00b208ba393c08900aa03a2377c7270fe21bba3a0c7e30e813ebe2f182171f5b1f043e64fab8fde1cf27d4c41d18d5324667182d719213e9e1a1834b17ed1fd600287250fde1b520ffc1e31ec207fa372c7f50dca1ed42b047e98ff21a8c373c6e70fd13e961c986b287ff0fb41ff4fa386062bfa0fdc1e303f53e861cb86b29f3f0fb42d1840f07fd3e7616b85a5006607f27cdc66d0d753e6621c8531089d3c961e68f249f2f10142334f95835e0eec09681c29f2706bc1df80c503893e4633486650b353e3e33b86c08a2b0e6430086b688af1eec3de876e88a3114428a84569f1b133436dc7a10e290fae0f4803d0b820bac120820c87d30fac1bb83e88db3001436d86d89f1717dc2204f898ac63e1e3638ef190021eca385c7eb0e153bbe0f58321047a08c2775c5a503f53a5e166838a9d2b0b141964e939dd63a4c74a86931d2d3bae7778eeb0d2e3bc2777c69f0d2a3bba7c2c0f502bd3e0e12c827e8e031fc43804c87990e14ba7c0c72d0f9d3dce2e1804b08111df63d8877c8e5b1fc439340f781ee0e2a371c6e30e591c467b987109eff187c1564f7d88e21c5e37487169e431ecc2b1478d9e421e327bdc5dd04613de60f582329eef03d40ac448b891615c27bac3a91e093dce40187b29ee3048c0888022823b043408e80229edf09641564f6d873e0f9a7b5c48b08cd3da63bc86f78fc61bda3ebc3a107cd1e2e401878a8ef71dec381c7dd0e051d463f187d68dd71bac3a846bd8d521af23bbc7f10eed3d9e3eb87e30ef11e76401879c8dd31ba43c64f659e321ed23d1c7bd0f451e8637387a09ec70e7c0dd4f618efa1ec43954f5f8eee1fc43e74f5d875a06ea7adc3b707822e627acc661072e1ad27abc39f07c13d5612c82a89c7b198433c8e3c9ea704940dc4f518bb21a127a7c6c51e9b20043f94f4b873a0f827a4c35b1e193d1e25380229e8b07b40f7838a9e7f3cfc1ed4f4384b20a127a0c149034d3cfe78586c69e7b0ec47934f3b9e620f6a79cc201074609fa79bc0fd03991d2e3fb874a9e6b0fd41fb852e9e670b1412c83a307153cc678c87689e5f0d2c1a38a189e5b273454d8f2b874a045c0dc4f2987460a12793c2bf06213c960a081cc9e471c943e0c7ef0e5d1dc637587708daf1b5c3e0857c9e431f84404473b8fc21cea78fc54b0d8d3c7607a80229e37128c25f4f198fee1fd278bc7671e2b200c3884f1390161c663de87189003200c4004f1187c20de41964f0f86b23c361cd83e09e17200440187669e1302ec1d481ba9e0f0eb4782c11903713c0e0d7853f076a070a2b3c43b08c915962b385110ac9) (ReplayFast.packedGroup 6 0x12d40ed81671b6112162e58e5085ef00d4726848505ee360a242c7e3007e0164044823f0fb90c9e2ea85ee85ef0bdc72687030fba091c3f1803f0b6a10242218dc91bca07040278e4d1c7e418414780c91f32174c2f740c98192121437f879485f7393c830817114a641944e842f79c9a1c0c7218dc91bca0f640e0816f009e418471f81df06020a3c38e87c1042500d6381803505f6067c0d187ef1aea35e46c0808100de0f646bf83271b0e175c7f8822f20060bdc6c483cb05b63d5c5e743279afe35e46c083d91aee2c4c3808b070d2a04cc6c58aff064e3d5a6bfcd791b020f646bb8d7f060240623f7c2fb006a1c0c0d187eea0e707241e683cf045540861cf81b88fdf37246f28e43038202041ec870194ce40c458342fb9b061c0c01a80811c9a37246f2906103822c548328a66826b4084074403582ca1c0c72687ef0fc6067c0d18f8b1b0637240278de50382390c17d823f00b2175c8018ff105fa392c6d88e5701e200d416d8135020e1c0438342fb8fc6068c0cf8e431b92360c6f281c1009e059417d8db0a02b175480a500786ee06e217dce3f01e20c0409a828f05f6084a3f7c7ef1b05200e2ea8ff88fdf03a41f980391c9a1fbc0cf819d1bca1f7472185b508120434040806f014e200c0f580228fdf03a43f785b50072400605984088fdf1fbc25981a31c86401c728487b83d6176c8018023059603fa3f7c0e907e600e43818e4d1bca06a43ee8dc90382091c2da84090fde40047cc47ef8fba06a412387ef00de21ea838c3771e0921ee3ee82470072029c83880228fdf163c43d8ff10fde072a838c4a701fe12fc1bc837f05960b3c16383610cde1b341f3506f897a14a4233506d88ce41ae2928570a0d3131c72c47938f261de2833c4090b7e12fa832c54f0395418e34f8e42a0c3393c2ad8de4a003174c800505f887a025a82eccbd0a5d416e534847d14d9411e1c28334a00f1a6c72b4703a04a1c0a04fc08d088e39543bc86f7013d3f767af8eea9f1739442078e4a8e07015c3818f8b1fba091c7214f8b80ae1c0c7c58fdd811206647214f8b8e063f7407490072041116e049845b1f1540867288d831c7e172c7cf87c10f9a178c775859f1c961d8472950078476390a243ce511b0638fc2e58051051e121c37e81d71f553f7672687dd1ca2103c72584b31cae1a3472c8fdd0d0d3fbe1bd81b89f7f13a427b8a42890f360c243878f0f82394471f8f9f80a2411a775c5a30bc51bf6028828f042e1bf406447038e06379272ac4471f3d1fc62dd84088e0739343818ff31dd61fc472a8577162218e47cd4e5596220cdc6c18e4f07b211b42ad8c251caa18e41f44faf878e3d5a7cdcd831f3311b472a4eeb9c9a1f743f1900f10071f8c3ee8e3f1b060f6414780511f561714800470380ae393438180811dd60cdc1ec88029f1f028c0114eeb866e393c1ec8eea8e071c0c11f8e4d00ae1f740cd83371ca20f642078e4b0966395c7c787431b620bdc0bd82db0fc2285a7c7ce57066e12d46d882f702f60b6c50e847d14413cf65208c2103b2311a401c50f0e8636c40bd88029dd7156c0c48a4510071f8451947039c9a015c04087028fc31b441f447218ad614ba381ce3f1b060f6414780510e421f8428787431b6205ec381474381ea4082390c3d91c9e156c0c4870385721cf43a187c10e42084c38181de8fef0e940dd47f19c9e1a7c72847dd8fba393a3f7c523097d1fae2ed822e8fc7393c2068e4a8fc315542874703837e0bf40ae40058e0600123efc5f10fbd1f7620c8e508f9717747df47c980be401a3e3c0511fdd1f162e58fae8f7b167c2f1446187e611823ddc1e31dd505860c281608f631aa47cd47af8a863e3a3d6c47b1f3107160d781c483f3078c0fc41fd83c607f21fec3ed07f9100e1f684028ee70ce479e41c7835e071a0e1c1af0385084e0f28212842f079410b421583ca085238dc7730e351c3e3b9870e8f2f1ef43cb47898f7a1eea3b2c7bd0f111c363de870c8dc31d9437046ff8eca1bfa379c7650de51d763d8875c8dbf1ec436f47238f621c8a37cc7b10df11e1e3f087868f031f843c0474d8fd61d323afc7f70ebd1b763fb86dc8f0b1fdc3c2479990061e623a9c8030ea51d1e3ee87468e431f7439047938fc61e4a38fc7e30e3d0b0e3f882c28dab1fbc36a457d8f9615f23d5c7c90af91ea63e3857c8f4f1f142be45218f5e14823cdc7ab0a411e663d385208f2f1eb4290475f8f521482250c79b09411d763cc84a08e8f1e5c25043758ebe0dd236ec75d06e90b0e3a382c2800b1b7400246d58daa001236fc6df00091b863708004a0b313ec7f64fdf83d23f7a7d8c1eb1f613eee3558fba9f170fd47c54f938a923e4a7a5c3c71e951966355865884cb07b4132422f83d608ba116c1eb045911061fa84409e07075c781420f83d2083a106c1e9041908260f48208841707a4105422b83d608aa2fcc6ad0bf11aee35486ba85a307bc168420783d2081a35fc6a90d7d10261f984088653017c1944eef80be3bba7b9c3f31ee511862308408a0af0d941cd8366a00f07ac0ae80d304553cce09c8022850f032c011428385060dec143429d8a420dd414e87ac8ec316ec80342a187963cca14ec7bd0ec108c611d805903d63ec42ed829d054208c282ac05904763e12829c0f5004602cc828c43d08d1)) (q (ReplayFast.packedGroup 6 0x444629e9094a21f0ea405881b50212045403780811f72436a886cc2322171514400910987864382883c439184144162498570a20702b40528022a203080412450ff858a0bd287ec52508d143ee3cb87fca1f319c40938330a1ef152c84a50f58a5211a2879d083089943c621c844ca1df0afc86a50ed84220c3a86ac39721a943ae1dd8545026619ec0e383110eae1c52874c5bf0811439e11290e581a20a9a871c6cb219d438633b86c4a1bf25640eb8986a1b702c486d50dd8fe63d6286dc1b5050a09fc08a90d6a1b3152406281c6a1af16f410650d585c61d343fc86b4a1a7128c26d50d181623d72867c49d0aed433633b86791809432e8358468a193015406c50c78ffa43163c4855ca18719e48529094a0fb0ea483e508984824222860c619217f02d414247178cf20c42239c71708e542f62a78f24a1230f3c84850bb89d2159285cc3c30d8a42de78981c4a16b1e3423750b38a8e10e485450b18c521b1a857c6771e9d3df62a481331efa071a856c80521573c647ac50a98d8e1e3423950a79e9a1ad2852c6a321471b9c40350a19e9a42523b2c7651015427e3cb880aa13b0f1c1f3509b8202408284cc67d0d89425e2a39095877a424e33c86c48ae715342b9509181a60c7a847c35f07d115ce27d8572a11b034c156508b8dce1fe2844c03d0111421e04080e2a10b1e8c40550838eca1ff2840c3c51ed941fe3fd878708a541f605881ba9def18a477b507b80921fc2786c3c5069a3c3283cc3c3038e1b1483bc1270ce20cba83ac21b054d08262db8208805f16bc0174fcf832a3f3a834c5b7007a082a78ec05b1e3940fe02d903f02c5418e2d285e2a0c3170c2118460890b017424250578eb61d24171504f8086082a159c28f05653e660238f98a07715440e740038382000a81ac05f0642400a819c0470b820bbc10650198b4a00ba7ffc3c51e913fd62d285c7018e00ba7eec04d09c13eee1d481b888c3011423044e18b9e13827ccc2430b6e3e2e174820c9ed316bc1ff4f5f858a0cba6c3c40b1b0d39661808afe9caf01640444e55878a3c3a71fc3ff1ebe178a6c5c3d91b1500be017826f03f51cae029830104311c161d18f428df704f407f46f980ae066404446f58b6e082a36ac2e9036915e606d81b4818f1cb43e785e2813b0234137802f009e078c078809d0dea1be436a872b0af207ea001c04f0df61c1400180c69b93148c2b84db18e521bdc04e4d8b80a20a3c2e58faa9b1300f41414d878b5e07ec7b090488543400c117820d0542082a6c1c5c3041936062a88ff49aef0e741f08381050926c62e1820a8ef71dec82447eb874a06e23f1c037209100d62e580348e871b74243c75506210a1e07a82871f9d121615187ea87fb3f746bc4025804a360a1efc35507c10b9e1e283e2846315843af87b481930b347dd409f8cee2942012c0c900b20094242809f07fa0fe42ef8cbd1bca10b424381a30476415472c868d1cae396c3a190030642372411987e304620b9c1ef83688fc707047268f990cee2b4a3a1c485004a027c1fe80c91c9a121c82a8e590d1a395c11d83f90bbe10b40d18de500b2176c25b8f991b621d0c6e490730382059c4e847438476068c1908703a0ae06e2243ce430d2a1a6c72c903b1cad121606484871ca2360424287031c8512162eb8de500b23bbc82a84848e071a7434b8e5710063962243c0c90bbe1f8c34990551cb112166e48233038205c483489d287fb39442158e4e819303246c1431d87920f9a17dc5a9011a00c413980a11ed20ffa064ce3f1b0200947268485085641846f28e4f051e03246e482fb02e207047cc8d870c7215da064c02501923604242842b090e0a3c7278de51c9a4184214805707fa13c40be8db100760c743a18fcf01ea26c44da8bbd079e35da1fece4b1c9a418420587031f3218cc72984450b5212243c8877707f91c0e72690610e0639348308a531fc6148c25e4d8793aa40cc5084d779ffe0a9a243ce4f1bca39348308e4303120f644f589e10da215da242c0250816121c04f8e51090a00d2243ce4d004a102c6f28e51090e1a4c34c8f991aee39626c0c08300490c767268e4b1abe111c7e78743032e0c7419281cf1cb21494233867718a91f8e8318e50813f027c72747038e86294a17dc4e51c9a37946e481c105f51c061bd81ba826b0f1c1f240c9810a009204fc4271c9500d62d185e30f9a1f047cf40259b0604d402c80350fc604d402c80351c9a03240448025007e00e47288e4b013e357a064c703006a032409a8dc904761c026bfc11301fd1c063808e429af300c472a4d779cae195482747019bca07040b783d9139a40c451941359b06393409a8701026a1c0c01a80c91622091c71f8e43051e37246f281c102de40d26bacd75158a04b46024d75826204bc55447ef9ebe0ff209ac0c902690bde11f80888193360c01a80c905ee01643f1c23f011200e407442f78192016417b80350e0639347c5803f011208ec7218dc91bca05bc0e083d90a1e41943f089ca8f2b0ddc19a471f807e076e2da8408819300d417b81db0a1e1c0c8328e4d1b9238fc6f2828f01921c067cc86391cb503260e0804f0a1e155472680c913a2059c6d884b51c961114729863f1cb51bfe292857483b7393471f82f70e0637246f2804f051e121410b87310e3e3e2c0e086fd08fa) (ReplayFast.packedGroup 6 0xa6408281b1178a260c60186cb2259456e14c810503622f1424e8982a20f14d483f851ea1bf0a640d88a33020a2f144c1849d180b30842a480e920b202f4611812f22120c1e1e18306978b07540eb8a32930730940e98a4483630a64082907d178a30140eb8983226a2d940d783b51e562f7c05980ab188245648ad83470722453415f8c0705622eac58a821b010206c24c1cc0521be075c5b291351e0a075c04c80b31882028c05591071306313c30083910a3e1fec3c387f30a6a06bc0d98c470a9210e43cc8455093e0fe4260515d817a03440e38023024e03fa872c37b06ee0874872498393060eb460186bb0d7e0424321802300de03ac06882b11755441e0eb910722b73c1c627510783ae3c141d2866117bd30168838c04a2af0204076510796a6441c3009156a2b317041075107a20e455e7838c26a20f30945a9910722ae0abe23d8c2085570abc1c082aaa2af455c29887fb0f0e114c04c9134a2af14c428a511d874a44728aac531218e14528a9c61508c944262a29108a2a3008c2ca8440a297046425e51498b6e083a5e2cbc5023214240d681b7187e00e405985231fd243a425e45218ee2148261fc49d0ae12f167958f07178930260598f5c98070eb40dc4bc5978a0d5c6018299160d301689b8c1e98072f141ab907d1b5a2c5c08283b520fa300c59c849d229e2d8c2a586770d8a201478c8f590a6a04645ee8b5e980704141da8af90cc212748a78b130a9619dc36288051e32147c89b8b0e978b0a64082907d17892f7605981b6978b0cdc1b08081093a03ac07680bd0166452c6d6914f22922f145f08c4d228e30225e2c3b518062f745e2854502660c1c84a4c03876a198461f8c051806151433b8f4f0a3d30fe1da81af057e43ac8a68c3ea29f15342818570a29b198428f87f30ff21d6c3a682e0a2972d4c5e78c2717ee307c1cc86610a9642547a6851ea2932d1c59c8b63228f0afc87551458c3e08441e382a8845b177411651438a663d628a0c4ab01fd1cee2a583c30cfa1cea14cd12f053144fe33086a29e3f0f0c78f512f873e3c1288ec117036942861e38f48a1371b3c35e4fc58a6a1ada6bac679057e3f143624aa9843a08941b24a9b8cc243523f6c26905bd1d0e35190a30d891cee09986eb8d920c1e78981c6853341f408286eb073e06e4080874313ee1b4484e8a411412152406283c30c52095c54d88051012202c3a5873b0e320a640e387e107ce278c19b83c506b244bc5138a19148e0c1c1ca87ec95371b44520909d216228223a1d07d020a1bac1cf81b90e861b3c35d886f893a44b23a1c39f03721b4424e83e70aee15d41e2854d02ba1a1c6ba8125096e1d0c3bdc6791bc11d0e6048c05178a19dc3308f008dd71bac5228b65073e3a7c620854b0e86313c1cc86010a6a1adc3f98801212a301c1e283e106a62c523a1c39f078606bc36686bb213a0fa41f381b917560cdc17683c504ae2f7c60383950cf204b415f87428dd706bc29f81d513ee0e7c1e18e9f147e14c43758a470d9a1aec84e83e907ce06e450482ed078a095c50c8a27072a1dec15f8fc48dd718041cc839f0d6e1fcc4009095144e0f141f0835313c51ae605e8f7e820b041455a86b9066e21ba35cc105156a1bac4e6909b158e2a6c29e86b90fe6200484a8aa91e5b0f147ab46b9820a2ad435c8ac90dd6426c56385331eb23cb284dc9cd0fc22a6e1af8a668dd7041455a86eb10df21bc3f08ac690df41f453c86b915920e640828ab50a664474560839f0c020f841e2853d0d6e428455446eb820a2ad4375886f15511bae0828ab5227e41f453c86b915920e6433c8a9b2136198415f86eaa27f13dc2788ac7158a1b442b94a9b95360d64533513d84360aa235cc105156a41f453c83a10d720e547a98a9aa24b1b341f4511f8b8216f435f511d820a2ad474fc0b31ec51ae608286b9100a3a7c5638ab50d9e0e8488e8aa9077a19e41f383c715161b0c3148ac29d3f1ae44028105156a0e847828f53037227341d08e9f15161b3484e4e9f95360e841e086cd0d7612dc3bd84f706922aa474f886f86a6299a3bdc53d21251ae60828ab50d9a041455a83a10d76041455a83a10d711ce604c8f5c8d73196c3a58105156a0fa419b81b902020bb454d82e3057e447a28fc6010a6a1ae213bc3ad0d7907c629a8514820b4494563886f02ca41f453c839102323c1479681b7075a0d1c04c80b315922b042998f590cc218043f987f90ff61d3439c878705620f545458a6701020b8413b81f103e607d408282bf1552086c0d8c357049104163ad90d50a3e06c422a877b02090b861b8826905c144ee1b682e2a27310e4229512590de41f453c8f05075a44945609137816644d608c81b6a24b2b2429a85150fe6200489251338a9a15d2437c86f159227340ec8ac722630eb40dc912f893a1b2c35d912d896e15da437c9cd03b22b1c83e8a79076e0ac45458a67093a44b4439886f20b22b142a1902b01662b04857d0af0a2944b6439886f0a6a2b04059902b836e03b40748123022201c481547ed8cc20b8a375c2e30d461bac3f6512b844a3f42306c6130c1a166a894c07701d9449e2a190e0a24b127428490590ae22b1429b91238cee44861db86c487bf0f141ef511f955244761e283e6a23719848775119a10a133288bc35307c144563d991139002))) (q (q (ReplayFast.packedGroup 6 0x28ea91cc757062548d612c82a71eaa02f430f9235233548de02c9002a46b3c4c78f5233825a0c42918c127066948be2a58f94845b08b4115805f09bd48b61d8833f07b5054e0a981caa4570e4c35a5229817a437a913c51b0d890dc61b886c2a44b151c362522387960ab2323c61f0c8d4886338861f0d91487e1008282a43b186414150b18a8e42c290dc05500b6069a90cd1df1019485e8e192159e26070a83bd1c320ee070a909c1ef23e148461db92108d733c7c35c919aa4231fcc3ff920f860a477a799c13f1e65483609c9038a41713fc2518fe8a4130af43ad437186e20a5418752079e321ada06bc5050355035606b80d4a2cf10148b34f679ece181a902c10f0242008a901c34b068228ba900c3b5069646448da51ff880a11aa7e5c3a51f9547f678b81c4a3f70d2c4f551f990de073206ac0d5004547de2c38585070a0dec12f82f505e6011c32cc10b00450b261648658a3eb0bcc17a8047041547ce47388eb0b351c36386876ea3e30b1c01151d3880a474c25d51efa33a0be28f6c21d01ae0aaa8f5c3f3085947a68c88f94a3cf016411551e5880a11928f1c2e9050547861a58e069e770ec479d51df8ee20f6a8eec50b2295476e2f68648a3b30ed40e250bf875242fa8ebc34b07b5475609985450385474e2948464817702ec0de51d184be41d28e7c25905014696316862f0b353df61dd8f7ca21f46ec8874983978a260a8b8c39322e145461fa915085c30e5417043fd881e0ff201ac40f006940de0269036a27316b48d2449f8946127a896c0d1225942e623d91389fef152c85c4fbf89e63efa3aec0511fed1d1e1f8875c89430fc43a342c387e212820f3c1e70585470e2a591c2a1330ef484c4f69806e3da27e7c0571f9d147e1cc851ea1370f2418f43158b7a0c524d8c04b13610e861d0909aa0d30914834471f88521c7a7efc04b1fbd47361e490e0a39706e40dd808f1ee1472609181bca38f152c3f98f15100207148e2c2931e3d470e1e186c4a383086c7e850998a864262182c54b1e2a20040e183050d8946fe29e8560a37b087412582490c66015415551bb816244728dcc21f0c5e3d528dbc7b30ac13e367c681c2a3130e041bb8280805b02340169188a36b151409781c28faf1b343eb51b38a9e1b442ba51b18ac246be77886c4a0eb0f2c83a51ad8a2614441db867722321b128d5c141079a0caa8d4c1cf02090c56021827d041d0c4e18a836d0625065602b80f5032a057a8d3c4f909ee13c462551a585ba07f27d6cfad042d468e02d80d88f8b168c20987c4a3430d7c124519f806e16bc0fd519d808616f413e820aa337152c0e25199800e03628cbc79307fd465602e80d8a3273e4c8c8cf1707b5463e2a590f71e263e528c6d019231745f415b5041852241042705189800a041a22fc0370b5e462401744258b7600fc212845ea3133d841ff518785b22b82033c04d00ce13828b2c04722c946162c8861ca30717cc7d9432386461a12211c5bb0846117e22f8408a303162430e46e38dc615f2050c08d01410bee22582faa2ff1f643be83fea2fb1cb439f517b86421cca8bcc53f106545de2eb822e8e5f0a442e7804d056e1cbc10b4c878522321a8bac0850bda10c2376c6ed00d145ce1da83da8f63021412640c7818e1eea308c3a70f61182e30586110b3545c62998f3b0d6d45be0f681eb054d45b604a808f0a5e45ae1be81baa2d33d740208c0290df05340a980228acf123430a84a309fa101443784bb0ace3e428b3c4a309fa12f28b2c2ef22b1458e12f82aca2c30fcc1fa8464a27314c489c466b8c1e18242cd46678cce19ac2cd515f8a7a44447788560a2bb0f342a881550399456e1e68141039145362a88143039543862a88143039930161e68151039121be2f2842c9067071428ac7110ac1127e27f914a8533075c40941b1882234ea082c515036241f408281d313ee0e4414c8bc5130620cc51f8a410a9210e44378a470c0207c43f987f91002127c3a68101024a2864797866122b64382437c10503620a645e28983180a300c437910c980b14540d8810503a62904082851503a606c414c8bc5130641f44fb8833147e152421c914d180a291c08081f1093e1fca815c46b08d212d483548338166124c41b88330562282481589e2980b04142a48515036241f40e989f7072210e48a68a4703e21fcc3fc8c05093e1d340928a191e5e19848adc26f05c9301621c8c05020a15240d8907d0a2a074c4fb8801229a291c870849f024a28628a6c105053206c45e286cb1305438628a81b120fa04140e989f707220ed414c8bc513061984883847720b24384521449f9e2a0e4441b8833076a06bc0db8c030372028c0558a4706f20ddc1bd83a50a6a28647978799229a127c15882bf1412278c513915d20e9437e10d82aa980b06c483e81050a2a074c4fb8299178a260c30086cb148d145614c81b1020a2f144c18515183e124c0598c05146542be25a84668a2b437c14c8105036241f45a98bc513060f0c2a58515221a309c29a8573215e308a28ac1050532152c1e181b120fa2d4c5e28983093a1b2c61385350a2a1fcc40086c50cee4164611512d80e203aa886c3ad0d75437e86f8f53874a3d4a86fc29920fa2d4c5e783950cb604140d88bc51306437c0598c1f22b644b4613851f20b244343f9512da2b6) (ReplayFast.packedGroup 6 0x15928fcc3c923f14cfe09683bb0a293c6e27d8f1aa67b0afc952533b872646fc8d887b50f7e3c643b8922b26731a441ed53378fd248aa99ac3db08ae1592999c56508ae4a8230dc61b0cd21afa94cc38f25314cc629c84e90ac14cbe02e9176a65b0f0c0e3532b8cee1342994c3c123613c461a98f10a63b074c98e52d587764b52851c3572145316e29e8c5a87cb0e7c1f2520d821a4832858c3c1216144e60199138a0f3152c83c4d75877a35d286dc3a921b50a1e02d828685d30ba43f55213874a481490982f8a64f0ef45c551c78766471a7c3c53d1f0e158296dc1d510d939d627b92da9b3f13dc4e14d8d9cea36341488d9ea64b0e6435a532383b2203a973c1d725cd484690881f0a643426455352078726481a98fc68306611bee08586faa63b0ed48da531ba5ae17ba98cc045081117e619484d884c7098c2fc5317a60a350a975d2eb101546be8d78562a62b14f4890531386fe0ddc1794d5588963552983c1e9260d4c462858434a61f0edc7bd530d894e0b1a985c61724f94c261fb85970b1a1a142715305a60a3b2a983c1ed05014c1620b8eaaa60716f430e5301824e137a37dc4ab0df54bfe1e19178a5fb13dc51f52fb8b6616dc17952f9874e199c35f51b18a7a46c28c2c58323094bde344852e9f8f3f1c26c52d783d24b5a6bfc4f3184502be0578022858f0b1c6bf52f58b0e165430e46fb858e1bea8c0c57f23014bce1bf80fea5af07ac1244659807619640444a65a5ae2992388c7110385145629f85150385277e4ef834113c14bc6299853115a14bbe23f9154a5db14cc2988c2ea3e30e947a291f1071537ce149828f1be54bae3c485629ceb0a4c1478e74a5d302cc0dd52e783aa20b2972cf1903e14b8e29f83b525c3158c38881c4a5bf0ed496ed19103893a6e43c885f03e22242733ce6705223a6a96dc4e913f94b6615889daa5af297c1588a5c906714fc1da8832a20f18041cc91068d73200478a825907961ae296ac5450266071a969c08101d549ee0e9927a899b13347ac50d7850a011c86b52d19e9a1ada967c2bf25754b362e0866ea56f16f410752a9a5522fd205bc0b7022a06d2876d0ed256e2f5a965c01f02bd4b260cc81cc840b07bc00f801502b60cd203ec35d040a01f412452bf8456479c02f81a4a52f4afc86e40b9822a02e2851c13b252d1a9685186a4a58f0d541f452c582663f0a8fcc55123f102ee1d480baa3930ea405b91c8a5870f2c94852b787a64ada92ec38f05c502e605c81b68e6f079439b8214a44f497417143719002489c1b852c187261ada95fc39725472004951851b21293a967538ea5205e195494452bda45e1c543ab92b8a577095c1ca86dca57319e491952458a6a3d6285fc619217d48ce15f833b2465485e1e19245224d47061e5821b0786152c8e0921706590c761cf831ca56f43b41a58a20a49317ac924431186760c4295ac5df00c6093232bc6570cdd4ace1ed92b19e1643da16fc10105bd49ee1e1927a9e7f0edc79f52afa1c21a1a167c6ab059e0e2a956cf1510021ae262dc5430a8e316a955c38f2541445e1e29116a5470afc95152a986723072953c1e903d6092a952c1311f854a8e33c8370a5430edc94c529f8ece4a7640091268cbf19e432f50ed868e0d2451d465f877a0cf415f81af0a96470c7fb8d75100e02f412a875721da0a9a1f1c3c506a60f8a2bec65f0cc615f294dc3c90fad0dd63a68374a5330d1c1ed5297859647028d5c35307d13c4610d83c91e213f0e1de867d1f864262197d15b02820cbc8d5529585960e2a949cf1523354a4678a880120ee0e1435c528f9e9a449a8ffc48d23fd4a361d883da8d730f0c35c528b857e2014403874b0eae1b9c171831102d61a8a8eac3bb23a94a262bf866ea50f42b487b4d838096360a942c5b30cdd4a0e1fb83f30975494633c9250a5030f1c3eb527f8a960f0c0e1527d874e19b435f430587860c128cdc3c3233548ee91d927ca4cb0e949324ffb9ff600f41785265822e499488e523ba40648ea228c451210607c293ed20317fd49ee1ed8f17245d49e61cd8fb4899b144c266527784be02a482f5275876e151c1ed8f0b212949ce30f80bd055549c620284bc86130c243f9526380be0aaa85bcf1f0786152c85b4ffb85e2498c1054fd18d5a3fea14dc29b1fa149be20284ba86132004184861f1e3d0c261dd81af1e2a20048cd8309017a1d6c12a82ac82a305440a5802286130ef42a591c30612070a936c2ad054e49562ed90028f27495488644818f261202935c4a3098212fc27e8760a10b42142644fcb8cda3f2a934c7150e16063a4cbc9971336008a933cf4d247d4996931904f05e141de2a583c31e2a200483b526385e2170417a52618ce2138a92fc3cd065949760808c02a4b7202c36452598c2a1afa922c80b0e3246d21b8c3b910021d4c1b8875a9ed311147b4432fa48a0cba92bc34b109949561768c029f1b15147c6512b98060bb435f50a98a8e42a21d1c14522550bbe1d1828305de06f28fdd1fb16150f961e483e4a42f19c40939216a4a71b3430b8276a42b0f0c2a592151e3d494633b8c18a46b0f0c91a524f858a0caa926c1cd00b6073a925c7f310024262924c5e70b35491e3698e32a48b177402e822ea487175434252418a8a0f0c84c8133242948fe1e09126a47b015c0af523b8686)) (q (ReplayFast.packedGroup 6 0xdf421290c11361109610386ed05e90c9e635872f1a010bd6000852d08ce4674232421798d633e420d8cfa840f33f4016821700db2514635406b9f5233e2016c02d00aa01ac02b8059002e102c00086ad07121aac1c1838703d20a9c10b935b19f232146668c9719fa0a3c2db83270b360cd468285d3061601b4680406b81c245aa016c03d08160004044802d0b0a012e10591bb041900b62058001007a02241c4852d06fa0e1c01680ef040e01ac0258d82840f0004205852d071200b407782f5207a0df40dc40ef81c2037c04b402d800200f4205808902ca0e241be8383070e14ac0f4802301de09f403580e101be081c169865901fe066409d8ffb24da0a1495f8425199a31ec6428ce9191e079402883ed005901ae205800107120df403582f48de7106467e42f599d233ec2068cf8840f00041c4837d040e08342de828484fb3fcc81e80fe842f102c000838906fa01ae4d890c11ee5012e259903d03460bd2000c06b042e08e40008c6b19fa107420f841719f233ec0258ce880d709f410b823919fa01ac67c823519b2490c3788d010e6a4112378c63d1a0d1b566898ce30d32337213ecce9042e08d411c934f0bba33649aa8cfc80d7085c11a823919b233f40358ce9269e17749aa406b842e1b542e086f119fe08e467e9243046a336435686a900d6110c223861d04fa31ea035c5a300560ffc3bf86f300d6062c0bf8cfb096e323a378c21704721b542e0847700021ab429686ab0bf61bc4232843119d211144bd8fb30c911bc692182170daa08e467e823519b24d3c2e287bd0fa21bc4035818b22f91cd63e886f100d6061465346d58daa085c11a8caa8dab085c11c8cfc8097085c11a837d070e12cc25a82f5009516861be838309c315bc10cc3e10d11085e666800118d63e9c10b82190d561aa49668d030d3233ea10cc2190f821f347d385cb042e0df48bf84e10b421cd402590610da91cd667c841d0bc5138610c87350de201347d38ce90056105c03442199f4e085c8bf85cb009a086417e86ab09c234047a884239a061a34682404b9fbe012c1c4837d084516862d08d029ffb1f3c3bb8ffca2ff1aac35492cc8fa7178c3e9917ea59b0bac9664fa7842e090c67e4423a0c2108c1424217842e000412842178bce085a183cfa7144e0d04519421783d216dc9218cd9042e1ab4355934f0b3633a40158307206f104467c86ed8c8a341a183cccd024e1aac37686710d061a1426b815502920bf467d818b206e204c8e1854b060d1bb6666804d1a0a1bb47db5243800231aa8cbc4d70d05344e34f869b1a25251620b8ce8842f000412885e7042d0c0e33b8b92842f07a41c383830656000412885b702d21ab4355859b0a4e14ac271838707060cac6668d05042e0c0c1858c94842f19dc4a241698d56490a000c2370482085c000919702d20e1c1c1832b0a4e14ac26d8686995732ac66c4169a6ae0e1c1c1832b19b2333464b8687098a05a4647869b096e340a8cbd363042d345668a8ce70d36348268ac69526a132ae34d8d02994b32ac20c8ca88e574d4c395440187b23292000c2170002090411b9197080233ec20c8cf8880308dc1208001042e100468a840b0b860df423081baa32f100468a84b5232d345602b837d07060e1c384935b0336135c9ac832d07c23ddc66c8ccd1a0a323c653830326b910061c1838708020cb40ca8d15033605748cb935926b733e42078ce8a6b3149c1c180df039d465e205803d07120df41c385c3081212cc17a90c1041d34561c38383065a102c1c4837d0e12170c66c8ccd1a0a33ec181841919f2109423083e1194e33fc1428c7b07b209cc5a2472b9a2a3372384ccfb082633a2200d35719b233349ad85d91a020a4434382fd042a1cc43a082b907b2329a10bc24519f901b62368b908003091467e935f0f820904356800126ce172c64b80530e561c2410b84e119c2339c1449358800308dc9ab935f00024d9c03687c109c2085c14486ad26d101b61208cd926be1f040368d0480034d8c000823704824d7c8cb87cf0eee1f04356936708024d941489369a6b234029b2ccd906fa0e0c10a82fd07c2329c1ec9365031205ec67d8c8f09ae0652200c38907060aa42ec934f080233a29b3c23719994d965cc8087140d4d8e120935519b14d8632d85fb0d614d7e3e68241046e09148cb8cfca6bb0f640bd8a24a6b71aac34153598bb218c29a7c6ad0d5607a41f985c30b35465e8cb934f26ae3bac67453578b9633329aac6951a094d3e35686ab03d20fcc2e1859b0bb24d3c9a9c69f0d26339a9a7d34f19ba339c25993518d1a338a9a7c69b269e345634a8d14a69f12cc34a8d20a32f336468090450d361a7c6748d0322fb12cc67d4489888a16a48cb848889033da42228480856b45f415a41fb84e207ea9a6c051051e3eb26b0c2711ac14d2e8be82ba9f5b172c7d6525b8a960f047c986290e32496a99dc3b70a664cea9a4c1cd02094d1e1a0928ca68b153c1e481cca68704b47ca833b24d1195e98684a7003e008426080ff0b823e4432b5049805616a482441ff8b5e07fa816c057007640b2975cd491d6a105476a47d9816611aa201c4030fb145fe0268068a087112c018917f20853d8601b8f609a5b34f40b88d2c8efb4bac89044038efa100a8d7c53d235d07fe0ff84029ec33d84201534189ee) (q (ReplayFast.packedGroup 6 0x3512390c3f325d51bde6a183f31d7a104475546f5879e073a240ce23194e1bd424e8ca70902160c1f9842f085a122683e90688903160c016855507e6120437a842d0c7e18e47148e111c6a37ac01b84888deb00b41fa83f70a5e15344c0859f0d2b19dc71044818b0600b41f98e151c123794240846d1c2e1a548f58e190d263ef47fb88728d2b16bc31f8e1b04e211147b485f11ecd12062aa897d09020fd41f983f70a5e15ac2a6842d0b3e269431f856d8cee3b82016cca71c461bd41fa83f70ada1c8434a86ed005915b61fa83f70ada14ba37ac3f31c111bb670a86451c451a562068e168c0f0fcc704840f1c310c6e18d83f30c0d195e20b8d408c0f34fc2068d408637105418d45c3900242c22e0c083085d16b61f991748b3f16342cb86828b0715ac79a457b876e0f6a22fc4491c1d108e23d84f7010620ea1ffc83b08f6210218dc3f308363aa218bc31b062d0ca63ae857b0c0d0b5e02c87da84fb0e7c84e422b873e472a105d0bd255d07e6223845e81e316b416c83d9269607e2048c42300590016041805901b600140788091033241cc0828e17000a024482a81990106016406d9073020a38643498e20812303c400281190106016406d803901c206a41948091020a082c7128e2b0d2e37f2048c1eb1e66456c048822b079e49b2105c08301e204640d4800500b207ac01c80e1020a299c10580a7004604ec09e8aff24822c4a105c7cd041315c42918107a0ce12f2078c1190106036c01c8106800b046404180db0072038400280f1020f066c051827c81e301640789055033241cc6e9802d09be0ffc75e8ec7098e29aa078c6ed0351022e2d581fa800b020c01c80051fe60664194808b08323a1434a8ed281173b2c74386971db5001610481190106059402c80db007241cc1058583034609f404581e31b7a38646eb8d991d0e00cc16b80f1009e070408388570009160e10582090232020c06d80e10352415401684231d96160c20687611d59160e26f805901b641cc0f5803901c23b5c7658dd71db609c42638a7f014a440c32484a710f5082e02c80db20e6082408c80830072038420784190416160c755802d0ec216fc2118ecd081209c405a8a5c8b07016483981e3034609f4259808b1c12364c6e88db71d020704078804f00663e7442b87f48417082408c808300b207ac06d80390b06167c0d1827d014e1024207820a84fb01640f58023094e09f443d837f070a0b2c156822a8b3f130c20480a71e8e12fa2c1c4190b0606a482a8ed10d1a3b4a2c1c0590afe08bc144923705fa05940d185831b6637346c88dfb1d1a000c39291388b071a6c6ed8e1f1b7e367400187251f39082e759869b1d01082608c808300b207ac06d803901c2160c32b859f081e08242e190730416170426185091c12364c6e881c120b5195e2c18119010600e40708e4d0cae3fcc0cc86ed86523a4a32bc083041201640f5803901c2082c2e084c303463a0c34d8ec48b07038475f808301b603842cf85830412170e01c80831fe601648ce80010232038426185c10542176c3244583823201640f580390416170c2e084c30346016401c81eb041615fc11785c30232160c32b420b8416083498691028caf01640f580db0cae096488182ad094e4bca32bc0590072082c7f2857f23ee488c91b45838072000402c85db054216042c19237045e0f2c08c81a909fe07ac32b91031fca1a0c7af459f804a13fc3ee442387fe108c20c8dd703823662211cdd50382365a1ffcdd30382365217ac4f322a900b670b8e1508323862000c2f519fe00040168d83233a1fda17dcd110d3e337a17ac001005a26c42fd838906fa0a140168001016226c2104c9b1016a3dca050c4f703b24cea01ac5cb0fa500b601a80630b3e11dc17a802d000233a40508431041233fc8ce8c7b088e2c3a104cce90142167c23b803500c610c417a802d000207962228b0e814300d4674802b0b3e00b40508cff0b5211141ff87790ea20794133900b05f634020f2cce90b3e028467f8445006a00ac01685a907fe1dd43e085b707da000435686ab03d2082437a800f0b3617542eb81e51a0a33346818fb705d6336201ac59f08ee0bd401686ad07121aac1be81e9006a16dc6748c6b20d2028467f8285088a0bec68087d101b6121217dc6391a0d028631f8d06806b31ac2cf8ce919fa028467f802d00020bec63d8423199a00d406d8c84890b11b464244238002167c6748cfd014233fc222847705ea0df41c1842319b21bb465342fb8b46410c17d8c8f1a02121464240a199d2167c23b82f5005a00048ce8c3d18f6099c01884471af21de43bb86f70f9e02846428c8f090a41146804c8fa6ae0ff2376c3e107b22c222e2c1a30111167e2cf8cf90dda33f20f2c5c50ba617542eb8d011a0a33342f8865103ca1b5a378ccd907060e1c2ea85d71a0a1964666459f8b3e33e43788d008b3f33e4647859f005a33a48218c7b208a1f3c3bb80e1209231aa647cc8f19fd108e82a83eb0845325e3468d02991f190c6834c3d8d5a1aa498149458bb618c23e8cc3d132217942cd47cd961e2c5423d8b108f7b016419080df24da479a10cc37d070608623bfc32b1cb11cd629584c086471aac2ee83228cb30cb47d14425808e3e2a103c0dd037500b6016840b084a3dcc1038c6b206e33a2212c0010712) (ReplayFast.packedGroup 6 0x21640e9834511160edc6df85370aa226d44d4933d129a0f343e981bb06f6265c85886c71216034c7bf499790b226fc4028f1903e236744cd47d391d626fc2c985850042005c007801d013202cc4cb861d0a6a10e43e981f10fe61fec400878721621b1c229890b08da034c6cd4dbfa0fa23ac79a8383039e034c158890a90b30eb43fa88b711323c1442c49878c7e1afa42cc987005e0bbc426850f03a6154444542ef90b2300c42c82ef221a12dc0178987113222da177c8590fea14dc36689711bb60bbc3b388011bbe448433c894d069e22da177c8590fea376c3668971076e36fc92b83ad0b2616342c2859707b60e448f980b10c2e0bbc35f4ddf876e14dc4009121224e19e44da894d0aa20b144d4888b20ee170c1e5890a9bb721643668971076e14dc6df884d125e0e3c41192a1136a26a43b385510b863c54400888b12161b1c0e181c5025a187c05e894d21be0f2c1b492909b7f3c1c42c431b892a0c6a42cc85912e226fc6558021002e003c00e8d9d132e14d46d88db39ea624ba6d8c3470cc20e4c7ac90d50ffe0db48ef4d9d87ea0fcc24a84678166119a42cc8b71ea6216449789bf0b1a16142cb83530d0a19bc71e894c90b33d4c497839f07c20f1442c833d129935de8f18d769af302cc3fb4d6d9e9a3c7a6b2cf3122e5344e1d6866e99c70d641f44cdf816606f2655c10107ee0fcc26085850b2e3d4c6554823876e208a655cc030cdd323e1d681bc85cf0d341734c3d92e213946018bdd137e266c29a8c3d129a0d047a9892f0cc219e499b4c3d98063d4c4b889bf0b0a165c497866f068e19847468357116d226624d85ac910b19dc7c6485985a616142cb89bf0cde19847024823871e4a7c95047f58d523cd23e9c9bf0c0223aa3e6c47b22a91d766838f348def3bc42ae45c188f625922cfc3f30936170218dc3f507e6454a15ac2b5092e0c6c2f68fbd10b20ad424b85771f7a15c42a6859f09020ad41f98497085e1b4418d85ed0042005c041815b03f61bdc4188677025e13c46ef46f783a6205a15ac02f05690836122820c863700bc18d82b58902127415a431b87e6125c21642b59f7a0412159c2bf25890a862a684da813b0eec95e404b8096213427789b48097139c27a8846806313cc27c884c805f0c6c017840b0b0a16342f7823f048a027431d86410c8a012c0188e5b1dc63b9473982710fa20a4415a404b813a00bc1f986451d6900be017831b009600c404e83f31d5a33a4205858d0b0a005c00780df01c2364c6b282b301121bdc725820d054239a414788a32142226237bc3f30b1a005c80c826f11461c9444a87c1073a3e7c1ef90031cd10ace1f980e11aca3ab41598e4b203209bc9a542b387e63ab4120869f0fe900be04e803100960c6c2058585002e003c20982b30112037c0708e191b3235b437b8e6f051e00bc72882411d0e062441888231e9649e4107402f84de0ad401746f79ada386411d82371d0e39440c4826f106220741ce83e1070209fa159c04b082633f404e8031063616342c28017001e0acc72880df01023664451820d05424284737828f11310ace02584130dee0274018831b056639bc2c6801701c202046b688a3045e09bc7a588948def0c6c0ce88568567012c209809d00620c6c37b87290e82038406f8d6d1b3209bc15946f78096104c04e831b005e03846b6409d809602743e98413081a3afa04ec03100960c6c04e840d0dee091c0408e831c2a062441883e90da213cc426409d881616342c285ef063602041f9831b048e3a047548031009638242ad8189109a1f84418403180620c6c2058585002e003c1f987cd0eba022407080df195635946c98e810df21f6c6e88db7013a323c725475d87e600c461e8ead0f9a0c6c4428e81048208ec7258e690b96037c0708d930eba3592442c3f300622212655c3f3110930f601883f3187a2c3a3e6c3f30062102c18d804b0fa61f34587ce81110b0f6470447cd8b1a16143e640318096104c206888507b200c2442c6ed1c3100c6025840d08260c6c205858d0b0a00c475f8e830f9b091c2f740318636038406f804b082622142058b0f187a35b46cc8031011a32ac12087cd1ca132ae6b68585002e003c04486f90fb6375c6de809d1ca2323e88e820c987b0c6c1238c8e961f104c3228e86910b30f40258885161e323e205831b002e1f6c2c683f31fe2130a61ec04b06362c3c1238884961f3a441ec8e22910b0fcc75a84131db9215e1f983f709791fd61f98e8708263a023e9c3f31d5a106475447d184e2467a0fdc84712d6074c442404b80960c6c1f98eab03f639b411b823f1c9e3b2c01b87d083f70fcc755804b06361f4c72781fb1d0a091c765840f0b963af406f80e11b2e35ac3aec7dd0eb907ee3e9804b066e393c108824b07e63aac2d780371daa18e431f8ecf1d9a0a44138918b03f51f7679190188fa70fcc755804b06360914765840f1d7a090474280df1c2e362c6cb404b801e1f4c00b85850636102c02580888fa7102c2c685850fa617bc76547d39c9e0fcc755803706361f462078ebd01c2037c6b58d97011a09bc6d890188f9b09bc6d8802e8ef309bc6b946f7881616342c285ee86370fcc37b831b0e4219149754721a60a107c20a8eac8def0c6c39086451a860fcc3bc431b86361bda0ffc03703fd1de669f87758826))))) (q (q (q (ReplayFast.packedGroup 6 0x164c2c6801705de00b43688e10805b0a7c0c881fb1e6a00041c4837d005a187c168863502860a048b0886d11a2257c78f839b9e9a07c2168c1fb0eb906460a18191002e0bbc0fd8f35005a1abc30f85930b0a0edc16881d3093a41f4233857510be187443c8e9b0c7218043f988b71a2e346c400868d0d850b4600b848105dd06460c8861f10263c7c4028f19005a064400b82ef093a41f4233881d03e220ea0fdc01705de0ad42c685970a9a15ac0fd86830cee3ba20fdc01705de153c2a6819103f6120214fc017093a0bba016c01705de0ad4016829f0a0e262a14fc01705de0a7c15a402d802e0bbc15a802d053f0eb436581b9096e1aea016c191002e0bbc4bb8853005a074c0a188908323005c1778509056906361c1837d07cd050e00b82ef0b261634848863080973cd41be8389000209fa010c0d901d5005e0c8818d1b3a155430f82d111d6005c7138021079e37f41cd85511c6a012c4c0402185324c3c7bd83c310d9005e2c9858d0c62367416888eb0322063429e81430c3e16141e3827d0c7218d4212802101a6005a010c8eb07e636fc2ae8e2b053d005e1cf8fb5078e14f40108017039240a40af832510b23c442ae87b310021ebc45842d18322367442682d110620a9427b839b831a14f46ce839b0ab90b4642687f5031a367430f853d076e1b1c405878905a220ec298930f0aba0a642a8885885a307649a042a591d6213449c429f8ac6157408284e5005d06460c681431b3a187c2c9858d0c62064405e80d3053e0a942cf8e1505a22264040896b02090b462c6859711463d5c1cf835505a21a1444f838b0cf2343a2cfc53d076e1b1c40587190b3e4c3c8cd853110f1167e1db83d31956075c859887e832341c41f9849f1b3a16342c98631028603a407592d30322020c0c6853d0aaa154c05887f50b3e32a479a459f820a00bc27281a31eae22520c8c017079e456c8a681c924da06547f7418d828636742c9858d0b3e18c44be80d310e606346ce83ff03b217042c685930286167c31880d301d6018c00b80210c3e36741e7897d084640ec0e4815f024e22642c2859707e60fdc9408f0d0cde13040808f57066e22c43d78677100e1c2c37381910d46214c3308828831b36740a1859f0c3e16342c98631079e034c4be8423207614f42c28021002e165c1f983f7039203ac093815f00c626542e092811e1a23ac33785610f661edc400870b09821ebc080818d108d26561db8f870a6246b44ca459f9ca211ec43f8ddb1ca211fc082861f1e3e07544028f191336142c2cf499b8532213483e899b10a539466ed8d9d10f232ac0ea912f1075376e6ce8ddb12fb39444c8847f12f9394623d847d12f5376e0a18d9d0aaa187c1f984231c7e0f0c7c38ddb0aa613f421686391da938fe43f847b10f1108e1f984e5085e167c21184f7108138d6272859f10b138ae272842c937f12dc178496b937e18e476441439ea6050a1cdc61f0f6620043c586c7076e257c4b2843908dd0b9e1cd82e68287187c6ce8477028618f471f86371ca23dec1d78f6c828738fc6ce863d0c6e394423b861f1c6a38ac72c853d1ef6158c1e187b310da20043d7814312d5396630f8d9d08ee18f431b8e3f261e394613b88ea9c6b38fc31b863d08ee367427b85650f6a3c6472882771c6939464af89170a623d6413b89769c7f18dc31e84771b3a187c71f8e511c5609dc72c4e2b9c5620c272cc1d909ee257c4bb853d20fa45544684e51873e18f42c9858d213a18c271fc6370c7a09dc2c285970cde38f61f983f70232130271ac1d908ee367430f88eb261d38ae41d85310a7a0edc3638e2b04ee214a715c829072e20144058f190f121ad42ae865b09ca4a0a713c5930b1a18c2708c27d0c61383e13880f09c17168c01b8e3e9c0b02f485b46f581a61bd26fec0d3039d30f69688f1e917b034c93648a9888e11146ab446787ea0fcc2334895987a14cc2ae87b51e3232ac74d915503ae23421efc8951152455445e42d18042165c1ef8f4905a110961d480b1036a03b41418f57048210926f5d10d096e300a6aace0b1aaa389a6efc0010501376e79a86a911d536fe3d987b510023c6478f8e9a9b6700041c4837d050126064c088368c0f181c70a42999b660a644184db383b24b6a4c0c4eb130132ae4af81d710f130f644881d712ed26fe1f989b59d52195c75f49a98f0e1ee24cdc1f11039265e25b8e3292e33d64491445788ae0f6a4a6c47b0ac5222e24d8873810603aa17ac88b10e621e442f82f5112124e6299853112ee0c6c4af492f8aba247685587b492171ecc2b248fd8c2a09da475c5330a622682445c53b0a7e21fa2e0c5c112bd216627b84e9108d2136366910d0cb609dc30b8c0304fa04043eb83e9063a0ebc1e283370f2612dc017884d11ae23f449c891d10e60e5412b82bf035e415a426c8990b3e0d92177c2ef12e244bc177897110b226fc7a9892f109a1fe47ac85351d3e266a426c859137e0bbc4b88f53125e0e5c42683490cc20e7c655874d05c60afc4a683c5111522de2c285971ea619ba42cc85905de1b344b8488b87c20d4c45b4859909a0bbc4b8839f0b1a008400b8597063a0f9c44583c50d0a25340ac8679025a37820a1c551028645749844857816203a23e9c0b11e850bbe6d983d305de213408c8c3d10ad0bbe177907d11d6) (ReplayFast.packedGroup 6 0x168e683859719d2103c2d685a30c6a31c22d1c00118ca168c2c245ad9a0e165c674840f0b4600042d6863519863ff482245ad8b5a341a2e4c105194d16b620785a30c6a34042c2c585208900d601480348b2f15e400083890a5a0df4354828108ca165c6758cbb19de33c40f185ab04e217bc5b38b5f11aa2b9c2fe844918f216b41268c69064600a467a87bb0b9219cc37145ad847616b22f7d35b19dd16b606d8ccb269a320a2cbc5790b2e14b4232800107120df414085ef0b5a17242e5935b0c0e11145af8271198e0c8c65b46079a1e0c8c66745ef8af233f22d6d35b0b5200040638e4d088a1fbc2f140c78b5200dc13880c68b2f00046848cc11a2e16bc20785970b92172c770832319a516762d785979dd616162c287ce8af3003c68380010d5a0e24355837d0a4e0e0c2cb81eb0bae08f4777859b0c7e3fc42da86390c8a0a042d68579269232bc0008c9f04e22b9a2bccce9001e1aac35681eb0b36167419185791a12343468786511a16000472681e307da17c42e686d70e4a1f422bcc41100ba31ac1be87db0af117061398c768b5b165c11e8d07071218e41c182ad22ee016432280ea8b3f299c57882ef1621165e6838ccd0b26091c31f8001197a33fc1388639064d164e6668001197a0e241be83830c7218fc1548d01050233fc148827115bd16163bb87e28b071aac1c18387065a0cac2ea919689ab0004355837d0d520e1c4df928489030e0c1c386710cb103e607c90071e6d111e7de84d5039910ae1c2837b05e102be137918c814f003c05380ae87ff003c0558f8e87ef0fd44f0834713b90fd61a4834b15ed0fce00785bd23050c6e18d83f31ae211146b343f38892112c75b431b9dda35cc2238eb885df42c47898f92856b0e3c9994299866e4b0a0fdc0d322b5003e7a9800f0b0a165c7828d131c79064606983cf1edd06361c7834507b5012e1c89172806311b47c3402f879e4232016c83305263e1a00bc5510de9003e025800f002e0bbc0168959106e076427b834b26760edc4c5831b12f614c48df87bf0ee20f6c1c890d111ad00b600b82ef009600bc018850f005a00bc0078d9d20fa37ac6838f3512fa14dc2a888951c4500b60258017005e143c177800f07ea0fdc369831b12fa4bdc1d68c030aa212dc14c86bf0dda190c30340178096005c36582b50ad6127483e8d9d0b060e0c1be84810376063401680db039e06420c6c5930b0a18742cf8cfe805b0fcc0c64017802e127415a85930b0a41f46ce8deb0059012e2d681fb056a10ac24c80170c9a126415a858307061204025831f032306442f7404b8d960ad42b5842b0932005c2c9858507ea0fcc06d864900963dac30e41fb8b5a17041ff800f0da6126c0428f5d01b607ec45543ff8b82003c17786d30636126c2d6808507fe3d4c1b486e51d05170617785ad010a388c007881703b2228a2d6c5ad0d1a0bbc3ae87f5093622646ce83ff0f5e3a621ffc00f07fe07642e047f58d1a003c1f986d309360eb46018431085e12dc4c347af801e228c1a588168ebb388c2d6868d1bf61b9400783f30da6126c218863f24f91b96372800f06960d2448b46e5801e20c41a388288d1b141c15a45ef801e259442081d310fd16b600788990b1b3d4c1b4456d8a9e15d2007d07d001d00761e2801c8ad30f1c7aa44679dfa0a4473e4425816209fa17ac6f72221050e27b855c803b0d347af400f803a3d8c04c8f531d3e1614426814305de23ac2338f350a6e44bc23b8597093619bc94184e50a1e15742a887b505ea3c642b4800f12e22682007c55d0f6a1e140078585041e109447789af217209c46f244258aba1ed478c9155084915a60ea899b107510967ac88c688473d6427490c687bf1b9435b401d9d3e0072152c4f70ac100760a182ef003a25f41ef8ec10b26161415243df8ad217ec00e814305de005c2c685850c961b3447585ef0b3e00bc27283df11de14f42ae87b30f6a200478c90951eb2232c72a88c687bf050c17785fb002e192c366801d0b3e00bc27285850b1a17bc47583df134214f42ae87b30f6a200478c90951eb224f472a892287bf161400e858d0bf6005c32585ef0c021b340a182ef0b3e00bc27288eb0a7a15743d988012222254c15ec3531e59007642685ad0ad222dc00e842b2505007600e814305de0fcc21784e50a7a0f7a00ec0170b26161400e864b054b213430e401d82860bbc2b4863f0d9a108c21580eb07a60a942338593003a0e7c45b868d0792034c7ab8265066e0e2c15e84fd02860bbc2c6859707e60fdc3418f53098204043ae847b084a15b44d2475d93422a6c491468d817a050c17783d3054a139471f92ff03aa142c1ff4569802e164c2c2864d0c921b3430e4423909a164c2c2861d07e610bc216906902860bbc2118ecd084a11ec46d82711c9d119e233856901ba3d8a2cfc97b11ae18044c545698d5215a42c985850c3a33fc0008cbd190a005c680838907060ab41388293118515a624a84679b3a050c17785930d52161430e8cff084a119c46d82710002149c1fa83f720b9121600082711c99119e23d8cf8884b26bc4c8860111c1050e368814285a30e246ef429f883a34fa0fdc0171c2a35ec2368e1c8323005c680848519f1063667c8c6b082233a20a1c2b5002e164c2c2884d031a3cd42b4907d08ce00b630e864a802f)) (q (ReplayFast.packedGroup 6 0x2442ef824b1a0e0794029902d07060df41f0819f02d20f6410b416980020e1c1be82f107061aa42958afd15ee0cb40b482d0833f0df40008387000a0bc41c183e101220b640cf8af685b30d0410bccdd0832104c1928cdb007e12542fe405387060df41f080010bbe092c29383870656073410b82d905b633746648c950832014c66d80e10c7a190c2c2904119c10b6e1ec82db0bde0c0464d841919310b6e000838906fa190c140832315c90b662938afd14c6075c61f8b04842f0e0c1c3832b0002177c125838906fa32946498ca119460384321830104fe161457141e58706001400080910bbe092c293838703ca40b4195934915fe324c650830119450796002800106fa0e1c1788af9033f0b4435586a90a5619bc2df84bc82d33f5c25e409199fa001468380010d5a0e2429686ab06fa1aa4048819f250a05a4322863f05020b6c10b82dd05a212d423281e51c9a336c16c8d0c83cb0794179841119ae0b6467942f38d522c5c573866104e2346a0f2c0011976330420881e485bb00041c4837d05022b842ce8cfe85b7003c96b9248842f00046338c650b2e461c63941699a0e001429586a90d56067c94281690b6a12ea0b4c00f0d5a1aac0b4419f801e000435686ab06fa0e1c17992fb09aa05a60b4859b0c8a085c2f386f082d3163c98d409199fa0014683800106fa0e0c1c383e101220bcc26a82da8123003c683800519fa05a41c1837d07c21ab429686ab0d52024402b82dd0c8a1b4c31f832708ca067c26b859b0bd6100226bc37d00ae179c200d03d03710c9e007819b00ae1ab435585b51f12403c2f384fb0b064b2c2cd43258802335a048cd07000a0e0c1be83e105b6003c2938383039a1aa43558d07250a00140b4837d07c21ab43698091064a16d48078f1b0a12160c2c985e70b362444412892710c6244c0e99240864b341c00280910d521aac942873486170cfc93d409182d212d4048800f0c7e191429684650d561ab40cf830b0b36179c2c9430b8bd6164a0cfc00107120df41408919123e23144928479090905a61c1837d07c20e2435586a905a64a1416882dd0122191436985830c7205a415482d1033e02442c1832500020df40dd84fb01b600941938c951992339c18585c706050c9e16c8cb3193a335469083d900a617442e38faa864b015c07a905902bd0b761c1837d07c20b6e29386890c8a15c2168c00105a232e466282db19150b4664882d905ba3232048c059047e40f2036c0f507fe06ea002c57919fa0014683806d0122018c31e8ccd09c60c9a0d1c41f19f50246683800501220b44036857f18d6341431e84e3194e33341c48527070614ac1548d0105222b7c192868709ae27bc0cc81a309b5135e6538527070613e467d856f09ae2cc40e681d514e10c962938383064a0d4c1ab81cd164e27bc0e98a708aff341c00282d100da4d5c00083890706333465e85a509c618f432182a91a0233fc2f88291118219e4339873689c7000465e82710c8633fa168c37d0c860b42191c0e10b0902460028c6b0a4e0e0c65380df235101b600285791a0e02446358d07000a15e4048832300da03be0078ca70706149c9a4805f235207ac1be91ca80db107c0368cfb1a0a12cc64b4091801e0e1c11d82d70a56167c07f805901c215fc19181eb071214b4293838301be03bc01180770b463ec427180910e1215bc28740918a4e0e0c8d480908b4718f4156459f80b208ec1c483830642066437c917b117a479a2bfc00f04760b5c02c81eb071214b41c183870a5600fc3de80ef1fb50ff611d85c483f34b943b441d1a6b633f2002c1f9000a1d848b540918002327c6588cad1fea31d2002c00f03f2168c01f85790a5a02440e883fd0b3e08ec16b80890346001423485fc87fb149c1c181cf001e00fc1fe86ad0a5a1aac293838301a6036c06584690b0a073420488d316522d840a8857f10de18a45a3863116c61a2c33e8d1e8b3f02440fc85c107fa0e241c181050b3e0aa4153861f017a181c85b8a788b3f07e42d185c101220ff42cf8c85199a0a3c594860784e233fa2cfc1050a5a036c234858516be32bc654844918e9074604885a30712149c1c1805900ae01549a481d1054e01c42cf40918af207e42d180910b82016466683890706015415383fd00e219643038adf051e321232cc06f00e20e2402c838300aa0a9c02b80010d5a0df41c384b30c9218c42ec8335096a0be41b240918af207e42d18091047619241be81bb070600fc356838901b60a9c318857f2001181e24282710de63442048c03f0a5a149c1c183870a561be43ed808901fe068c96485fd08d2029c06d809110a917f629590668bdf333c20c8cd08b8f14b4293852b051e321a2e0c0010a5a149c295905c8b5b036c2c245a383f20ff42bc80010b4632f40008cfd00d62b9c12685ad0f9e1cb43dd802918d516b68318675064634122d1c0010b461d8465e826f18f5168e67f80010b3b09c465e4597800231941388c6e890b12146844585800216142e08cc08b0b09c41378c7c87fb00041c4837d04fe1d8416841f98af233f42cb8d07000207e47268ceb0b5e18d4685935b0b0907e62cb8d0719d2168c31a840f07fa07e429383830b5a32c21fec59d0b8e103c00083fd18ee00042938383193e16b606d91a88b3b171c207859c83f3000466181f918fd) (ReplayFast.packedGroup 6 0xebc3728709211e1c1a384c189078a0ebc1ee860d0e0f2274379c2bf2576224a376c8ed259e253a372c1af0dca4b3c37646f18a9606241e283af100a1bc448886790d9218a449246f183120f141d786f10de61c1c898894e8e0f1d54402854b0cf21b24919862910791bce0c483c50de620142a58189075e424a379c94f0d9e423c44e46f1a25e1d5440286e52572444442446ed91ce075440c46e59292075441546e384e21ada36ac2930522363a242c4850cb61b348864485831217242428e9f25e912161e483c5078e12122d1c66110c514b62cc858f0d0a14b2242ce9f0b32163c34284850a5b14ac3008ee10cc219e4488452b8cc2247a242c931111a253c4868395035e152c0d0c2571ae906262d186a906fa14b47a986d50dc60f8400281890dda0684246899d0936121423d89aa83433d4c2d186a90dda24c42c385990cde1b541be83e70dca00141f083370a5a14ac97a86431f2e118c26084bb0b8a068427e8353109e26dc99e894e8ddb168c7a985870b321aa433786d506fa0f9c37186e50cc20f840c4853307320014296852b0a7a1bc497a86430dda3e5a378c6610732001429686f10c02247c246c48d23c91bc633086a90d6e1fcc40085c5212a0d4c48846ed83d607b42fd92f50c6a1adc23182a90fe612ec478880109fa48fc49346e5800a102c35481eb03d2331466a826f04e2320468d92f50c7e110c2318d1919e6172c70541898b0e1664354866f0b1e062445983530d0a252433c8d208dc7168c00285270d351b567a985870b32168c354866f0b92348c3688f530b461aa444988ed000a231447385330a7a17b47ac92a70fe60d4c400909511911a6e24c8fe28d1b09c4731468b81a60a9a344ce4504de358a335c1eb03d246820c4c92b0cc226ea0b0c16102fa061c0c48d2682c3058469e817b1a5505860b081791b69199e0c2816d1b9d19660f58015003e07bc0ad925f02bd183604092d68c173cc40c644b38a8a04bc25946079a5236e42088db68bfb17f419d8339105917f6412833f122517d614886c88b5b1aa42d645ef8b1e07ac2cc931e8b93231433088ec8b8f2094330884e8b8b226c33088b88b8309cc1378de88b5b0eb47a245a3873e3d122d0c1410d060cd2188c2bf06210fce1e58259055a0ea41c582cb059a07941f9459f84363a522cec133067a19ec1dd8f268b3746440e1422984520aaa2cbc12f09d614522c9c3cf01a607222c2cf171f25160e1a591728aff13ac2b045798732180407844e3873e06ec27181b88acf073c92682d88abf14440e244e3a68a0e1c84d44e18e7242e21f9c25907e5136e12c8f6f07e70a9c7a183f304fd135e0c9870d07b513562a7831f001e0732259c1d3076a49a40e144819e2a3e4a200c3b723610f7e3308347266d09ee24c857684f30c848f3407f84f209ec1c5407580fe01d40114387811e010400742ff839e079e1bb81ba826f153c1d681b9037645a418f81cd011e003a079c0f305fe079c3838136870711ac7ef8e4c865714fc388855e864f17d4192c0930881003e0078f1c8457003c1154323801e47e2180c00f24250bee00792f885e7003c8f842dd801e48120a8c00f02a10b6e0078f3281ab003c06a42d9801e472a168c00f0c190a1e00791a4849f003c437411d801e047210fc00f0cd508660078566842f003c305420d801e199a105c00f1ee10796007910283a3003c88741a3801e0a1a0cfc00f10f505fe007905282d3003c7dc40ef801e3eca063c00f1f210246007859a8047003c011406d9d9e11b46cb406b9c2e1a7c70c4035807a0832002cd07000a024401a80c700da1684000838706fa01ac2ef81d109660e0c12583e11f121a241958d1520b21a1a036c0c70122177c0028001049603bc0368005018e149c1c183871942328c0e7816914ce202c1e1854b0e32070c093877e82d3001406380ef00da149c1c18ca11946073c24091c314cd03be03680050122031c01a84e50bbe000435480ef049e2c5c0b48b150a6632846318c9f194601342d2848126523eb20b4c0050122031c2ef800101de093c05e806d006a0e0c6508c63194612047fb8cb514ce082c4f1869b02fe32cc25b8c8881e314cc29e83de81df001404880c7006a177c00083890d560df4354838700aa092c81e82f115f20b4433785b9050216b4573406d818e02442ef80050002092c452852707060414926934906fa01b40dc40c781de031c6838005012200d41be838302d213842ef81d109660004653819f01b631ec66c8cbd1a0609bc078419f833e19243b080e8833f1ab44a24169812201ac68380350ade001410c40c79a0e0014048803506fa0e0c063816909c201aa0b4c0c70122177c002800104a6341c01a837d07060f843448b070a12278c1a58cd8818f341c002803501220df41c185a1018e0f8434490910b91031e00785df03a200fc02c81eb0d5a1aac1be838307c21a2406382a30c9216ec2cd8509043e0222063cca70706177c0e884b307120ab431a800119b232f46818e0f19fd014e2e187f2806b00d404880050d56149c29587cb0e5500d60488053006a068c63540358122001400080530d52341c1be83870e561b5401a84b905e23f5a01ac001018e1a7c6368cbf19a2169401a40c78002337465c8c671992335c2e5804d0f8a031c670863505f5014e65380050002))) (q (q (ReplayFast.packedGroup 6 0x12747f04899a0fa224c45082b106be225a44ac88703122262443c1ed03d20624450835f084a221a0c4c72d0311221e44982b1112d16862c781eb0b3207bc1e690e10b41212644a8849110d228e46689730c02256a424c89125ce074c424489f9152354a44cc8a110aa075c4594895a5ce4c8a448c86925ce25b222fcd551152117a43fc9bb03ae2232439c8011e2a152c43981c290f719e47104879a14e44223e2c3a50f8921d678a880124fe21ce87c91c290df128c27d84dc823f0e9408f486d87260c2a2f9c64d0be6193a433c5011fd91a9633b912709e21a92128c251007a092a431c2cb2281217e3e08fdc90b702f40754859811609c48c544518c021142429c5330cc21fa47ac484f875a1afa0f3c1e703912136005800702bd0fce01e8e5681df0f2c8b78259054e089407783f2901f203c8b946139b0611aa077c3cb04b20a9c7b786ab0d5a36cc30980ee89b70f2c12c82a7044a1aa41d584db252a079226dc3ab0d520f2c12c8e9709b5211e915868f2629210630a84950fb120f62a1932a907746ec86d407f800201fa41bc53d2245195e207865690670cec99e41378b5a04da16bc23b05ad16de2d98fd888bb152c996432788ba0c9a01ac5b7006920c619e928a9057075c971420583d60812414c3bb2465209623e881d89ea159240bc47d0ac9204e1e287d6901f4b0c3b347f5a2161eca3f7c4a709791f8e12c90be88af115c2b0448189021eca3bfc3ab0efd1f6e05a921c8dab1b546d1828f1cf51f2e27b80f087ab1cb41ea47c586ba047a396c1ed03d210961d4842487ab0f54449466b8e5a45ca1ebc1eb03da0aa4153861f1c090f560c488cd0f9619ac3e288bf07aa20640e981d910b617f42a7849d1f7a15d427286cb20b2238c33b923f100e1b9c7a985c90d450f560c488cd0cd60f541eb87c5117e18341ab835d118a07ac46482bf0b2a163c2cc88dd0d0a18c433c90b10c52347473c880d05161d8a3e2c66b0f96062446687c511920d7c42d81d703a6239c40c8f2b118a0afc24e92d3229e02f487588e28f8b1f141af885a8f8b062446681d310320d5c306466b8f9607ac0f687c51c0e4a9c6f7860d0c72380c14888bf06be0aa41e5866a8f8b1f2c0c488cd03da1f14464834f06b61f6c83a835f017a216c46e83b522e615248fe47db8f8a23241a788c5031223341ad87cb117e0ecc1ed87671e2a200441188e322ba216c3e7d1c523351f163e2818905fa0d8c3e788bf05fa16542c781eb0b321a1433c8df5052218c471c47cf85fa163c00681ed002a166400d866b0d0a19e41e78cb505e51f160c488cd06ae0d74464835b118a062446693470ece200478a82bf07621f2c3e288bf06e319e41b847c583d60d7c3e247cb866e1f2c30688188f970d2c0c488cc8f8b1a2c42d47bda1a206223ddd12b1e0a0d8a3d7c339057e49723bfc617260d0bb617683628eef0d0444e475d8c6e0aaa39dd1130ecd167e1a7859e8e73124c865411f83de07a408f47378a120bc239ac1d324011cb63b38f1510021a2a178c49d1f79047e08f82f08e5714cc0eb872587260d1c6b28f588e2f3d9499845c18b82355c388c27304e23542386c3db0ed61b9c0f581e909ee135c95a86a68e1321a447b82ef12c11bc629f8f948ddb14cc91546eb89ee457a345d19b24e63c7a335c8191192463c42d45fd91ce0ac448345f59e32450a259c53f09ee1216299856087bb13c4259435f83d607b41e7868a86b70e3c1c888c4834317f44888935068a20aa0c4c59903120f142c7868507ba06841e383c9075e07ac00a801f06be0d641ad815910aa152c44b88150cf204b46e5828f05221baa1afc1e903120ddc0d081ef06bd0f760d08189078a0ddc0f781e9113a0d641afc12505e106860c483c507ba22741af818907ba0f1c1e4889710aa224c44d81af0a960e640d043dd83120f141e386ed11e6244446485f506be1abc24285870b3219bc37883dd254e1bc40f4863f0de60d24335882a8de7391c1388ea08de30e640f581e91cfe1a341488d6d0d651bb61af86af090a06241e383c50b1e161c2cc86850cde1bb4478833d0cf23a8c1ee8f008ddb161c2cc835f0d5e19bc24281890b320f142c7868503d619e4780846707ba18e495346e58a664c922fac35f090a06241e383c507920ebc42d886310ce218415f8257073219ac407833b0dca19e42fa46e58fe6147c74f887486bf12140c483c7078a0f241d786e510b62234431886710c2095c15f839510aa0d7c407833b0cf217d43a492268beb20043a9875b061e146c2fa435f86be4492372c48503120f1c37288bf121a1bb433588968ddb0f141e388f311e20afc1d7881f025a0cec37687550e2d1bb61e283c711e60cec15f83950e96489a372c189078a1b9437686f10de60bbc49f46f3803e0f1400a83c902b216642c78685075e1bcc4128679025a371a379c1af057e4aec95e88188de319ac3768189078a1bc444e466b810219aa378c189075e226c0d786f28ddb06241d7854b0dca1c4c0e283c70b2a163c0f586311be51b9637881af03120f1c1e283c9075e1b9438486ed0b32163c3428595002a006c36785730c620364386893f128218a406286771b411c360d782bf2576237438388e28e1324c448886cf0ae6249449387078c52031439d46e58dca24ac0ea912f10491b960d78189078a) (ReplayFast.packedGroup 6 0x1f3a233c3ef07e21d7a22fc5130a2201d633b84c880371014285811923ba006c83784a7094a068405480750bca10da223c62921510ffe1d487d287e70d041a1833d142d0f5e1c98f3b2455025e1278701012d0f5622f889e870f0424127435f8a9e05440e6435b8a6642b48884323876e0e4c99d853307b61a5c34e90a726290c6629e856281f303e429743018c523dea17dc84d0df10bce2638dcc85bb034c1554213851e01441094237846e0fca006c00d09b50b6e006838680eb003403a42d9801a1352168c00d0acd0a1e00684e2849f00341ff40a7801a029a007c00d001d08ae006822a843f00341914219801a0c0210bc00d05f5083600682dc82a300340a8420b801a0b6a06ac00d01a907be00682d883db003416841eb801a0a1a0f4c00d049d0476006811c83cb003410f41a3801a08620d0c00d042d0626006820c82ff00341054163801a079208fc00d0345031e006817e812300340634023801a0242010c00d0045007e0ea933e803712342949270801b0f5c010811f001a007a00ac53309e614ec23e892e801b15540c481e906be0d6c1ea858703d61664369800d0562243447d84f32676058c0ec87c5010219bc478824d0cc20682006c5550da600140f683d506be16542c78587001a00542cc801b12e623dc4aa84f303de16841e6915d05e618c44b0850f0cde157c77b41ef873214cc2c7859903d21a1449a91110cf220147328f190dc5007e0108189003e07b40f4842506be07ba00fc11f00420f5c24e8fbd0a1206240f681e9084a0d7c1ad800507aa1274396854f0b0e07ac0068015003e166400d83190fd606e40db8bdd0cde0ddc7ea80db22a209241268447066e177c295882d0d4a259a18cc18906320d6e0f581e904090c661af81ed03d210942ca858f0c620f5424e8fbd03d6166400d80050632110497483a520b212dc341852b12e623dc1ad855f08cd14ae2c785990d060ac448688f10a5619847734319893a3ef42a787c2840b17b43d8411f80420f5c0c4877f0b5a0eb460183af079a0f3c0808f07023e09dc3dd884f0d96196c25b81ef03120f54102870d0562058a102c58f0b321a14416893509ee19e41a18e9c823f0f5c78380210b5a0f3c1e681890b8a047c38492a683df17f44b6416391ee076440f411f8efe3d747838c03020216b41d7818903d607a431f8633221a196c176824901b61b5447b881f120e076438640878c8209da010c3d70042047c0b1860d0b0e0f5c010811f02c63c1c2cc87c50cde06240b2859503d607b40f48357010e1094040824d0342172489b861d0a5a21fc4b941a183d607a473f8e631a9e0f5401480670d1a3bfc3198efa810f0f5c010811f02c60d5c2c38f070b321f14043416383120c6424e85750a9a058c7a9913106c6168c1bb820482c7062418c849d0aea15340f78f5303423a4208fc02107ae06242c7858703d616640f481630496177c322863f023e0c6439686cb20fa17bc34286591ea619bc0d086bd0de619dc35285c71d451bce42181d311011af62c385990cde07a446689730abe1bca32cd059063117be82c81ef8b1e166434186590bdd047e0f581e90496191412481890b1e16640f78f07023e1b4c8a786830d7a0cc41968fcf200d1af62c38599010d058e1eb81890042161c2cc86bd1e0e0d741ab86d3010f19bc2c38015003e142489a8119241612fc26181630a46069c2b8808708c11af60c48319093a1af41bb83a506c64164102c58f0b321a0c10246bd83121af4384cf5306c51af60c483190d96168e18c85950b1e161c2cc907d093a4ba482c861d0d0608141e585a311460f54158886103a6207a2d1c58f0b321a0c770835b0a5719dc48082b111c50d6e33b89668633212444840218a560f5c01086bd075a07b43548f071ea606249538363063238842d683cb066e00840318c0302021cb43bf91310e120d6c38685a30d1e135a35ec3d71e0e300c08081890e5a3d743bf81eb048e44c406d86bd0c7e18cc8868d7d1bee38ec155865b00a237cc2e7870d1f551af689885ed1ea63c1c6018101075a1dfc0c481eb109e1af432d84b70c720aac3868913105a255447b896d069213d473340219ea63c1c601810103121cb41d685ad0efe07ac0f48249049a0d8c1e58021109e1af432d86cb0e1a1c22010c01500361904010470d8b461ef445f890707220d2c38645a3903e0ac440c452b9ea606242c785870b3219bc38888550a56168c2af8e21076e0e4c341920b0b8e470c406877123ad1c460f58973111a24c41c783472556152c33587671e7e243478a861f1be6466a295c1890b0e166433788550b46157c1db852a8abf1984489452b87aa0e6499c81e90ece1da478a8f1903e214ac05984950e2203a496080bd0abd21562ca858703d237b41ea826f04e2099c6ac8e370166187240ac67b1c411ef615883d48eef02f4875472d876e0f0c1e0886906be23da1ebc18911320f5a2e2c54f11490f5e39683d70f7a22821ebc8550b8a07ac40a83d50562225c33583d707961dda40ac1ed03d20e4421288928e5b22e442a872d03122282396c72d11260e4c2e282b1112e0f5c1bb83cb25d2227490888a68b8b163c2c381ed0b3207a444a81891142221c42a81d3102a3cac212889b11263c1c45c866f0b8a12748a788ad0d06442433b88051cc23c641388fa0914b)) (q (ReplayFast.packedGroup 6 0x15823cbc3f10a72132c3d2871b03aa49fa2c3c17f036d01d609b854307e2161c4de8797100e1e8403a47978a8619dc09b86c5076e0f044b7928112111b3e29280968d1b033c3864587826e3d4c49685870fca19dc40f45878a860fc42c342d1873e0f2416845878f3a01d2295c137111211ec43e448b92c611ec5ee895c88a314ac1b7868c8743159c4ba41378e5a122c1f681370f9e11444bf912f1ea621143dd892906920e844dc86612186250c1e288af06a63d5a1d0cf630d9e0e846f587611d75114609b84510f9e122c8978f530b0e205427683f10cee1e5c26483c30f3a204443287e5103f0d2489f4815820a21c490b88348b0f3d8c24583ed0b0e1b3c1d08deb0ec23aec70984ed0209161e4c4888f07861e5a228c287026f1cb4228848b07e2255c4b484ed0a8619dc264879d0fca161c4358f53122a20541d783bd026e24dc4ba90bd0cc220bc40cc3490d452056228872d12d2122c3cb89568b0f1cb422889690a860fc4245895709da161a3e9c80723851f3e39685430a960a1c44147c589263ef2295c3f107de150c295452d87e20fbc29645c79d3e267a269cf1f08da466a248c54d187d119e1f683ef0a6a43cc0f8446187e2119a228c45109a60d2c1a38f53104d11462e3845109160edc3cb87c50922264c905849f226a16fc23047c588a2453c36dd1371325134e2e3845109a620e424883b720b21e5c42244d38db6134c396c49d20b1134e269845113261cb40808bdc8e5b1144269899309220edc2e384f907264ba405983770f8a135c0e9872d0a9e0c7c926870c8f8b018c076479b97ba02cc85746db8f8a171c24886db0d960edc3cd46db8922171c2ba854d11fa1b6c4dc47c588a2122c1f6899f0d96300c13b907b1d691ef624990588e1b032c0bf8bdc8b8f122c22889790b8e04142a7870c8b8f122c22889790b8e1c3688284e50de613ec4bf45c78916153c2a6887112fe171c411870c8db713b437945c98a9a21ba281c13323aa1b6c2654451893a114428185c888a31ef4228849d0a0615c429b9059076e122c3e285350fa625fc422888313461eec0e987ce8fa70edc269868d0bca2042228c7bd08a11f3e23c8e2488a30edc89a8f750132114424e87c5891626243cdd05913721e5e276868c88a3122c1f6879710e22174228847910f91e5e29a848b07da0fc41f781af0a961e5c3cd87fd0f0e07c422788d508f2237a3dec50305e11eee27684f910891dfe85886290a8e42d2342c3f107de1a12386c8351e56246a281c4fb09ca1bcc28185090e1a074c396909120fa240c15888e48c170c9c07c452d8a961e62281c4e50a5a140c27d872d0e1a182c1e6877e8c17134c1db81371ea626e449485350c163d62371c2fd0dc51ec63438e208a071394281872d0a9e3c943bfc6871c421bcc33c89428e5b1bcc441452d8a96139428484fb0e1a14b41a58711226226e2388c1af07e20fbc29a85210b591c3637988448df317ec32d884e8a5b151429686db2639134e27886f28917196437c848b111e134c1db8499091641f4433885d1106449c379880509e23c6440881f1226e21da37cc5c509a60edc24c848b10ce438c44184e50d191bce1db868c8dc71a1c40a468d87e219dc893854321091a168588547213d119e233879f0995134e342848b0d1a0a1c44786cf09a51a36245868507da0fbc346907d1ec63a7c42e809910ee14d435ec1f10c021a463fd878708a91a361438685891621ac32cc4990a9e3f8a320c65b0d6e17ec8e945fd838211d22f7cc091325122e283827b0d96122a2e4c6cb0aed1236783882e8917134c246848b0b32168c4dc45c78a8a4c7427887150f4214b2245c54b0da2122a2d1c4f108be168a245c48d0b920e4c28381af0bde119c29a85c7025e122c2cc89928917122c202852501663daa2e3c3b503a6171a2f7c3b503a6141c3898769038616b40bb8e168b93141c1e1849920fa15c443388cf0a4a25a42e48805224d172678c81f10b9225722e3c34b0b3516b61c991728b4706bc1f883ef0a8a13c43af879f0a59125e78a87190ece202c8b98697224112362d68507091a125c2bb86d1105e141c08c854b035e15c42d18523221249c4402895d0a6a119a2c7d12f1071134e283827a891b152c2d6858f092e141c2f2853510ce15c429185ef091a17ec7d287f3100244242698844891b149424b848d0bf9134e00d8992891b149424b83b50a0e0fc424685c70cee449c08c88070f42134c093860d8106069a2fed1e5107117be32d8fe924de20e22f2c1af07e20fbc3cc875f0fe62014915868f238517260598f968b5b21444d6869b0a9a26e428384990106216c1e1910910121ba440587190a920fbc23a81c70c52049c48781a701d6168606680d102fd163e2d0858f0b3226e22d0c58f0b42141c2d68537092e15c22d6c4990b5a14d400d85c7a0b2264a2d6c499035e0fc41f787970ffa3d6482c8f2b1251168e897905912d116862c788450b33153434d4595872648ac348917288bf157c22f452b8ebe14aa2c7c54507e2161e33b855f0991159e604895c8abf1e8440391088a5b0fc409784ca8a571e7c03a45298aa2434a271c4f7146d136e32d86a689ab49f433691ee85f30b1487f82f9069e413a140c25906f20b2c1408f4300860082263c3cb04360aa43358385066e4702252cf151002) (q (ReplayFast.packedGroup 6 0x125407343a188aa0c1460183a118120edc29e83ed07e20fbc37c876d0a6215743d987b50f321e1422685fb109e12e425b8cec8edb20e40ec85650f7e19b43b8818d12411be61db81010a7a1be441c81d90cda24841a2838f031a3cfc3b3876b1e2a20043859315031e19c4093898f08da11f48cd897910ee13f46c046f98a6211ec41f853d03b20dbe1a5836e874311546018101060a14f441783a112ba1be4336891506e70d241b946f988f6258a1b9c53107da0fc41f7855d0f661ed43cc874b0f0a0dac1b9844d0df20b8a1d0c4430741115622a8119180640844ba445587a601d422a876d0232300c09b84ff248d1156182807503ae11543b6cf071371140e23d89a288ab0f8c783888e87c741c4870430580ea04dc4d9830507c6212c22a896f026e3c1c4de913713321d9489a8137013202c442e850288ab04dc03a89b3060a04dc43283e3826e0f8c4de876d12de41f447484550f0712ac4444455826e0fb41f883ef035e152c74f89990eca18043cc878308aa1eee04c8f628edb04dc0e988890aa21bd448482b120fa23a21f1c13718063d748b483e312de074c44480a30aa207a40e581110ab10f8e09b884d111219b4496871112961b341d6813707c622d2388c6790d2320a43ab87d2860b04dc4d98711060a1a44425834b06860d244b7876d12951a463888137225e19b4348896e860b04dc4de813713661c44182912f10960d0c4a583490edb3c344964305826e26cc388896f060a22242a8876d1ea624b23b6c137068a0ce44258f2512950c1609b89b30e220fc41f781af0a960c1405e919b0eda1c4a182c54b035e04dc4d9871107e20fbc182861f1e3e20143b6c75f0eda1d92182c13713661c4418287f3134e0e4c09b82ef12121eec4cc876503e21adc47485fb07fd1eee09b88b5226e437c425833f12951db609b91370166212c3fb87ba860b0cdc09b8f15060a252c4d38f9325862422388c13710b622242a5886112de21244de85ad07261c443b3876d1e7e266478a87812336269c05e861f026e0fb47c9846d1212125405992770556039c0318059084205fc8b38984909304dc430896f10b62224434876b0e161d9c78a919b017a21241f68c0308c312dc2304849826e2154427910d24160404321884b0326018c075466d89462124336927d024a1fdc3b084c090d304dc8b992ab072224b498588e890c304dc4308865a25e212a430d021026e216c444854b0202049449693431296218425a8dff06a622d2430c13707da22d41a98df890b7216c70b84b507da382242ec60111d1216e2a8813710b60b444b7485b87a604dc60186d310ba216c425485d89fe38ca42dc3d302ca47848ae87eb06c52156647926b109d21362a8902907923d7460182db03992126251866d024a210e27e84be905b028c0f447cd8a761f3240fc53320fa06dc04c87968f9f0fc41f781af0a7e075411847bb868a24b2255c55105a10b1e255814d058d0f9629f853307c91bce1c993468d230d1c496450387da0fbc34892c080eb1bcc03a8137225e04647838f751e0a44d41bc83770156028c3cf85030eca267c29889bc8ecb04dc29985351331140e04c813707da0fc41f78503137a266444488e9035e1514300870f8f321e0c22a450381320fc41f785390eca06bc28183e50f321e0c38745038a7225d40eb850312a21eec0a287cf0349051609d8145049d1f3e04088ba8f770cdc1b747658eca223a3cfd20d0ab2082c0e441e78ab2079a3b2c0990156028c05887970416164c3b2895d11b20ac447f476587da1af446088df0f5a1d9485846bd87da0fbc35e479787da0fbc38bc85d0d7a21da387c3ed07de233c3dd895c8de744dc03a46cf83760ddc2ac81c905fe04fc367820a8ab3033c06580208a070fc42814451a436072203ac075026e212c228853310a214c460488388917113c1e681c9039e052c292824f012e161a227c0cf18090f961f883ef035e075c118436f87e20fbc2b0836f0f660dac3cc407587ca04c409780750a72113c379812710d624dc1e681c90ab225d483e80cf01961a34467817f12ba122c8aa4559875a300c2ac81ee8acf14cc38b8f588a570e3c1a2836f87e20fbc22b836f0461113e1cf81b9025e14e41f683ef1d3e159c43b85311ec60264295844f0ab9159e09385672061113e4d4844e8acf08ac2acc05507da15640b684ca8ab30fb469f84b51a85132e70484b51c2d118625c8e0c87cb01d43cb83f10a72132c3d087b70f3e3c643c283e503b2156423085670a621142230ce9f07e214e426587a1100e118443b8f5d1806028c0bf80cf180a1c3a230cf5d0132300c1d683f10a72132c3cf878507da0fbc29884550bf61afc7e084b719da11822acc3ed07de1564447886b0a663a7c83e8f6310ee217404c87bb8c0211522acc5390ab225d47a9853320fa24542ae88cf072e11dc0f886b712ba17ec97480b30d1a0ddc87e81ce8ab314e43dd85590ab91eee29885330b8d15662ac84508e1f426449d43e580ea1e5c1f8853909961e843db85610a6214cc3dd83e5133e3a7c4ba43e587e214e426587a10f6e158429887cf075a14e41f884cb0f421edc2b085310f3a1f943d2870f07ca25747a9891524b2206632d88158cee20621f2cc030202063c19b86cd07c91f3e43b8e9f10d51eee03a853907e2132c3d087b7235a) (ReplayFast.packedGroup 6 0x15f2370c0490dc11bb602487a68dcb01243d546df80921ea236bc0490dad1b6e02486de8db3012436c46cf8cf2304a35ecb2f21622dc21eac3d51aa914b61d2852c8d1f189423746858a762942320c34910a518ae786915f18190dae1b58c1a8bff0cfc8f445ef8c821ad22d3c04907321ecc3da88011e323c7c8e193250d6e19442e685a70bfe18aa2f2c4f7236d171e50782ef14a1168e27b801e8b1f19e4557452d837606e4020835f879a0d7c047831e8a57300c16d8f5c8a53420c85c428183da0a02290c62908f642ca239cf4d2221119e29e847b08723e4c062862908e503ee07d84668a0718a479f448d8696115a233c05f02bd115623d8629261d11462b187bf0ee24aaa210c7670f661fcc1ed84850d3a1bb21f8c2c5069e47021f7c393212a3c2c9a343a18da209f21c6c11124e10dae343887a853b0e0483b41b38ab2073a0aac0bd08e904de25482c880eb1a3c35a404980ea04dc02484e503660dac444829d075a1844782892d10960d2427889b3109a14a4748815506c50a7603a8137137a0dac444804909ca0a744d9867709e2150c4258f05225e04641bc837707520e9489a896f241a23a449691210742198440289991e32147a14ec075026e0dac44481b3009213942a8842105a225bc1f1884b09f20d2c4c283e30aa20b442518f53053a457422a84bd06c63f5c753436b80ea04dc024854b06d6212c1c689bd225e25bc2f291370ec90e3603a813708a20dae1e1854b036601d409b804909ca13c44d9836b12de074c1a5838d137a1844496838f088e166c3b381271002470c1f6c67109bd0e3603a813706d625bc0e9804909f226142a581b307da17943b284051c250dae09b8075073e0dac1f789bc86d704dc03a839f009213e44c284f1136606cc308892d1eba3f24127871100e6252c0ab836a836701d409b838d036626ca1c6c13700ea0e3444483f1137a168c228cf07109506ce09b807507e226f4336892d071a22241d68f05109606cc4068771088e1b344b7444783a64aaa0d9c075026e01241f889bd075a3c144258c031eba06cc7e4838d1112470c78f86790c3e252c4d390b112120aac112824e871b04dc03a83f1137a0eb402484e51e0a212c278838d1365108603a81370092139433886791b0205544a543f180ea04dc02486af0da644bc42584f113661e0c09b86af0da60e7c1f7c13700ea3d4c0dd892d01661d9486e81af0a590f960808c8e874302e405480a7041611420d9c1b305b607bc02a836b86d605c40ba8d3286d7370c0c38d2e8347093c7ae407580ea0124272853d06d6068c27984f71312214408c9167133e14c489789752416127c25183f107de3d4c7ba89331fae36b41a38feb111e06bc0eb852122e5068e783804909ee01d41b584e5034620441c6c29d1805068e02484f309ee20d429e83f107de06bc0d188390a621e643d9883f0d0a253441081d7250212321b5c36b09ee13a4783884486d713a44dc4075809201d41b543739e0a44d41bc83770156028c3cf436b89d20daa1b7cbdd016602e408486ce86d713dc42283a10db501d603a853d0a660fc41f78f051eea44d49058377071a026432d90e10d6a1fcc3cc81af01661e5a182c33907ad0b5603781a680eb012427b8074853b15442518123043e45b40f48528843f15442104075809201d441c821f20fa206c3008466843f01d41f2883880eb3c249748e9f10360ddc1c683a5105e209c03a855b043e20442a8924d0e1a073a10fc3b70a7a14cc1f883ef035e1e643b387f30b5a1b9435b82d504da0a7203ace9f105e14f429983f107de01d440881af03ae1e6479040759d3e20bc1db92e906ee0fbc2a88017039e208441f80bd088d012603a830506de0dcc1b58049043e140c7dd881a8a0701245ee821f107214f48aa83e588f620fa10fcbdd0a6614f41f883ef043e140c0d783e50f321fcc782838d07520e7c35b88cf0c022572281cbdd103d087e80390e08093087c295804902220464281452b893e04440918503905e0f9440884cb8aa21564210c1cb105a0bfa10fc5330a7a0fc41f78e9f043e06bc3cc87f30b1e07c4265849f0841132e25c920b084341f440d436b86e610841b544558946210a210c5330f9e087e29983ed07de3a7c210901b013202c4055821e88433a7c29983ed07de3d8c04c80410162087e051821f0e2d0dae29987cf06e60dac0ec8f5310d624548ae835b126d0dae29987cf06e614f41f883ef04620dac078933b10d61544210895d01661a3417f44218c0241f446743738a7a0dcc2108992889b24742b044218a0641f48aa88e4874314cc7ba913501321af447243738a6644dc4228e9f25d225a41d281d90a5624a21b7c075060a0dbc4dc8455108a17bc29e850318060404092837312510dbe22a830506de0e84426842107da132c81044218a7a11340ea8e9f084220e2226c53d1d3e21dc210c5310d9a3d7404c8c0307da0fc41f7910d04ee12e42fd8cf70e1d0e861b784ab111e171c22a8851060a14c43e7436f88aa0c1429e83a112ea21440ec8421133e14c41b7442183b20edc29e842102020494088812312660e3c0c683450ece1dac3b78f3f1e2a1c2c3c4818f0aca049c226919b08da26b2226c88f0aa215640e5442183b20fb41f79167131226b423e85650f661ee43c5878108e2108405e80630166)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b743ab829488ab064c22a8b9b156e30bc61484810965115623d8c35157212cc3da8f19228607c45e988a716ad070e013819307f64bb40e18b9b185214ec27b85c2838711ec0e143fb804e03e41fd84178326075455b847b15710fee07c83fb18522adc1778b9a87f7009c23d80f903262ae45ce83c30a62138c180c2b5052645e2161c07301d50ad627b8f86838745744434193946a030e23d8a36804f1ea406180270326225c43d81c3056a0ed429f85630f7e1dc40c682c306462e22161c53f0ac61efc3b883b5114e0c8c4508b32856b21ec5468a95076e14f42b187650f6a1efc5388f190ee202c4960818d0bf62a1490f8a5e8387284c4e2853d0efa158c3da87bf1e321dc42ca4193804e030c3d482c3032614c433684f7056a2e020c9c2c3004e070c1da853f0d5e030c3d4856310564c3c3db87bf017a1c2c3738771031a19b427b834b113e0e4459180b10f72323c32d84b902021a9c0c9806301ce0adc30b849b0e7e2e0c5bf84b70faa18842f084170c0a3ae2161c02701861ea4505853108a219b450141c3804e030c44b87a9151a271429883b70a7a158c3df8771031a19b4542402781861ea429e8b9b0a62158c3da8f19004e2e8c3b28b271746450c4538b7c804f030c503889715120f0c3d4853d173614c42b187b31e2a070c094812b0f6e1c2c3da91af1ef6173441f88f5098a13dc339866d16fa0d245ce8785035e14c421c80c10c421d7c16184a10dc21b7c08183fb0326009c3d640c38186225c3d4830108aa22ac43b92f0915721dc29884f70cda0ad454e487789ee216e252890a88ab0c0444b87a90a7a4c3c2b186290f661154252853d0ac61efc3b8887688ab1ea418083b3018614f42b182b10f664c3c31484a5112e1ea429e85630f7e1dc40c68a9f14fa29a430b84548603225c3d483010a622adc1778c2886031ea4180853d0ac60f9625287b286031ea444b853d0ac61ecc0c7c80121622ae20a7c127029e063c12783e4851b218c12740c38602225c3d4828d018614c432ec2ef1491030e3d4889706020a3426280c30f520c0444b828d10b620ac062865d1439216e29f85630f7e1dc442d465d856220ac06289fb0c2e20ac06289e708ab02c490f428d939e14c422a89d081870ed429f85630f663c540e187bf0ee21ed478c882b018603140d78a5507261ad42d6872b051a1d8c32e80f2915330040f88b44914f02c43fb45198eca07c4300851920fd228e51a8a3d0eca27d2450c391113d10fe4f78a0d087e284a44fc4f706964cd244ec391076e475a44dc53108a922660908bd2912f03e43d488658aaa1b4c0908864912b1d1c3724301946e281c51a87a90a620f0418048938aa2087c06780cb03de161c1bb80ab03d207323d4c7a903ae076444989c520fa0ac44e148938aaa457407c812107e60d8c3698e9910431544251821f22da033c06e858685ff27cc1ad89f081f3155444980f8858f3d3c0f8421f8aa2087c05582fe8243154416381210156028c2ac81e9039504862a882c70242156417f47a98f52457441081d515722a2455b853b09ee14c4448c3c10c521bdc3634821946a281c51b87a713950a5614a830c82430e9409081b48f53155444881d50f522fe455b84f711260bd407c92ec8f53224429e85310f52207e29e881f104103e62a886a904ee3d748b4832701f2132a449c6d3075a45a47e484ca912314f451a8a07144a28dc3149111087242d2447caa7111b13dc17a48898cf22892443cbfb09c6457a21fc53b0ec9098e21f8262910708346474047841e011c0218c8e850309641404881a09a0c8426f42cf89fa38920f6d1b904b208d410e8f83239e058c16781ec85d344445154281844a0a041c542cd953e2b5c1ad8aac85030b34113828084ff0ba413f45e9879247348ae836507c110ce27e8432897b00fc01d84bc886702442f4843290ff2a548a18a8490fb19fc0114863829e218a0c1cda91a4a34c40c18d348c6314cc2988a4e8be719342f986308b7b0a142de827e90f714cc2988bb48b8715842e187b290ef0c8c56b48718a7610e423d847088a314f4228486f86462a92435c4f315851df629e877c90d317b49884865a2ba21861b183f31c0d217601f87f090b70ecc94c48559c12386420b8d3290973c541c98420907f14fc97045f78bee025422043f390960fcc41f485195323d6455f484b87e62112424c157029e0082422c34b068e2852421c283050a08d4823483f944a0d245e1483986862bf241ac7671e7e11b4949482f876e1ecc90787be905b127c874920a90530b1419a4827876e0632410c6c7102218a48888b8a903f0f04993481b8c860a0a408d11117f51f4e8888c168f57051c3d547cf8c2e3d0a3dcc617109d03562a883cf039e07340a680d48f63040454d47ab827a00823d4c4f70ded1e9e1df80c50a411be609e810903510c5e18b86f903d60aa23cfc1eb05551c3e1a58347143d1b6e38787b081f703ec15341f383e607d436d438d894e0e323ccc3cb22790bd629e82f48f2f14c462b4783a472201a376c2590dda2ff23c0c5090ae11db63f98801216230c205bc3a9016d15f62be900a8db71b6c37247658a66158c7b281f08ea319e45a6471787923d5a181c67906051c3e33c8c0c8e1b151c79f46f98d563a5a07fc0ff00411bb61e592ac8afb1d4437640498092) (ReplayFast.packedGroup 6 0xbbc568401d8306009c1188a0b175e14ec29986af09ee15848af87b30f6a2e3c78a88011e320b3493f91c32286049c338801d170108c6013818304620f242a8915d039a40a40a68559078214cc180847708aa18a423e8f8707da4bf222aca490dd6302a180c3c10a7a158c7bd87b30c5220048888c0a8463009c0c183c10a6608c44e78acb0c520ad2118c3c10a660bbc52484f7231e0ff4994851518161ed433881271e3200748a18be283070c04118818308f6165c506845517750c0601382310306165c255847b06022b5c1ce857886030f0423d8531087e0c0452a443f83e212943f942318306165c118802685af46042f9423188f608c483e8b74846341f423d85310956007e53e89fb07fa13dc3da801f1e323c3411842cf8a621462142c4f713ad007e5a5801f13f5060e0c18597004e0b3c16b849b050a167c1e485512052032c0e681e907db01ec05580ec859b3c648ae8f0d10fd0a161428f0d05990b3e0c182d7093614c416784e5078246bc7bd86710c3e18a4251839d0aa236047e38604873b13dc4e842cf859e060a16bc2cf09ca14c429f85630f66200478a927f2386049c1f642cf89360b3a101c9c509ea2a2a0c1ce230a62060c10185c30a7a0f042b18f7b0f6618a440084f705d1080e0c180270b2e0b5c1018285059b14c409082f5150d0a162b287b51e3212ac43f4203804e165c0c182d70aca1ecc40085312162080c29e828507923c3c84a8b00850b0bd455642038aca1ecc40090b10fa615943d9880121621ed478c82cd07921544814924d039a0534142855902c60e742f480790406206c07642cd8aca1ecc40090b105990b5e16b8f530a62188c2b287b51e3241f421f46239426007c5cb443f8a6207c417f801f16490b5e29885650f663c547c987b51e32200417487d3003e3d647a98bc8830714c48ae818309ca170c29e83c1235e158c33887b305ae0fee27984f713990b5e78a930124fd060e01385970a62060c786885b0aca1ed478c87b3100245748588a9f1eb22b5a142c1f10463450c59e4183804e165c2b287b51e324574786887f078a3d5c3d988011e2a0f4c8cd91c31e3e49fc05e804f0b9a060c71280e901d602ac1fd8fab1be1060e2b287b51e324574786887f0f663c5493f81271002470c33883c51eae0e7c15e8531098a190c3228285030641f4810843f096a12dc16b88551c3e23e45d38b7f0872198c1184285866a0e1431180b10509188e57a81f115bd185e7a983648c0b38a41488df08b2f165c302861708fe11ec27b8a408c2f165c30280270b8614c41e08f7b0c5214f42b187b3253612944354605804e0cae366910d132e4082118c5650f661e2c400853d0d1e06bc1e18f1f23860cac11886210ca604a444a45c389ee13cc504459f89ee27122cbc0270b2e11dc366925320423db4886916507d20f143c98365010a17b412685f30bb61932164c1890591165e2cb849b1c59166e1e089c48b2f1b3401345838a7608b2290c39107262dba26ac3c10a410bee0cc82fa874f0e9c26a422d8a6225320c1c881045905860b0818289670f4c1fb448d898a1b8a1fec1d509650fee02c83fc87cb0764413437187561f3a13cc23b04f109fe1e5859e84bb3d2c12c839d04fd070e1dc837082070ed42cd40f983aa165a013c1c3004e040c12e80f903b2292423e8a3e81f3097407c8a4903862ebc1d983fb159614fc2418c530cda2f8c0c684a50ecd03e60e1825d0206009c23e8ba5076628fc29d8483188603e41778ac084bb070c013847f020611ec2aa8f3d148213dc12e933b18910976013847f020611ec52084f70aaa3cf45d3853101f22b0c29f83e50ac1040e0e188930b86040c0ec81d7139d040e08185c31126070c12e8baf14922b2c62983b30a7e120e299848c84bb040c2e18893038614ec12e83b50906160c43d848d1769160e1da8f931e2a1d9c0c682b10b060e4c5f488a716dd120e1da853b1416293c4258f9284bb273c54692f115a20ecc24641f78a661d7a081c5c311260974565853f03862ebc1d9898d1492102c013834b0cda2f8c1c7818d0b363cfc3b38769090604ac09486270c463c54400874b0f221e3c0e29315017e19cc36c86d7020607dc33182e484bb14ec01385c3038618141da861704ba19b41778b2b17020d2c1c888350319185e2e182ef141518162e1889303862a34158825d14f5170e01381c3112611ec29886170b861b7c3be83b50c0a0e4c1808bba8c0b0ed429f86048efb11ec5478ad707660ac41c9834b14fa0f6c3b48f19228602c43fb8a9e8ebf0e4c22b46df8386224c013847b0c2e170c29889d114aa0e4c29f8a0d0766108440091c7108e4cea30bc1d903ae27422e1c531004e11ec44981c3076e170c30b8a8f0a7e12041c8825d1659185e2e181c3004e11ec44983b70a62097430b8391060229f230bc53d0c0b14c424045e187221202180c4f70601170e0e1802708f6283412e8433856227ea12ec3ad0c2e02c43dc8c8f05060a1481984b904ba0214219448d8726120627b848c87f703e443242af855e30a423e8c1e855f11fc15741c3804e070c20b83fb0902009a239c47303e112860f889f489034574240847b185e2fe4090835b17a1120661a8bfb06b6226222ac3990c021f2a0e1c3fb004e070c22a4295877e06bc917812d057e0cec3898715242a)) (q (ReplayFast.packedGroup 6 0x1ed478c91af1112165433c8a30803f0074006928103da007c116828588f629540f887f3037a170a116c3c30a7e14c42b191af0eca1ecc33c8217837a28c200fc1ed0a7e14c450082ff1e1a27c400f91431eca08b20f2ca831eb229ca0c6c64b0c9a16c430e402786f64ab2006c027001a0764298804b89ee46fa006c027001a012c00e87b310021efc3b881d9076e063414281e50cda14f41db81d90a62178417c41e58f7e1dc40ec83b7031a02c414687f710dd009e013804b001a079488a8aa6801b085c0ec800d009614c418c847b073a46fa17cca831b3e4cea164c0d1044a055c0398060842f003401381e58a6213dc0a7c53d0ac2105c2ae400d801a07643df87710f6e1c2c025801d03ca227486881d91b3e053c1f28a7283cb0764298807f0a7a0edc2f081d909062a0a03fc3cb0752096405884251e8603bc03f80cd01a20b2c8e48020801b0074013804b001a2ae20a7c3ad07960b140c48fd1029e085c0f284a90cfe0b220a7c2c5079618bc34082ab10520cb40688337029d00363da8f190a62003453b81f1157e1e1417c84e08717044418bc0cd01a2008217cc7b51e3207c455f85fb109e199433481eb18060dc406683aa801b0f2c12c83ff001a109403f82c510a10a9626d884e8503075429f8531086d084e10d904720e900061e583a904b203bc91a8425019a0004140404b804e00741098317051a075429f85310ba20a941da81d50a7e1ecc3df8f150ee23e540c6866d07e6012c59a4227837a1eca0c4c6a9075a0f2c162838b04be3f441138225042e0624441820d0c1e0be218bc01d004e084c0ea853f0a620a942e885550da60ed40ea853f0a621ecc78a8f95062e13dc99d848107222d4218bc1d5076a1efc3b8818d0f6a3c6412c80b107fe17ec96083171e720d2c1b38e908ba3075429f8531037a179221bc7b30f6a10dc78a8f190fee3e5405888a88427009c109437187960aac8b1822502fd0a360588370837b0f2c78a8801255a1a2c1bd825f044a05fc14681bc886f1ecc3da8f151e323e546008f591785084e109801c875705fc334866501a208943cf421383aa155410986d31eba028c601853f0a6219b40bf83ab0f66158411684e287573c54400868b155208941f98dfa842707547a9828910c216f417e821b057237dc39e87c1042608542e88ff6826f2afc8aa8a76815b17b404284371fbe0932052c8011e2a0f2c95691c30d1609843388227031204dc0f28216801b1aa41e5825907560dc400680ad014a034401080f710c516f61b483f71c0d15a678682bd06db09641804027803a16f49408531004e0db4559865311190db69408027057a29ba013c0270db107b612c825d06020f1c7ab8f6d073e0ffc0f686350ad1009e1e38f57073e3c34013836d14e613dc2d1c7cd153d0db61e38f6d06da168c371c39f1ec63f2412745a38a6208940ab80d1054e0aac1c2861f0c7a0cd4075867100e604141fd847f08a90db61e38f57066e14c42d1902106da1ec22dec01d0db216f400e46df8786168a12ec0b104b91b661e38f571eda0e7c7a98f631f920d941278aa901a244b436bc63d055516f61e181d50b45009e05880268b470e7c2988f631f92093c11280d10556187c15a43178b462f32142d111152d070e29882a4804f09647c185bd00020c5a00ec01d004e0a140e18a0b03aa12ac54641c3838612ac01341c3804e070c14289cf035e0f0436b90d113f2095c86889f9180604041cf86cd0fae0fa435d83c5066e1e4c32d8a2914360afc1ca90568daf070c142802705c7293c7a98a1b06b628a415e89e483870a1400e81d5004e1b5c366925318061f5c88683e914f604041e2865b066e1e4c5558a9d057e0e5417181c30e911b5e142801d03aa2b2c0ea8ad125e242c44028f191eb23d4c54e459fa0fa367a142c01d004e0a142cf86cd04ee44349298c031eba17ec32d810101321b5c4f78f6d07d20f1419b8793140a280c1ca82bf05c61d3c3c386d88daf3d7404c8c0302021b34886865b04ee17ec929884d03aa29c47b683e9078a0cdc3c98a87150a0e5415f82e30e9e1e1c85c8a8e8b3f0a1401384ab0b3e1b5c50946d9a172283236bd07d13de07c43f988012222281415e89da8cc748c40e3459f803a07541428a950b3e41f453887cd151d0a1601382850bd31b34239c3e90f26088a17fcf5305fd0a1601384ab050a41f401385e908e6198c4eb44738cc6270c23989c88cc71e9c2e14623810a27622f4c5e90f4e17ce15e89e6850b009c25585f3003a41f40ea85310c462acc14282f50ca711ec56b462383aa188a313ca7506b63d4c5394623878214f431181f10fe6200485886c50cf22ab2311c53114fa367c53a860588f60bd22f9c01d03aa41f401385e9a2ba17a4142851915ad17a615e915d14d21464858839b1b3d170e4fd8a5507360ba22cbc47b13a115e603981048a3314c429d851588f6224222ac53d0dee1b021f6c07904990b5e16b864e86030e7c058842521ae406a166c47f08f62902118c3c1259d088e13b860f24a6011c886860901220e7c7b683c507d23d747e48365049e179c11180710499060e3da8f1922863c3454e401d8306009c00e823114162ed494d8a8d0d9a463c8408b8e846300740c18027095608c436682cd05de273c27b8deb1c650b365248acb231e4204605423198a6) (ReplayFast.packedGroup 6 0x41f40ab831c83cb3d4c1e48f5720fa0c742aa836502af0b443718523000e033c038903101d6017c24d8645049a143c7ef9159097500760ab85e903aa007455988331ea62a9200ec1d5003a201478c81f120fa189a00ed0990039055e1e287d7057a13ac29c81d514de41f4786853102ae15748aa87b51e3207920abc2bd08f629a20a1c281253641f417f85310a7a055c402880b1e321e24142847b02850a165b881f118b9055e8888156850313dc548851915a500be2c9802f05ba0dec1908fb48387202c23d90c4834730d40f88b56830714c40008183038614f427b85610f661ed44008f190502034c2c9907d034642641428f5d22d2028c0a882c2850b41f424588a8834714c46188b5922be1f345fe8c39089e052c0d142818a6200040c181c30a7a13dc2b08285050214c427b85610f6a3c643d98801213203e453b8aa703e2064c55f42818f66200403f828d05024c82142c5310a7a15843da8f190f66200478a8abb050a457c345826703e22ff410d8c39258606241b441c3878e3db40e180d30b2640847b180f5049e015c164c05f0dae03aa0e1c3c70fae07b4298853d038613ac2b087b30f6a200478c8531213203e41648ab303e229d2164c53101f23c3415e81e503e229ba0e1c53d03861ed478c83c70fae07b417c83c70fae07b478682e30dbe2b6a0c1c55500020b2427b82f50a62060c18c83239eba028c601844f02fd0c6683e86d31c66143c24d8f5305ae17b42de42f58a620004164853d09ee15843d9880105ea2aec5cf846718610bd607c923f15110b2600082c9253641f417a84eb0a62000417f81838d0e060a17fc44f0dc50bd629e81c30f661ed44008f190d7a07c45df90b118b90b2616485310a7a13ac2b087b51e321ecc40080f905860f1478687d7247e21fa164c53d20fa070c3d982f50fae0f1416442f58f6a3c6417a82f98d0e0dac71081f10ea10bd63da8f190f663c341718bbf094a2b6a171c1f122862cfa164c6871c420c0c252858e85871a1c34a428595762d648af86ec81f30f0c07c41838a7a457c2b087b310021a540abcb932162304a00ed23f150d00060c18001058619b450d801d002e273c1428157146a4aac3b38801037a444451442c3830600040ab8a350c62293c03a82858002055c0c18a35003a075c00b89ce80eb0e4c1db853d26760c8c210876910023c6403a93148307007400b82c3050a0074146800103060b240ec82e314f62aac1c882e98e764d1a171c53d0002060c1a581d9231e2d241c88f3f0af6227c3b38f15233611b460542c38002060c14282c285930ec41da8aaa8587076429e83b7090630448c78ad0850b00740c9818303b2000400e807f0a420d2c052857b25e209ae0de87668307055c000801d04d607540c1426b803a005c0ab8001156e055c000826b231e2fe2135c01d02ae00040de87b307fa064c6174183802e2ada0abc001003a4a04171801d078e055c2a89029249a08aa0abc157003a4a040c1847700020a240f686e301a209ac075847d0af1055e000801d02ae0f1c7b686cd05c5055e00e8017003a1b6400e83c71eda1b347ab81ed030600041448f0d04d611f4142853302ae310a142c4f70a7a0a142b08a9d15a20ad62fa87b482af1b8c06880731552055c0304031878600c48bc4285878613dc15a846d22f108b63758aaa8307060c13e801c8307007400b86cd00020b8c3668001050a07549788ad10a7a13dc11681830ab90a1600e93410db23c3400086cd0f661ed478c828515a2450c54e4285837a0072135cc53159626345b485330b4e0ff2116c88d1555053e1c880a4800300042a886f50039029629e83b70901013e4468b44801b126c04280ec80030034000804f003a02947ae80a31806053c1fd822d02fd053e7ae80a31806165c29882f5029e2722052c53d13960edc4eb80a5138607c43f988010d8e187c98a859722aa155436983fb0d2e3d4c24d864d1d3217b41b440a58a62165c133859f00fe0bd44e4404f803a4a0400e800d0002275c0f689c303e21fcc400853d0b2e029484a804f139102963b281ed1385000600081d7001a00740529281082e3d740518c032502075c2988193144a0bd4279817f178a08b6068849b0585064e7ae80a31806053e0bf83ab01a24434427863506e103ce091838b06e1029600081d7001a029483e89f5147a07c43f9880123861ff43c487fb0f0e180429885550da6053c2ad84e309e61a5c7a990b9178a026424d80ed1d3202141b440a5a0fa0034052847b0be6170a052c01d20fa000429f800d0db2013e2988f0d057a013c4f6860103e21fec3c389e70f7642e2027ca0113e2450c3fe87890aba13cc37182c90209007e50086f313e50006000801d003e0034027847b014a20040de82e8814b1d9c0c992ab0cda2872027c0a5078614fc0d78531098a158c8d7883f0f661ed43df8f1510021e143b8927f009e06f4444839122e620bc42282d30ce603cc3ad82e904da09ac85c40a5851a14c4052847b13f502964fa83c30a7e158c8d784510f6619e44f880a513e5000600e801f001a14c40008267050a14fc2b182270459000600f800d0a620be423d89fb08f6007c00e853f001a14c40008a55110e0fbc51542f9878614fc00e8563235e1ecc3da87bf1e321dc411686b911461654500422d878614fc2b187bf0ee2))) (q (q (ReplayFast.packedGroup 6 0x27c429689f2869b0ac40f887f3100242c451b43098a6a0c2450389ef138a0e4c1db8601051a1adc50287250fe64b64501834f0fd60e94439810f0376088412743098a6a0c244fa832d93861c941424309856210fc4e542e3942a287450c8a1f0872031423c8f7c85a306248988299947a28041588a12831341f40c48a4d13fe0a641688a212502296c7868a2f0612275400b82e286130e641e3830903e10b460c48299149a0b44196801703c90cb64ea8a5b0a6a296c4ff8395078e198432f8f5910f228bc3f981bd14ad0b460c492810533062414c89d507920b445108f0f13d50b4614c89d513fe062452682d114b62844330851f0fe62004255923f14ad0b4614c89d52536062214cca1113fe0624526829914b60b44510832b9e1a28bc173c39b21ed0b464ff8399077e06bc12b86610a3e1fcc3ad82bf145e0af44f5429994220624366829914420b9c517867924b6294a14cca11077e06bc4098a2f067a0afc33c854b0462201438987550d92466c14b830e851b0e44908418983122932116d2b1255506261688189045a296c29a8a5b00fe0cb2116c189051a0b420c4c2d1147627fc1c8818914b607c43f987ff0ee24d1c517804f13aa0a642d64189947627fc1c882d1051206241918a2f268e1d9c400822c831328ec4ff839113aa0ed40c48a2f24764aca135d219224106264ea82d1147627fc1c8826b14420fc40c491fb0cd509ae51d8823255609ac52b42d185f227fc1688a5b0a6a0caa196ca3b145e48ec45383d70cc22882195ca3b1f76229c0808db114410b4617c82d0863320048588a5285f328ec17ac2b114210b8e2468a5685a343444ff42c385de28da152c67914510a563908d3e850b3d4c4f8422d802e04de0ab9099026e28ba0abca572122283a09bd091140904d633d8852824b0eec33d8f8c814b04dc09a8137024a4a6c00e8001014a08b4275828502ae3d4c41191ad02622f1a0abc5130a22055c5fc4285829e0492116c14f0db5049609b80a50002007411684eb06560a1414a8125242e46b40988aaa852b485c4118a9c850b485c55b42818d9a088a116c511159a463c1e18c0d024a2f9414a83e5068a0e3c3b38f3f1e2a187c0e280bd045a12945d8422d86e2300a0c1c5df0c7e0a9209bc0a50a6600740008c57026e07547a98ad117d2053c4198c1082af42640988182826f0294299801d0a2604dc568800118ae12340a78c10826f000400e8c5709d604bc1e18884814b055c05281359ea6000400e81d903aa04d409b929b17a20c8c4198bf8826f07540ec801d156e2a7441987d7078a2aaa09ac2f5159902960ab813505a2055c09b8135003a0004052839126162daa09bc135003a000416882c317c904d61d6801d00020a1414081370f66200484c8135253604945fc4135826e1ecc40080f9156e08b4366834d247e04d45464285803a000417182f5026e1ecc4009099050a4a6c5fc4285803a4a6c14242f5a53630aa171c3ad052a13ac07c8137156e2a743db86cd0dce206435d4295875a30ac5f28acd0d9a494c94083e716d62ec41e28395052a30320abc157003a00040ec82d100ea315a0abcf5302ad0a1602782e2850330ac27b862a82af0a040ea801d0002155417a828517a22a741e48f57029e055a142c4eb03aa007441982f9029e0a1460842ff89d60a1217cc4eb050a2b4217ac0011856315c5f28acd03ca450c628805317610b8e5cd90b118510a06000801d050204dc3d98801213203e41718a9d178e48fc0278b8085c7000400e8281026e1ecc400909905c6159c60842e3803a000414080f905c604dc3d988010ace48fc0278bb485c7159c56842818a7a315c5f2827f89ee113212dc24f0375053e227848b019607bc2c3817f06f202ac1278151207104de29c857e824b0b1409287f71f960d3c1d3404b81620d3c1008f390856096c10680710442440200ec01d03b214c4168907d003a000409b81d90a62012c0ec8531113a07643a88e75080104de140801d00020b8c27b83b703b214c42008f870ce2187c09b814f03120f2c155852b1051053e0ec814f165d04de0ec8531237e1ed478c84010ce204dc13f8ae903e22c7a09bc137165d0b8e0ec889b05930ac45b8404b8ede1e240254281803a0764298800105020b44164853103b202941c890d1167d0a0600e81d90a62000414082d189d619dc2004281876e14f40ec82810593076429882c3871e0292140c48317e5060e33e911882870cdc33b8852826f07c45df404f81a6122a00ec001030600740ea8281026e14f483e81430b26034c245804f1eba300c07a8195049e03ac0d1c05f05ba1d7431e8276809f13ac29881a308f6157402787b30f9a200484c8c00834720447a681a2828713ac161832302850b0e2758531103e202c3c4855d08f62fec4198f5317a5050e0a18b9d24ce068a0a1c14317461f3459342858cee190209bc0010306075400e82810a7a0a140ea84eb0a62105c447807f032604da142c1d509d62a240a18ab885032aec298828101a630c4245847b111a2ff2140c4f70a7a2e7c61881438a62145200ec183000200740f281430db2079494081d5057a29bc78684eb0cee07b432085a314e507961cf8fb5213a034c2c9848b20420654164819682874a040f681d514fe2b6c27b87cd15a500760ea8143003a0bfc0f2415786ca) (ReplayFast.packedGroup 6 0x470c310846d0c4a02fc33981f31c9a126c6018bab020213e417284d70092019437043dd85de0ac45b942f585ea27fa1ebcfdf08d50ebe041850b03590eae41886c4874f13b4268439d829e0d8a12cc4f104b10e2e34392511c410dd61d881d30bfd0cae1958b72817f030405f8bb886b30d1c57d434f86960f72129c363008e094a109c3cb04250d3680b8334808f0eb488f804681af020c06b432d8f1a0b42195c5850549096633b90a5247d06d61178334823b04740d3410b8196020408581a482370d4408d40b784b220ec1d480b7016206d48438109062d045608a81b6863305140d242f9857e0ce4962429d870a0a72171c06f0041046e16292648217042c08d8020854b45cc1ed83b31525078619e9296826f0f0c2cd402f8cc20e5c43c401f815a00bc368849d226602b40178287015a00bc36883e9066e433c2728319003e292c4e78a4f0cee442440386e70d46198409b41898c520a9200fc01f005e02b436890cf093a141c082818913a211e47644189803e00bc05686d1219e0c64283810507d20cdc1e98f6320420e847b68f5303c2026408083c503121c8c17c843908f21d1415d82b9220e198417143198da211ca17cca5514b2275c509870714610b7684c8f1325a909a6947826885af0f0c1544285a24e201478c8f591ea6285a056c0ad050a00ba154c39b224d0a1624e8a35226228f482c8a390552272c8488a0707820a12154c3c3146a44c451e8a39050b41f44fa8399224e201478c828484d314d40f88f5913e102b601780ad04d2424450583b30a9e127482c8571149613942a18677224e201c40487a10dd229240aac629107a1324093851d02aa4192134c49d139e0ed48988f5320b2293c50d8a4b093a449c33083470cee201c37386a30d42279427284ed0bbe28fc0b1c085086904860b18d8901d902b683e802f003e0484056405380a607c2090c5c521220aa413489ef1426151c0f887f31002448484b812105ad09a684885c505523d4c6d690b1100a3c641428268855310cc50640ad893a0b740568393050a1fcc82c88011e2a0edc89389d3141e152c8e18f1f21ee19c430f8a2d079627a410d90df055202f41c28662815b0b748988a1314aa1274056905914b102b64eb854b093a442440388090eae1ba47a98a230b3a28c44f6821b05f2041428380ac85f310e423c82d108e2187c91442dd85ba0e4c14287f3100242c421942858a6a07c435a866105090b76898826985622802100d24b03e104de7a98a1a805f41f4134820113fe0b7452d8a4d05f2284400b8a5718b619dc0f887f3100204dc360861f005d0be6134820114a627fc16e8a5b149a0be4517839b212d0be68ae8f0d14ae288433092670a3d0b76134929b0403275413482dd05f2293429a8319145e43dc4028f191eb228844f5820106b23c3c8c4936126250c664ea8f0d14423d643f988011e3e294c314856914210be6526826913fe0e643008535035e0cac51086610a3e1fcc3fc87ff1e2a20043a689eb05f228bc1dd833d057e0b843b142f987320f1488b835306f20dec83c8c3d017a0a4c30f82ad14210b761348a5b24a6296c4ff89d504d2152c3eb83c5145e1b341f48337075e4a0450881af0cf227ac6718a2104620afc40287550d920a4418742d18a8210e423c846e84d341f41348a5b149a27fc16e860114760e4c29a82d11422005c35b87f31002013c09b42d18c020b4451d42dd947627541348a5b149a27fc30083930a6a1adc3f98801056228444f582dd21ee28ba176c21105550b7629a86b70fe6200478a83cb043630f48e1861f0ce2437c15480bd070a48c422e42d18a6a0e4c35b83190fe509a686882d105ba28ec0c98a2f240609a400b86870cf23a9c308836284d328ec51783b1240627fc1c889d504ee300c88681af0202196c8b282ed1c9209a44f591bd021e288415f83750f5d0b761688a3b13fe294c2a382f9145e480c33c9121100e1d5c4f5821d065a164c093877306262884108927d0c6a0b72196ca3b072219e489088050e962754601810f035e04041968a20843b0344896821d0dad0cb66ba82bf0fd90be60c982d185f227fa152c0c52151007e83e801e8447281433e8a0e8313295450e8a2b0a6a446a00fc01f03120e841118a0b0da20a1c7b68a49139e0f14152925a84471b4424e82d104460a1c2ba89c90a9a12344e9422385a21f84111861685af19dc50742238fc20d6416883c30a961b4424e85750a9a1a1c710822305ae17b4123830901d614d405e81c50e2642ac1718a02861319dc52c42d18da2420200fd07d0312007c1689091139e28d424e9131149e0c2482c8a4a8613152c1f78a291046286c1f889e485a3127416889f5226228f484889cb0a960f0c0f887f31e2a20048cd868b224e425405e8a39144a03a4075886704360894055808885a30b448988a010a6a424419642d18722424424e913105a20edc0f887f30ffe3c54400877107b60d3408792ab06110d36068912d01d6270402c868a86130cdc1f992c3138d043e1d287eb021e096a168c49d20b23d4c52c88231445007e00f8157946a27e41588a0a803f062416883090a6a007c50389ef072618041db86b70fe61ffc4008771224e4d1c0ab8121a2ba281200fc6af069a27d41c989f5069e27f48ae8121003e27cc1f989f125461d9a1a7c823091a)) (q (ReplayFast.packedGroup 6 0x44d216ac2d5226e0e1e08c84ff093e06dc02280a3105a1eac306436b870e300a16ac3730a7a0e4489b8f530a42046478381b709a60ed41ee852900ea04640db8f0717e60dac1a38087028a115c12784e505a90f761b991370a423c1c08c81b709a63d4c1ee85330a62208c5f444d381323d4c97884d28a5314cc3cb4521a26e0dcc7a981d702323c1c0db92f10132134e2698529159a148456945298a7607c430087f30ff620043c390b90a5114ee54e852b8cee13a41ef44d3a5e214f456d84e9106e202c3c484d30ab914a641b8ad289a7194c56843a389a61d9a09fc1af026604fa09dc3a3010f04ec04344c79e3e187c26345218c0214a40f844d39e2a200426945198e562d9a289c12702050bd615f83391f8504fe19e867b05e904e623d8422822b1bd42c980d30a4a04fc09c824f012e0454010413589d20cf409a44e38f06426225dc7b30f6a200478c90990975121e3f4932487370e6c84a43a38426121c06880a722520082162cc39024a300203ec35d058a086c85183a300fa008406691d089c330e40998c0089b70114874405b80b6498a266c6bb0c861afa265c67b139112862508a34877f000427483be87bb0ed41ee44bb945227cc0f88a308953123c7cb4295a62e0a54390877488c7118c07444a59e9a4c52114c62f045103ee1c280fa880716a42f884030c05122e2cb89ce824b47540998f150f6642ec99885130aae0492243c0eb01d201bc05344838df6045c88e80a30156093c3d5806f03490b8e03b82e289030b6c0d5447385de2952238c38106ee4302233c72701d910de02a8088885703a486480ec877f02944e9402d877e00b2167c0a51471071623380a1150a07140eb8b7d225e10da0e2c1c51eea10da0e2c467086e10ac21b846716460284542853f076a0e442388b8908423c540e29137226a02f45c08099059e11dc9698aec88e33c1c21b446f8fea4cc2233cf2b086f3d4c50180a51d3e3d4c50180a1150a07545be80a5076a14fc2418c09171103561e180d484d31bdc88441418a620f72050c0a104d20504795842ba25e2df20a0c269086e05045018e9f0149050694d8f0d1af200040528a0b0c62283c506814114090dbe2c5928884d341f4134912f04d23d4c0508b3706de2f445e990b1100a3c640f88f0717b109a683e843725363d4c74f84ab014a286c2158a1f078209a221bcf530142285c0528495086e11469748bdd01660ddc0a7868d0222072421fd23d01c910de7a980a1142e07cc05244178496094495b43fb89d235fa197c10d01d5070e84c8a2481433d4c05083fb170214c4197853d07c62e145c184e9038620da1fdc36f065f02847a98a0303b2029460483fa81433d4c050841706de0f8c31482b120fa2cfc59d84e90cee14c41974417a0fa0ac459e40a19ea6028400080a51436287c20b842b21a210fa050c0a118123c2421b81d9087f0ac44f844378a760ecc1f78483086d02866048a1d01422fba21bc2b1168510ae5f4801d1445105e50e84d5216218a405e880510123c6437481f105a227c450c849b10ad0c0e34383031c410cbe23d8454828313a4302410b879a0b148ad835102820cbc227810a880314e434243fb87722e221f7c3b914450f76998929d0f650ee62998074865713a499d43238aaa3efc2878e32863317c42be40b5892a02d430c86130fb50bd615f83b92576121a152d20920ed0a7624a80b301d109de33086a30fca1f9c3ce8f190999095e1df90d884a744d408c8318845b1254059915681ff01dc0ce80fe8427033493b41f38d1a087a0d1c3790f2904ae08c81a6825338bc69b81811b5d00260049198821b01ec03980208093434402440d59e2a0a74439919b044202f4053905f0041030624d80ea80933d4c7838048815b03348b140878596043481c406584ae1d6a024c281009101761ca874b0fda1b72024c05d168201245a782bf13fe48ec1d6806522d24a947e484cb16ed01965a78b4113fe2d6c54081d3045901760248c031eba45a4051805d00ca03540698593032a03ac0d1817e80cb01941268b0a80cb01940248f5d0146300c88682770c120302032c04900ba3d74051916918060eb47e4817f0ab201c4075864504a501761d6806525d202b402e8a6d03a62c2a02ecf5d0146300c0248363008e05fc0388253049201740758645010d0306048817f0bce01c4129406580920d8c91d804700ca03045eb8a2117962a8c1c8830a81830124023923b06c601941098065072a03045588abd07624a3433c87671002489456a40c1872a02741e1854b17fe251c79f810307b604ac0948767182a3c5440086210c4a466c8e180c10ce607cc7214213947628bc11689d480cb1aa47ae91691bc60e2c13885510996182c70040499026064c03280491615019610983ad25d20194056424d85622bca109c04923f60c8c1098b4116622a041c7832a842729b41c882a50ece3c548cd8af3018a2c6a05fc3c31e2a20048cd927f017a049c86f9221042501260c990ed008e0c8c1d692e9015a3d740518c03009201945d08abd185a0f0461980c50c5210e40bf822100e209342f6898308f242a2032c32303a60192024c32300922e8455e82ef18650126024806595260ac45404049876e011c2a582f507ba2cc44828b8707224aac3b387691e7e040c78a88010e9604ac0948bb92336) (q (ReplayFast.packedGroup 6 0x176299852b139500be4e181d713e90046604800181fe02940008011005e3d4c50f402f812e03fc000839f014a030452c835b145a445c4f440118182025c00880a501fe01740f68f53024a027c07f809700ba3d4c1cf8fb5213a00bc1b2821d0dc500be04b805d1ea603fc05280110182049422686e301a240841b8861f005e024202ec0c10022029407f8f53024a017407d80c3038903ee07f80a500220304226907d01f600bc518813f140104962268a1b005e293a02ed07d01fe3d4c0608011014a017404fca2305ae27c202ec097078a3d5c19b907d01fe0294060844d002213a407d80a5089a027c02e40fb805e284a061c7a71439030607f85e9012f030405280ff012e030c7a98a1b0002208c525409781f603fc0618f530002029404b8125143d025e00880ff000202941c7812514a2160c3d9809713d220042638a2c824b14c4237801081f7004407f80c3000202942e380ff0186004405280fb0cba282a07dc01107860504061c01103ae030600880ff014a28d429882cf018609a204fc001014a100428a8a550cee026e3308486802303fc04f80112502029404d89d70002274c7a98faf138e0efc0a1409b81fe00040f24091814a11340008a55061211ec274845480bb00040528401089a27e44fd81391401004604f80ff0002029400889cb139e274c83e83b713860abc7a989c720fa270c4e583b713a6300c0c9810113923f4c1b186870996426415f8ce500ba2012008c09f01fe000405286f5079e034c2c98525024e41f47a9814f002203ec048809b1446286c50f89f10402285204dc0ff014a000409b809b149628d417a8a28813703fc0528001018207c43f988010136070c167409b81fe029400080c103e21fec3c387f30ea61e2c3008223059a04945288a2d076e10e485c8339057e0b5404d830d0f8e21c2092c1f10fe6200409281568447126c07480eb0132021485c89e682af42645134137946228f417a8a58818327f44fa82f513e502461d68c031fa206540bf80eb04520244266409f814a03fc09b809f08ee1b8c24580cf2062015c075409f826e03fc05284971ea60004371809f139e274c29e85310502108c4eb409f81fe0004052929b019e1004226903109a6027c02b80c11f7d04de83e80ff014a0004111832f02ae273c4e189d3026e0abe15489d682af053c07f80a509c611dc0ab82cd055e0ac44fc4223a0fa088a197c32f1396270c219c2b11389088e07f80a50002100411189cf138a274429883bf1121088e07f8001014a10040a7832f09ce12ec24d815781fe02940ab80ff09ce029411184a50866070c7a684a0886703fc21980ff2162135440280bd1e3203ac0f88622894b28041588a3c844700040528a07142627bc11184a503e1139e00080a509e512ee052844d097615742738a0913ee0ac4519432f829e0eb47ae91691f92028c2ac850509360cba282cf5307e61a1c1b185550a1e3efc74e867709e7283c51c82b113f9138e505847b1419027e1e08001014a10042ae87b31002224404f86c489a700040528a130846283a24bcf530142271a08ec1270239120694c8f31228511fe0eb92dc823b142c08e40ffa0fa03fa092c53902490e9e33e84e2859f0004167436d8a820e9a04bc1d7105d00460088096859b0074166425d84ba0db2085c1fb0215115e0ea86f0889b18c400f43fb838a2e1a00ec443003902960b280a4875f152c24b42d58a8e1a3a04bc019012d0b1605e907881ff44bc07f42698a7e13a413441ad835a09cc6b041ad8ef2397209ac481035903fe07f8135058a13a42798b59080e2d4a162c0ff1ea604d459b8f0716ba450c3fe878906e629dc29f913716aa14c42b0855d08fe0ebc082413581fe44dc7a98135023206dc05582c5075e0fea09ad137023206dc0558135058b101c41641359ea60dcc89b80ff026a3c1c22692ed023206dc16a85610f6a3c640f88abf058a021c127806f04a60d5c586444da5da2adc5e88c2f0a7e11321c3d185060b16e43374135a26e0e1c09a830501fe0dcc7a98457075f126c0418119036e142c1d781a7028a21a41b0445785aa04141fd92ee826b0c1407f913706e63d4c22b8105026a101c615413581063d4c89b80ff17a204d45fc8119036e142c0a281a688af2f4400a8c28860b0c142038305226e04640db80ab10590c1607f83731ea60c14041849b1e0e2afc5ec8c39023206dc28583af034e0cdc0a28c0106c20afc3bb92d2860b0dcc89b80ff060a14c416a810507f611fc2ae87b310023c1c55f8421a21230e2182cf07185d049623f812485ab14e429f8aba824b139c8aa40ff860a0b5489b8f531e0e141407f85311ea636b40eb853f024a1dbc3c485630ac211fc27284d30a31049622b80ff9ea636b41da81d70a7e2d0c2108f15023206dc781812701fe2cfc09284e9166a07dc0438337049e01bc129450596761cac5b744d3810604641d781a7066e144a182c2d5226e0dcc53d85311ea629cc2698a7f0a523c1c54185210cc236c453c83050202020c2828f4114e914a616a837309a629fc7838521020a101e08c849f01fe06dc20380a30f5514861b982d51ea629cc541801514f9134e16a8373226e29ec2988f5314e614e47838a83084611ec53e4457876a075c94c40ff823213fc2518f05036e06a40d38379014601bc07f43dd849e) (ReplayFast.packedGroup 6 0x150c2838fe30aee149461a80ff0cee03ec5d180f1185e4794202863f085903fe3d18a3d025e28f4278883c81cb000461d849d01ca2afc33b80f117460f0c22185430d92201c404880b0f421ba438c82d1184e03ec00f84f1025e20f207dc083111602f406880cd023a071a078c0010786110c2a18c3b0c521b24404880b0dd21c641688257184e049c0978507003e020c09540e5800230ec2a790911fc62e8c61383c10c520cb489340d5800230ec24e914f0841030e35586ad00450306344827104e6356a054c5430c52031423a40a78a964762052c119241644d427f849f09b602e40d381b701521eaa050c119094644d427f84bd105a1be40d48147014d027e0008a6c813b00041ac8b0a81230004612834717bd01f600092a880eb151c281405d80fa046a023c50d04f500c60008b0504022c62017d24b0d6900b619e92a2803b0004928401198660006000802d013e00b400e801103ae076407f800104262f74974817f21ca2702016c00101fe01d400e80011e1203fc00881d903ae0f4c219802e8023004400080158166084c04b8586802304fc07f80d501fe3d4c00e801101f6285a008c0ff00ba00b400886af003a450c00a87f303aa063a016c01d140e07545444011827e004400e80ff0002017406181f31871009e40a87e50fce20043a5913b0d89007604884f701220294016809f004e00740488f53014a00c41dc80c08063024405280b3092a04fc7a9801d014202747f380270616011c0728bc9179a14cc07880310bf609c41c140e5808e06bc09f8f53003a028404e8fe7004e0edc29e802d07960394078848503ee09b43d98337054903960168091014a0174050801d1ea62fcc5f78143037a2f843d98816808f04fc0488f53003a028404e8fe7004e0c2c02e802d0a7a2d0c59f8b35044e1212013c13f003a02447a980a5004e04fc00e80911ea602845ec85330a7a0294059802d0ac21ecc78a880103863f9c07885fb00ba125404f8bd521fa2a6425181bd008d009e27584f517aa050c5e7401d81220294016809f004e00741c78091068a0294059805d092a14f41db83e50ece1da44008f19224219c4072853303ee45c427284f50bf617bc234901d1589039604880a5003a0f943b7878900ba03940138ad715b6050c4128ac881cb024427b801d01220f943b787890aca11dc052853d0ed61b9c1a2838f1e7e187c30a88fd03061922050c0a10121009e00e838f01220d14052802d0a7e0ed48b9847f0ece02f493b80b3092a039c335805902fe337c1bb8026803b04fc00e409d83860242023c09108ae49fc8e18bfd024e498200ec01d0392024200ec02d0122029404f8091003a13dc0528abf01ca027461c8c01186a05040a187b3102e309a00ec02d012202943f18f5302ca00741d6861524b2011c30d866503d613dc60184b708c2379c71781a11c6105060168091014a14f404f8abf017e2c32048c01101fe04fc7a9809114460ee450b4091800200b404f813f012203fc0168015071e0edc95582e909021d9c4eb821714b1005609f800101fe28f451c8143146e0054519409181fe159c04840f986920962016c02d01fe035603a8000816b07cc228407583e61254228402d805a01d429e80ff138a0714000813f15120edc1a2805d18122a4454a8143040607da03ac02d1ea604fc03a8a9907723d4c01680750182000203ac075039201d429e802d000202d409f800118122afa05ac38f068a3cfc3148c0915ad01d607f802d0022275c299813f00ea272a016c02d016a03540a081c481ab03fc299813f00ea281a05ac02d016a0714000805d01aa050c07c88270ece1dbc78a878918122eec5d68157103903e6000813f18122e8a06ac00118122efa05ac02d01fe0044509402d9ea602d406a853301f20bbc000813f034a2fac5e98143005a13d45ed41a5816a050406ac2ef0d5e03fc7a9813f0586471c0d240b58a7e3d4c000813f05de302461a81e517de0e3c413834506161d9c0818c17024e02d405dc2b116e902d640091c30ce200040598619075202ec8e480b508e2044442180d483cb03fc23941438166123c0a141c98a6614f413f41c39e1202920d2ca1d228611ca0d0c0370805064e40591268187030c51e4143895210f40a1415788fa2eb47c98ac8828713f4202838d021a10ba0a0c2b507f904fe74f80008273015c0ad4137a07e0692092c1a10c95028660480a48123208c51e405d80ba028404880fb0002049474f8f530656485c54c412580020174050809101f63d4c90b80c18166030455240fb800207540ec8e9f1af22a62050c05d05fe0282061c1d503b22afa050c0011d3e028416984c50002155405980110da6030a072c823242e2afa061c0ff064600342de40a180023a7c02e81d903aa004455f8833029e300202ec0011d3e03fc02e8f530142285c00883ee81831854420884f0972323a050c09100ba03fc05084e9139619dc1e1845f2361028602e88228123000424a809080bb000402e8e9f000203fc0508d79138e075c50b40a18002028404fc0d30539025e0598495053a0154076409180024ba41bd837717ba02cc262868d20be072407281950076054202ec0011d3e00045ee8011092a01742d0829c80bb00045ee8f090166131407f829902460444048805d029e1a3421f81e6812314cc0eb83c30509))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2c3ab830f05160d6c05b81f305c2196c905413380920bfc067828500fa032c10b822902660dcc09d41338cf6451c099859d017a1d6444587a3060204aa067c049019644bc10b40cb8092032c17f8f53045220cc16740cb85e60b4409d80cf050a087c0658587002e0d6c05882b103e5033e2a880cf02a50c061b681a485e70b44024800f02750b4616882f3035e012417f83bb025a0d3411482bf06760fa413e8f6d06b60e042a58311061a1d543ac82310e3207cc0e380b1084a0c0405e824101c50c462a5835b05fe04b41dd867906221d643ab8719100e071c14b86c8869b012467181c285e7012405481d3231e0bfa168c0490da61b3417f86790d223d4c1144095812a1f0a14dc38505350b2e184883305a10a1e14382f30596350a12ec493205504c609781311559083e1b78ff880b70e84107834d00b619c47868e9f04ba003c04f91c3100a3c64128c24b248a06a2125c27b03e209b2107d1ab06a6086c02d8f0d078e0f847a5901106f641d489e80cd0bb218e41258251041e2124809434d80920af40e1405b8742016a092c36f1fe1016e13e805b024e049202dc40100b602f40928321055618f407580570dc5016e200805b024b1b8c20083551e1a2aa4068834c80b70d4c092845d0e32202c78f861f00b61b8a200c3cb1ead0ff61e590e6869b0f2c1a643c98b9e412a0c5c18b1baa3a140b98d428317062c6e681751a75062e0bb818b1a5d0cfe19f83450655046e08d866102550e4633c831e83f30e440fc83da871735e412b431da2662b32179c287059610646a242cb883a106c765429f82aa055c1ad8371065a0e4c2a48374850f350475e841f1d7d09de1a5883884d70bcc747422b845626d432b829e84cb062c6e2422b936a3ab42088d44841715648324207956e2e6c6158c290e0e2fe20eec7091d4d07361db826a827f0d2409f41b584f60e34178883303ed065e33b86ce808b01140764151892602d61b980b4827f150c33b84f104ed04d606d8134824b003c04f40f789e22052062c19d2019003e255800f018a03dc81840c59ec6028c055820b01ee40840ca80eb018a0c72018c1d90062075207bc0cf0455003e1cf81bb089e013c1cf9117079202ac12780b10146054400782cb04ca16442c4868303690316143839f029e00740628207206103168108687050e0e2c38b863d037e0f4c0ca819700be125400f849b03ba143c8d3871d1a9a39dc42f8ef8801f0f240629027039a003c81040c587920e7c29380f7204101fe09f82af018a0fea02ec495024900061f2833700fe017400083ef8102094a1f2c3e5003e0a641a38d7904d10f961a583491ea6095a1d2c3a519bd0efe2da85bb0c9d08be0378081045d0d663308268800300041ac424d80020932024c0010091007e000801e871700041c543b9800230621d6c001128d0ea600089d4871b00044ff438380022cc21b8c00115250d7e0008a1086b700045e0432f80023162196c00117290cae0008bca86470004607431f8002301a184c00117fd0bfe0008c1c85e300045bb42e98002312a16cc00115b10b560008c5485a3000461b42cf800231820eec00103b9077e00081de859b000456342c380022b3a15ac00115610abe0008aa2854b000455e4299800228ea142c00118750a060008c2c84ff0004612427b80022d02136c00117cd09a60008a2084b300045f8425780022f5a114c00117e9089e0008a568447000451742178002296a101c001148907de0008b4e83e700045bd41ed80022a020f5c00116e507a60008b6c83cf00045ad41e5800227aa0ecc0011639075e0008af283ab000457541c980022c120e2c0011615070e0008b208353000458c41a780022c520d2c00118bd06860008c148327000458d418f80022eca0c1c0011779055e0008bb882ab00045d041458002294a0a0c00115a904fe0008bec8277000456e412b8002313a091c001188d04760008c40823700045ef40ff80022eaa072c00116c9035689a8119010e1424051814505c6069a054c001187602a406a84fb187103560008c3b01aa2afc8488ba3015213942a18677247e201c4048c350f421ba40aa40d581aa0392078c7150f4220f2072c001185e30ec24e84c501e203fc091811b186a10242da87f10c8e039206acc3501aa28f409780a909ca04743d2871b04ae04ac5d140d58152139408e87a1100e0352091c001015230ec2b780f1024502a60008141157e04fc61c8c350a8203c46138c3b093a055c61783c309da19dc893880710121e8437484c9107a1474054812f09c22e8c09d8a3c82af03c46138c3508f2000461d849d027e30e40788c2709da3af20a0c00105e230ea09fc001092230ea078c0011876126407880fb157d03c607880010b3230ea095c0b304264ba42c390e51619048e61381231871046e6138c390236048e27680fb157e157c08ec001187620f409785091479046e00084ed01f62afc61d85710a46442440387a1107a04bc8a58a3c81e330e41e180f1032503fe08d803b008203b207dc0fb01fe046e05581b681ff048c07dc001187603ec82c8c3881f7000407d8c3b1f7a153c3c08f53095e28f45ec80ff079a20cc60040ff8a9e0c7c8b682d881f7000461d854f036e1fac0dc835f17b20ddc7ea8c01039a023c10581e9147a20cc61c40f1800230ec24c87190786) (ReplayFast.packedGroup 6 0xad405f81fb809204ea05fc6790d5e19841cb86d3005b02fc288851b0d6a00b43f941f984e216ac14782b70e7e1cf43ea87c10651075e284801e839f0bf4343800f02ca057409686d10ef506f6059801e83633a7c00f4161a1ea43f423484dd087621f20adc2db02c1008603c80710041042e02b923d203e056a009c00b0026022206cc10b0121006600c801301b1069e25384c08333181c048415f805e0d6a095c0b301d9048e08e8d5f04e235ba08ec26f04e6394a08dc6af00f9045613b89de82173a0c0d88e8081a7088c19c8268809f10d41438090802f003c7a9804f022a164c09380172122046c84880170216034c848801702ca41f40da829d067e01f41db83cf039e14dc2c98127023a0c8c0f887f310020724363861f23da0ab40af837b1f91047608e82d504b207c415f87f310021d4c363830d0c3e0bb208ec833040209b208dc2690532088c17a822682170b2c12b4105886208ac04840ff852a024207ec4d10a2e133a07dc5430cee13c43a140e5857a027a065c4f9012102fe1de83aa804f0d2427886770a86009a048c0bf1d3e02440658ab5020a02fc0728c23242e44dc51940e5812202fc3de827e8197024405f815104fd02fe04880cb020a003c05f8c1f184241f4848849d0b8a2d4c5cc805301f5032e06580911842032c0728091017e3d6c83e8b531732307c07e8c230a9a22940298c2681fb02441548677184e496c2e28ab481cb02440658c1f017e424455a907d03322d4a065c0bf093a1b447b69133078a075a05fc11d20fa024413f800f04620b32048c091226202fc3968090817f039406581d701fa02fc589921713c503f6065809101fa0e4c07f8ac5148642441a58ba900ea311207fc393019608840ac89cc81fb053c56440bf8196075c07280bf189a485c52340bf8a9603940658393042216b479f81cd0ece19dc78a80bf23b20a4c5d440e58122032c24e80e501aa075a072d14f0121032e08281a703f10246024809101fa046c04880fd068201241e9812b0726032a048d07d01ca01241e981bd02560e4c1018091059a0ed408580ff00020f6c3b48f1903e244dc08e410ba0fa0ac40724091837a07ec0858123012203fa101d07d01ca06f408281fb056203fa048c3b300920f4c0de812b072602448c98373059906f611a80490256080c1c982cd037a1cd417441bd809204ac1c98203059a0c2c07e8105076e0f4c1f283db0ece06f407f82ef024508d602481f907a63d4c1b98f2f051508c60cc80e484430e4c35783b707a6449c406877103f20f6c1f28f2f0a5a0c1a0fcc1050236053c07e411b820a046c0fc907d04420ac439b89f68443424439b8a0883f3046c0fc8105212241f40be8bad05622d9a0bec38f0cf20d041db86611062425428883df02fa43ba08dc67906820bf408283d30da60dcc7a9836302363a920fcc1051ea641f48488b7f05622ce20d3c5c5009106660cc82210ed220140df8105009204ac1cc90f701fa069c13f82b122e6000407f41a7857a069a0ccc221037e0414389927f024e20142a583c31ea608640fc82a921ee066436280fd0ce21724611839f222e2c4a0fcc7690e2606fc0828be1255607e47c98c4884433c640f882211e2a1d9c10c812b037e04140d78f5317c24aac61381f9073e08c407e9117162d088678c81f1037e041422183c3043204ac24e9059189a075c8da80d5003d0866898804883f32eb41d08c2683330edc0cc81f884230f4c1a583071e5e0fc450482ef1481066619b81f105620a343f980fd1e2a21d4961919b15e202f424e822125a6043c7974191825e04b458141598a8619dc1a581cc81fb03f4396831e81fb075c0ac8bf7063e04148488b8d056203f20acc00f020a0c7c368849d2266075a07ed07d168d017e02f8191033203f409e8278829b0edc0fc40fd9dde066421a81991dde0a1c190805f029a400c11a819104220b3c3998f7702b203f400c902106c640bc10c42cf8642017c0a68f79002e06420a6c19903223bbc190805f042210d42ee828701fa053413cc24f01d903f6093833702b2041407e84d90a6e15341668203063e3e5438a875707220c4a0ccc1910642017c0cc823b04f217e42a88f770e0509e6251819083af1a1c8668e2083233bbc0c8843503ae0c841088127066e0b3c13c82e8859f0c8434381d71dde064421a90cd1f7a04147104279874e0c7a0c8ceef0642017c0cc823b246e09e40ae925505f61f240c89091085a012432484632301075e777832108160a1c11d82fa830710e487d851e82a70edc154402f8cc20e5c35782d303ae05540a98347029e0cb416883e3059e00bc0c142d18da60cb41b186791d490a2e3698e0706e60e720ebc00f06e206fc0a9839f1d3e063c29a9287065a445c0eb415386e2152c33083970d5e0554369834705160d7c22381d30ed21c9479f8f190a6a187c359818f0bf6054a145c2cf051641f41c142cf8a6a44dc0c7428b82aa4a1c196824d04ab0d5c1f7421fa162064a0f9c14121620dc2016c679077a0cf415f88010ea600b43ad86c3061e0dc412a9144808f1b440234153892a192a099c6790611033e1c9839903cd032e091827f24ea0c7a050c0a1014901f602480cb042e3cac02480cf0196085c09982cf050a01f417f83e30276152c0d78229057e0a141c783b10cf244846ba8805100e)) (q (ReplayFast.packedGroup 6 0x41f424a849d00ca005c030807d05ce01fa001c49d00c201f429a8477087243c422983f9013206dc0dd85a106ee0dec07182ad0c6e000a03fc0cf056a0a9416181ed028214d430081f108723d4c3fc87fb055e1d343c38339057e114c04c826f05be06da032c49d01ba0bf403e806500fe005c05f407f8312127483e847700fe07ac1c184390efd01fe032849d01ba062417e807d03e21fcc400800f03e501960c4849d01ba0bf403e8535092a41f423b81bf035e0eec7b186e31ea644bc2a580990326007c06f812d073218040f887f30ff63c543c381c708a601fc21c82bf00ca055a06ec49d0dc63d4c897819301ba003c07282b48327018413e8faf043a0d9206ecf53031212740248477032603740af4193893a068415e81928313127424a8f53225e09b400f818906460af40d44189801e1c44161417f81ba04ea06fc1e903d607b41c180dd87860622049c01103420c2c0a0406180c203742d081b680c3018424d83cb07fa0a9c15690750c5a037c04984a301c602ac051884902fe067a06fc0e1226a408a049c017093a154c06f80e306fa024c804824e80c3005c24a849b093a0dec1c4825f04c2110438080e101ba02ac0dc80df01e6089431d80610aa61f0c25880fe80c3212403041fb87860edc15241c1a12a0ad20c4c4390311066e167815e821302040ce40b981722f7414e8f09092a02cc08481f722ae0c5c1588aee826b0e3c1cb8284823b04d476040df9f92096a046cecd1d82089c75740038c76126c00180df03f6386c0468d9b1ce2066c02b80e1023a422476b8f9f1ade1f74729411d9ce23b5c6c58e88811b000c0fd819b1c363b5c11b85db011a03846b78e53023a3a2480c83d92695023611d90348007038406f808d00b2176c119849b1c36366c6ec81c104ce0594040819d045e48dc744828905fa0f6400142679ade08dc141811d138629740b7823b1d11023607080df1dae366c70d8d6f1ce2376404685cb03821f1a034c02900d108467578ed705163b020fdcecd03f63aba104c44b04ea05f20f7c28f10b1077e7b087d081233aa46a080911d79073e14786fd03a63eaa0bec2b316a904d6757828d1a8d049e0ea856f05c5040e7a980b5020641f4093813516b22f541ca8219015219843b6907d16b207c435981df185504d624e816520421f8436891b3073e0f9c2bb83c502ba0d943718507096a01c471183111bba05b46a54127816a12740818127173e1b448d9839f07ce2a441e281cf1725049e0818165016a086483e83a1002e00545ac8bd501522aec61582670c0207c429a8c3d0fe64a1c30f8f1510022ff407983cb03720de41bd8799055a0da416241038206046424e902117ba06dc05585091b9204444458106820706c451c80b5862602d483e86cb1ea636b41e9854b02fa040c05e81110e1e007c0e992de82233d4c24e850901aa44d408c81351b92036c055836110d2041a081c49d01d603a401c81030a12046444582088207127407480a301d6018c2a583b51ea61c3c187801f22e607340818f3f0ece19c4093861f1e2a466c0f781010222135c08680ca83df06e41bc837706f640e4156824f00b237cc19a830282fb02d483e86cb1ea636b424e829d060244dc05e843d061e1e6c1088e16816b41f424e817d002a02d453f82b1152105f67a9907d0d960b242a381ef02fa42c44028f1905622de45b59245167d05f61db907d063a0b1c00b8373141e0c0c5c2817d17250b1e53f8acd0b1e0b1a0f7c6cb0592151c1db907d029e29fc56d8acd03e20ac43f98a9110021b1c535861f043a1e6486f837b03dd0b261648ad3002e2eda18ecadb002e2efa164d07d05910c4e10c849d20fa15b47a985770dfe141c284879b003e0c4c0e98e2286272b6c5698a7f1542198418e8601052a3bd41c38ef2861f41f40e9801f13fa00541588a0e84bb0c3c054424d880a141c12641df8bf602cc12e8bdc80070704001871d03bd0c466a4828d1d690c3e3008ae485e70bcc5d7415b81b6056a0eace151c320a2c704416983aa071200cc01902d1059e09f8167004d0c3606586a683f70adc76b40d381a60bfc14c402d8cf219841cb802c817f0e7c1e382b5213a07ec1d480bf060f3d4c15741fb9e9207ea180cbdd012e05fa133c267072a3f9a176c2ed05010bfe06983090676095a17dc70d02810a5e1df931884f74a1c13d409381260a5a0afc15f07f50a5e22c8440846b11b42e78235052e1f7a17acbdd0e3d0bce15882b285db41f4159c1e90566007c1a5849d076e08647a9905916de2cec5b580fb8cc203ea159c2ed16923cac59d834703d212748a78b6b05661cdc53d42ed81aa07a2078c46d01e21172135c26b1d090ba66988dff02ea3702171ce191c2e0adc70442e1807e041a168c06d1d790b3612781b6833b0b340ce808705c6028c0db42cf8da61b52166c2cd1e560d82166c19d204101a620580688597102c2f14091882a024215bc41301210a5623c8090851b1044048428b881e0242143c41b012109fe277809084f313b40484277883a024212cc41901210936249906c846b01441e44231914a0122115d0e30091006e247801a844f103404840d3867e034a111c02f07f5075612681d484430a7c1af4211875e466a060c26707ae030208dc11b0da5080e2a3814083f70abc10183a903f61abc89786d28407) (ReplayFast.packedGroup 6 0xbe7a9801d000203543fc87f31002004403e802d035e152c78f91c321ee4424339832b0cc241f40fb802f1d3e0c8c29a9021034204040c190d505821d1a017c00100fa19841cb8011075a19cc33a874d20420684080862105ca07d4372402d801e0ad401682ae803b00040088e9f003e000489780108003000478680490002016c0af907d1d3e0af400e87f31002087a00ec2510092070a000d07d0002000c02480a90da6079c00e83e5053200bc3f287f303e20a040598d7904ae19847d085fb0c9e47fc2ef830c805f000c02486d30002003c15288011e3e187c325864d0bbe17ec00e829907ca02a47a982570cc23e843fc86e70d4e032c2f681c4803b000c017400187a6000c0078049076e0004369801d0c9a193c30f85fb00620f94029805d0fe6200478f82030d8d014e1c983b707b63cfc3b48511240d00c61e980490da6007402983d30061014e001864f01da0414027850b0ec100761e9801100060074017c02f00630044037808707b900be07680ab01d602940438253062e0d5c0b4401d803a0f4c1f280310bbe0edc007802f03a61a9416c402f87a6000400f8d791e120a745ee8269071a1684158802e8063177c1e980490da6004400080030062007402980610c3e18cc2e9807503a6007c3ec80b317ba025c1df84b5008a031c0b0407587a60f940008393076e003c0a083a90a8e1b1c40288071e321b9c35a86a70a6a032c0a182c280c30f4c00080490da600c400e8053001e0f942ef80030c9617ec02e87f90dce01841d486a7019617b404f4061803a000c1e980490da6192c2fd805d0fe6200400881d31e3e007c0a2862917ba03cc1af405d87a600047d280538096074c00f8d7906b1012e007804a803b0f4c1f280010726012436983b70006003c00e83db017a1d9c3b48f151e32029c17d861f0c9617ec7d2804b8cc20c1a018c3d300a6004200ec00107260044007801d006205041d483710c520ac417d81ed01ba012c04f40318a9600740008393076e004402486d307ca0f6c79f81cd0ed2187c3388f190c9619342fd92c11f4a14d432d80c90062063c15882ec80630124369805d1af2175c0cd401d80020e4c1db801100920f2c077801d0a960f9440783db1e7e19ac3b3861f0436089495680ad04c21b4c1b4820d074a063200ec01100020e4c007801d0c3e0f9417d401d801e437c04f4011818201d40008061002200740498031077202e405b8323055207da018c54b016e00c405e82dd05e20764116839b05a900c600180b725a60a740184093814200440848092814301d400180110142051c09e824f01d203b403b83168143004406b80a08183003c04f800f056a050403a80010022425c4028f19016e07b40f8822d058501d60308075001e0dc40018011056207b4052c0b103a203b203ac01100ea46ec008816906ba0204001800f0906045c09b92d280eb0184008804900ea05a40af8081056207dc0f5870705e2024e20380a480eb3dd40084061802241f489b80de8023003c00882a505320c2483e813301be1a441c54011800600041c98011001e01242a380ff01ca01840e982b520fa03f41588221225a01d4059839b012501d607480cd0b0d018607f80110a8e033c0008393001e012403080fd01620ffc90f829f01a601d2030c0ff00020e4c00780c101260f9403040c1819e000c0598d7901a60d8c06040ff803e000c05980cf20a2003c5ee829d0b4210aa067d07d001e0124067838d05620884072801f042603fa067c0110a8e41f40008393001e012406780fd02360ac414f411b8426039407fc0b3000644b42c340fd801e07b41ba81f6819f00442a3907d0bf6000400780fd0fe620041f280cf038103f61c98fc50127003c191830b05850046008814500020e4c007809281cb0794000800f013e072443681c4819f000406781d303ee053419140cf8002033c18540e383ee07c419140df8002003c18482a505020b9c0f34053880e014a000c07d009202a40d28001001e04ec795821703a60bbc1ad83f10385000603e8049001e04ec054800103a6085c12a81c2800301f402481a5001e04ec06f8049045204d40d28003009202a4007813b0da600048b983a31c59037e177835a803b07ec007c89306e6053c00e8687001e046c1f281dc808b00fc02240dd82ca0bfc1a2814f055d03561a483430655009e5308a6f072e198401340bf817e061c33340bf80c60ba40b98264813b0f0c2a286c9100e20243d086e9099203f428e85fc813306b418d817c80a7014c905407f850e089c69f405381aa014c024814909fe1b4c7ff805b06aa40440d5836f045d014e0298357033a0d442b98049024a13fc001804e80cb0c4476440538ae6052427f84df0cfe4b1c79580491fae4a1474880ff01020272001c49d0092125423b800300a60694197835b00fa053c0bf40538006127424a907d00a601940a78f5306e620840da406588ee037a029c49d00ca000c24a807f00220a04029815480ff000c24e82b11ea6088a030c1f100c2053418440618ffe1dc43f98f15245a48bc1524003893a019483e806100fa033c00b8495093611dc03f800305020c8c185801f226a3cac070826d014a0be416a4003893a018403e907d013206840fb860103e2420c0014099893a018403e853508ee41f424a8065002e01fc7a9827b08ee))) (q (q (ReplayFast.packedGroup 6 0xe431c8231055640540178f5320fa0da4041803b06620a541034039803e3d4c1b483f50139002e7a98097003e024c1b483f500d9001e0528093000601940108097003e014c003800b007201040218199007a08c4064817902f601b41b482d3007e0204081403f807a111401f81ff1a710326704828d1a6502960498003012e03b481280a481631124139817c815f0da41fa8e82814b000c23340538006014a04ece8105163a1a046c0030f3610f418040838006020c25a808b808a2f740ed4083812e12cc1e98369000601b401a802d00ca18fc31c807d202a04947408e8f1d16390c7468e890b9a078c2d78651088a09c418c404b88d6012a040c3d3012e1634587406d9d020a3469d4029805209c404588590e5e1ca41448e690e824cbc15d823d010501a6014808b0dde01a201ec003023a01b401e8cff00ca027c0768045095a40140ed406d8006351c76082771dad01566de828b1b6d014e04f80648093000c032403f9a8e09c469c40318006018403a803100a600fc02a885d00ee00bc83e800301a6041c080806d014a012400f8f731d7a3b34727808104e204bc0be8295013901b602a80530092032c00f405580ee015413c802e80ab02cc0298031007e012400180e9016e35ac70b8055011201b411b823b1d0a02340d886191c9e0f6413789f4811b000c0298077006200fc02480e900aa0224036823b1d0a385c064817b02de02066dd8fcf1ba901b6001806100ea01b40188053007e012400180e900aa022405b803d00ee032483e8bdd1ea64ba47e7841703460d8a036c0770d0e0bf40018053007a018405b8635021203a402a8e171ad6014c024803d1cda3b2c14885cb042a02bc3988e4f0e82422415c83d91d0900f601e8003010100f603b802f04f201b40298049006200fc01e871f01620aac0018d8d05a22832036c053009200c401f803d0e3e02c415580a1011a04040648003019e09fc0368d8d151e0d3c5ce40cf80ee00ba058c00301b6018431f80b08143000c03a8060811b014c17a8030810318e403040778006029a029c00301da00c4022804f0166076a01ec05905ed00c60508003019e018431f8465007a007c0658031010100f6001804900fd00c600180cf08ca018403a80d302ca18e4018805300ee03a4122803d086d014e0b2848901b600e4001808d00a60224199805901ca0aac6c6802504e241f456f40538006023411f82470556363406a805310b20f6401b8b9b173a0a5475b40d59c9a361472f8e41046a397204ed07d14f901960308093012e016c1f48f530dc640847b684b5078a0d94038806480b702b4030809301c602fc02d80ef1571016e05680610126038c04b80bf01aa007c0788e23013a016a078c0ad005d035603080d50f35027604e8ec881df038c03080bf01aa3b2414a879b156d027603084e5025e19dc078809c80b7016c0978ab881c7388c030809701aa038c3cd801e81c7074c03080bf01aa41f47a98deb005e1e6c07080e315ae054c53e40e3852a3b22070c34b03a60f4c1db80ff01f62a7204cc3bf0811016e03080d520fa3d4c6f5802f0f3600ec0e98ad7027e2a7a01dcab916ae02a416b8c288017002c0904021813200b403e863f0042026404f805b01de3d4c01d405781c2156409c403b820a015c7e781950076038a02bc10500ae41f41669185060a069a071c3cd029606ca010c09901c60264016802081ff2b440e980a8804303bc31f809900b604140028099013e016c03a807d0c6a008406d80a380aa02560db80950b0d00860b2800501d2072c83e918523021a0c193852f0f86129c07f82ab014606e43f5802103460fcc1b48dcd0322299207fc059049d03be04c84b50ec206da04cc0990c7e0286001806e8133217432180918c7e013a041c3d91d0101b613f806d01050176050805c810709fc75e406f80de03fa03fc09100fe02060408d42806300c470b408181220a34755407785060262037c07704b201ba03bcebf044e3ab2037c0ff056e3aa2025c28307aa17040be404980de0204041819d0092148c025806120fa44dc0888077021618d4077811905c103be077808d0156040a03bc083226e0124291807703b6452a029c0531d0904461b58f5c82170124050802f010644dc02580770c921fc413c80fe81df018407780ff07b2014e0298e8282133b6476182591d9d040e12e8b0881ff3aac75e828b1d950006088800081fb093400040b5816a0002079c151000103be0938000808f011c00040e585420002071c1d700010386085800081bf0e8400040dd8a5a000206bc20b0001035637f800081a7372400040cfa0d60002066c659000103263e28000818f1a6c00040c18b32000205fc56d000102e64338000816f432c00040b18e720002056d133000102ae3f08000814f416400040a59f7a0002050c54d0001027e2b58000812f142400040938a0e0002043c501000101f6365800080eb1b4400040618aee000202ec5710001016e2b7800080a7089c74040498092012e070913480931e0400040319c2a089c704402f82060002016c4fb0001007601b8d8680230ba405f8d2c801f0fac7cc84c280030004008807d001e3a7c00e802f0062012c161802d0a6a07c435881ed0bf602c46bb901a8063000403e8011005e00c400e8e9f0cf23d4c83e8691049500c674f907d01c5) (ReplayFast.packedGroup 6 0x37c000801306d2000c8ed80048027000c00680eb01a2043a008c0230021002e00580df0006001400085ed06ce045405c802f0d0e0152005c003001a002c324400d802600140398085000e0004001810f001a0fdc1b480db0035004e00280730dc5001e00380490c7e00140098085002a37ec0028013002e109c035401780060014049842c802b011c0008369021e005400280731a6500560318013800e002e00280930006024403040078016385c0038021002600540ba8dc2802b001c6994013800e008400180ed01d6002c16d80230252004c0c08d328027000c00380eb01da002c02f82db01a600146928da7009a01a40128da4800f001c00c801708da000c00980e9000206f4001800b00c2387431c8e191c2e007400a921500ea0014042816b02ee36ac6fd80c50d32387a00ccd7b0027004c001800b017a007432480150c3e42da009c0050852036c03d8073010a000c0058061003a01d4025803500261c1400c8f288047000c075815b01d900760668004802741a44d88042801f013c005c0930009001e00180071a8200040758e1501da06f40b681791ba60b6c6dc4007800a024c00180071d7e3af400586931d8d002e00180071d7e00142168ebd00e602140058ec5001e0b4c0098f8509720fac7e68db91c9a00cc01d401380061a7c741400f8006002c7628655000a001c21685bf009201f4337400b8006001c75f86991d79001e00580050852001a005c0031d06003c10c800a801f000c7418ebd0d3a3b12005c5b3000a012431c8429001617542db86550c7e00e401182630219002e0018ebd0d2e3b1a003c003000e3934002842d00923aa400e82710c7e3b02003c003000a003c2164005800600140038031005a002a003c04500a600c400185eb0bce030c00380e901da01c404a40078026012431f8639008a00140038027047e036c00b8295007e16ac0ef8d9303f239a2013c005000601b4075803d0b56017469f80291d61001e0098045000a000c013806d01d6010412180d9000e015a009c0490c7e18e40228005000638547548ec11d8601440098e4d004e090c11c80eb1a820364735802b000e019a009c00500063aa42d48045000200dc0ef885908860a4c148801f1b2a39ac06d801280a3000c024863f1d8200147548075008a03b42358d69048a009c1418208807f366c2368ede804f0114122804900ea18fc00280031c9a394c01380db024611ac141817d016211146ae40278c723e6c00b4021800603b400081bc802708f406c8007830a05bc0bd803f05b634a2002c05b006201440298003000e012442e84ad0c920014013852e800f016c02880530062000c0038021000a03ac32484ad0bee14ba003c05b1ee600c40288003052e0264326800701ce0fb415180130011016e01884b517b9014e029803080a300c425a80030115011e001807500c9010669c828d1c95006e00b8e8300363a2a01dc5a501010096021804f04863e646c182eb097d004e00180be8017011c0328021042201bc04b801f03aa001c08280130082002c01d823b048200942d5805b00a23ab402ec44503bd01461458e690b9601440fc8295039d016e7548e6b006e07ba020c003020a01bc002804101b6027c051403b9b3236541458d92804f009c22d80e880270004018800700f2000c0b780130075009e00180210e3e17dc324401584560284001802700ba028401380a9002a2adc29a80011396016c7a98a9880b719847ac908b01ed0056050802700b60f0400a8a8880b70284013800300b6017602e8aba80b7028401380a920fa29dc1548047156d009e018800300020edc01389d7069602e456d86a50bbe058c537402787260edc0188003000241f405c802f008e3d4c00f8159004e03841548a7280ab19dc7474045800e00c2021c42f00fd005e0008055002e000c05f8001008601141cf83e7078a05743438197005e04c46f04043802e000c02d40278cc20e5c0b3401780ea009c00b80cf00ae3d4c27886770a8641f4023804318522f4c5ab85350692026a021c1d3076e0d2c3a18661153e053c02140578002015600f8047811a02cc07e8030808703cc83e8054802f009c03e80750002295461a81d315ae005c83e8056804f01f4000802700ee011c52a8c5d242e010a023c02707260004067815910463d4c50e402780ea000451b807d186a000c7a98bd30cc2029c618802701f2005c5ce4027946e485c55c400d9eba03040668083005e000400683f7093603a4076807b008e024c013820f04d6047c0db4027812603b40638523005e12fc0808fcf0112373c0978026811305c46e64083800203f400f4047800200341b4401b88da3642000c0831116011c00d80008107025c018408183fa3e04165406d8192385202cc0030255015e05d8bba80ab005c02a8b91175e2cb410088930169015600b82f30a6a0ac45a581e11ea62cf2022c0750159010e56b8823091a2fbc06e8c1680833b2476e828b1d69004e00980f500ad00ee6e9803b1ba1004e009817b03a900fe6e98d2f051a374201dc28b1bad00e608987ee802701546dc400b813a3a0a003c08d012e007c0018065000e01d47a98003015d001e0498003000a014c0528007095a01142048581064a14ba003c00300ca01d405280930006019404b8053005a001c005801301b60ccc04480d700b2)) (q (ReplayFast.packedGroup 3 0x1e006800301d603b4047801d0016001c8ca8249001241f47a99148800f02ac006800301d603b4047801d0016468c000919500b2007c003837f06ee004497d800507a20cc40c58087100641f48fa40078006003407580ed011e007400591a3232a001c00080151eae0164008801f249e04540094011801a00140008059003e0fd40498010802b17b4002400b800a024c00540139b9a05b469d400b8006003407580d10016043c00a400b8026002c001800d01d6000414d802300b2007a00ac0030026002c06f800d01da00043cc83f7002206f2009c00b01be000c00680ed000a000400983690436005418a8204802b) (q (ReplayFast.packedGroup 1 0x260238005000602e401780070002012431c8009010a01cc087836907ea024c2788e848013000c0074007800600340078047000a17b400380010b19) (ReplayFast.packedGroup 0 0x280010006001c004801f0126018431a80b3016d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31843 : (runProg 6 (evenMask 217) (s31843,get4 s31843 0) p31843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h99 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z920,Z4964,Z920,Z920⟩,⟨(R Z1736 u42 42),Z5661,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2754,(R Z7439 u80 80),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z184 72),Z4230,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1143 u88 88),Z5217,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2051 u56 56),Z6092,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3045,(R (R Z7688 u35 35) u99 99),Z3045,Z3045⟩⟩,⟨⟨Z459,Z4398,Z459,Z459⟩,⟨Z1368,(R (R Z5355 u20 20) u103 103),Z1368,Z1368⟩,⟨Z2273,(R (R Z6588 u35 35) u99 99),Z2273,Z2273⟩,⟨Z3413,(R Z7852 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z580,Z4568,Z580,Z580⟩,⟨(R u93 Z1490 93),Z5512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),Z7084,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z4986,Z970,Z970⟩,⟨(R Z1840 u35 35),(R Z5709 u103 103),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u63 Z2801 63),(R (R (R Z7459 u35 35) u80 80) u99 99),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4270 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1192,Z5241,Z1192,Z1192⟩,⟨(R Z2107 u42 42),(R Z6300 u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7724,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u78 Z502 78),Z4435,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1394,(R Z5410 u20 20),Z1394,Z1394⟩,⟨(R (R u45 Z2312 45) u61 61),Z6704,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3472⟩,⟨⟨Z607,Z4616,Z607,Z607⟩,⟨(R u93 Z1530 93),Z5537,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),Z7168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1029,(R Z5013 u103 103),Z1029,Z1029⟩,⟨(R Z1920 u103 103),Z5756,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2878 120),Z7494,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z315,Z4315,Z315,Z315⟩,⟨(R u29 Z1260 29),Z5268,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6384,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7771 u35 35) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z544,Z4490,Z544,Z544⟩,⟨(R u60 Z1420 60),Z5438,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2393 45),(R (R Z6848 u35 35) u99 99),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3547⟩,⟨⟨Z729,(R Z4921 u20 20),Z729,Z729⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5579,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2557 113),(R Z7296 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3765⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4198,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u93 Z1083 93),(R Z5195 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z5855,Z1963,Z1963⟩,⟨(R u60 Z2959 60),Z7564,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u72 Z392 72),(R Z4340 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1329,(R Z5314 u20 20),Z1329,Z1329⟩,⟨(R Z2240 u99 99),Z6520,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3327,(R (R Z7789 u35 35) u99 99),Z3327,Z3327⟩⟩,⟨⟨Z563,(R Z4522 u103 103),Z563,Z563⟩,⟨(R Z1461 u124 124),(R Z5465 u103 103),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R Z2458 u64 64),Z6952,(R Z2458 u64 64),(R Z2458 u64 64)⟩,Z3595⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4941 u20 20),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5615,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 Z2642 60),(R Z7397 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,Z4969,Z931,Z931⟩,⟨Z1761,Z5670,Z1761,Z1761⟩,⟨(R u120 Z2762 120),(R (R (R Z7444 u35 35) u80 80) u99 99),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z191,Z4235,Z191,Z191⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6176 u80 80),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7700 u35 35) u99 99),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4403,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1376,(R Z5364 u20 20),Z1376,Z1376⟩,⟨(R u106 Z2281 106),Z6612,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3427⟩,⟨⟨Z584,Z4583,Z584,Z584⟩,⟨(R u93 Z1497 93),Z5519,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z7092,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4072,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z981,Z4993,Z981,Z981⟩,⟨Z1860,(R Z5717 u103 103),Z1860,Z1860⟩,⟨(R u63 Z2807 63),(R Z7464 u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4280 u20 20),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R Z1196 u88 88),Z5248,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6320 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7733 u35 35) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z513,Z4447,Z513,Z513⟩,⟨Z1406,Z5421,Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R (R Z6755 u35 35) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R Z614 u80 80),(R Z4632 u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5545,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2528 49),(R Z7191 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1036 u88 88),(R Z5021 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,(R Z5766 u103 103),Z1940,Z1940⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7521 u64 64),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z325 u8 8),Z4322,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1287 93),Z5275,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u35 35),Z6408,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7775 u35 35) u64 64) u99 99),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z548,Z4494,Z548,Z548⟩,⟨(R u60 Z1429 60),Z5445,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2397 45),(R (R (R Z6855 u35 35) u64 64) u99 99),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3563⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4925,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R Z5590 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2577 49),(R (R Z7311 u35 35) u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4210,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u24 Z1096 24),(R (R Z5200 u20 20) u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1974 u110 110),Z5992,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u106 Z2989 106),(R (R Z7588 u35 35) u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4351,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1347,(R Z5321 u20 20),Z1347,Z1347⟩,⟨(R u60 Z2248 60),(R (R Z6536 u35 35) u99 99),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3335,(R (R (R Z7796 u35 35) u64 64) u99 99),Z3335,Z3335⟩⟩,⟨⟨Z568,Z4531,Z568,Z568⟩,⟨(R Z1465 u124 124),(R Z5473 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2466,(R (R Z7001 u35 35) u99 99),Z2466,Z2466⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4946 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5623,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2664,(R Z7406 u80 80),Z2664,Z2664⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4055,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,Z4974,Z936,Z936⟩,⟨Z1831,Z5678,Z1831,Z1831⟩,⟨(R u120 Z2772 120),(R Z7449 u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4248,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),Z5229,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u120 Z2070 120),Z6224,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u60 Z3056 60),(R (R (R Z7704 u35 35) u64 64) u99 99),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4422,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1383,(R (R Z5374 u20 20) u103 103),Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6636,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3460⟩,⟨⟨Z589,(R Z4592 u103 103),Z589,Z589⟩,⟨(R u29 Z1502 29),(R Z5524 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2515 113),(R (R Z7119 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,Z5000,Z986,Z986⟩,⟨(R Z1867 u99 99),(R Z5726 u103 103),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7470 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4292 u20 20),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u24 Z1203 24),Z5253,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2171 106),(R Z6336 u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R Z7737 u35 35) u99 99),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4462,Z522,Z522⟩,⟨Z1410,Z5426,Z1410,Z1410⟩,⟨(R u45 Z2331 45),(R Z6782 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4674,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1554 29),Z5553,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R (R Z7206 u35 35) u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4115,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),(R Z5030 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1947,(R Z5790 u103 103),Z1947,Z1947⟩,⟨(R u49 Z2895 49),(R (R Z7533 u35 35) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z332 72),Z4328,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1304,Z5283,Z1304,Z1304⟩,⟨(R Z2214 u35 35),Z6424,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u120 Z3310 120),(R (R Z7779 u35 35) u99 99),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z555,Z4507,Z555,Z555⟩,⟨Z1442,Z5452,Z1442,Z1442⟩,⟨(R u109 Z2421 109),(R Z6932 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3570⟩,⟨⟨(R Z776 u77 77),(R Z4929 u103 103),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1604 u127 127),Z5599,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2590 49),(R (R Z7353 u35 35) u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4215,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1108 24),Z5208,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1999 u35 35),Z6016,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2999,(R (R Z7600 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z408 1),Z4370,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,(R Z5330 u20 20),Z1354,Z1354⟩,⟨(R u60 Z2252 60),Z6552,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3357,Z7806,Z3357,Z3357⟩⟩,⟨⟨Z572,Z4536,Z572,Z572⟩,⟨(R u29 Z1477 29),(R Z5482 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7009,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3619⟩,⟨⟨Z883,Z4953,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),(R Z7415 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z960 u20 20),Z4981,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1835,Z5693,Z1835,Z1835⟩,⟨(R u120 Z2776 120),(R (R (R Z7455 u35 35) u80 80) u99 99),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z247,(R Z4260 u20 20),Z247,Z247⟩,⟨Z1174,Z5236,Z1174,Z1174⟩,⟨(R u72 Z2074 72),Z6264,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3066 60),(R Z7711 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4430,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1390,(R Z5385 u20 20),Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z6664,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3465⟩,⟨⟨Z599,Z4603,Z599,Z599⟩,⟨(R u29 Z1509 29),Z5532,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2519 113),(R (R Z7139 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4087,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1019,Z5006,Z1019,Z1019⟩,⟨(R u45 Z1873 45),Z5741,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2871 120),(R Z7484 u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4306 u20 20),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R Z5260 u103 103),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1226 u8 8) u20 20) 24) u56 56)⟩,⟨(R u106 Z2182 106),Z6360,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3183 u61 61),Z7749,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z539,Z4476,Z539,Z539⟩,⟨Z1414,Z5433,Z1414,Z1414⟩,⟨(R u45 Z2383 45),(R (R Z6797 u35 35) u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4687,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1564 29),(R Z5561 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2553 113),(R (R Z7257 u35 35) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4192 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z5045,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1954,Z5809,Z1954,Z1954⟩,⟨Z2942,(R (R Z7537 u35 35) u99 99),Z2942,Z2942⟩⟩,⟨⟨(R Z352 u103 103),Z4335,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R Z2236 u99 99),(R (R Z6500 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3319,(R (R Z7783 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z559,Z4516,Z559,Z559⟩,⟨Z1450,Z5458,Z1450,Z1450⟩,⟨Z2450,(R Z6943 u80 80),Z2450,Z2450⟩,Z3578⟩,⟨⟨Z796,(R Z4937 u20 20),Z796,Z796⟩,⟨(R u24 Z1623 24),Z5606,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2612 113),(R (R Z7365 u35 35) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4220,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1128,Z5212,Z1128,Z1128⟩,⟨Z2031,Z6064,Z2031,Z2031⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7628,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4381,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R Z5342 u20 20),Z1358,Z1358⟩,⟨(R u60 Z2262 60),(R (R Z6572 u35 35) u99 99),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3378,Z7828,Z3378,Z3378⟩⟩,⟨⟨Z576,Z4555,Z576,Z576⟩,⟨(R u93 Z1485 93),Z5497,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R Z7068 u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3635⟩,⟨⟨(R Z905 u20 20),Z4957,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1712,Z5654,Z1712,Z1712⟩,⟨Z2731,(R Z7434 u80 80),Z2731,Z2731⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z921,Z4966,Z921,Z921⟩,⟨(R Z1737 u42 42),Z5663,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2755 u56 56),(R Z7440 u80 80),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u72 Z185 72),Z4231,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1144 u88 88),Z5220,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6132,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7697 u35 35) u99 99),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z473,Z4399,Z473,Z473⟩,⟨Z1369,(R Z5357 u20 20),Z1369,Z1369⟩,⟨Z2275,(R (R Z6592 u35 35) u99 99),Z2275,Z2275⟩,Z3417⟩,⟨⟨Z581,Z4570,Z581,Z581⟩,⟨(R u93 Z1492 93),(R Z5513 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R (R Z7086 u35 35) u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4068,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,Z4989,Z972,Z972⟩,⟨Z1855,Z5711,Z1855,Z1855⟩,⟨(R u63 Z2802 63),(R (R (R (R Z7460 u35 35) u64 64) u80 80) u99 99),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4272 u20 20),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1193,Z5242,Z1193,Z1193⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6308 u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7730,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4436,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1395,Z5418,Z1395,Z1395⟩,⟨(R u109 Z2318 109),(R Z6708 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3473⟩,⟨⟨Z611,(R Z4627 u103 103),Z611,Z611⟩,⟨(R u93 Z1531 93),Z5540,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),(R Z7169 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4098,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1030,Z5015,Z1030,Z1030⟩,⟨Z1924,Z5759,Z1924,Z1924⟩,⟨(R u120 Z2880 120),(R (R Z7513 u35 35) u99 99),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z317,Z4316,Z317,Z317⟩,⟨Z1278,(R Z5269 u103 103),Z1278,Z1278⟩,⟨(R (R u106 Z2188 106) u110 110),Z6388,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7772 u35 35) u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,Z4491,Z545,Z545⟩,⟨(R u60 Z1423 60),Z5441,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6849 u35 35) u99 99),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3548⟩,⟨⟨Z747,Z4922,Z747,Z747⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5587,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2558 113),(R (R (R Z7298 u35 35) u80 80) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3767⟩⟩,⟨⟨⟨Z141,Z4202,Z141,Z141⟩,⟨(R u93 Z1088 93),(R Z5196 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1969,(R Z5972 u80 80),Z1969,Z1969⟩,⟨(R u60 Z2961 60),(R Z7565 u64 64),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4346,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1330,(R Z5315 u20 20),Z1330,Z1330⟩,⟨(R Z2241 u99 99),Z6524,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3328,(R (R (R Z7790 u35 35) u64 64) u99 99),Z3328,Z3328⟩⟩,⟨⟨Z564,(R Z4523 u103 103),Z564,Z564⟩,⟨(R Z1462 u124 124),Z5467,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2459 u64 64),Z6987,(R Z2459 u64 64),(R Z2459 u64 64)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4942 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),(R Z5617 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7400 u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4970,Z932,Z932⟩,⟨Z1818,(R Z5672 u103 103),Z1818,Z1818⟩,⟨(R u120 Z2763 120),(R Z7445 u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z194,Z4236,Z194,Z194⟩,⟨(R u24 Z1149 24),Z5225,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2067,Z6180,Z2067,Z2067⟩,⟨(R Z3051 u127 127),(R (R Z7701 u35 35) u99 99),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z488,Z4404,Z488,Z488⟩,⟨Z1380,(R Z5368 u20 20),Z1380,Z1380⟩,⟨(R u106 Z2283 106),Z6616,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3434⟩,⟨⟨Z585,Z4584,Z585,Z585⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5521,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2512 113),Z7093,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z983,(R Z4994 u103 103),Z983,Z983⟩,⟨Z1864,Z5719,Z1864,Z1864⟩,⟨(R Z2810 u56 56),(R Z7466 u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4284 u20 20) u103 103),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R Z1197 u88 88),Z5249,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6324 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7734 u35 35) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z517,Z4450,Z517,Z517⟩,⟨Z1407,Z5422,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z6757,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3495⟩,⟨⟨(R Z616 u80 80),(R Z4642 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),Z5546,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7193 u35 35) u80 80) u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4103,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),Z5023,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z5774,Z1943,Z1943⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7522 u35 35) u99 99),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R u72 Z328 72),Z4324,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1292 93),(R Z5277 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u35 35),Z6412,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u120 Z3304 120),(R (R Z7776 u35 35) u99 99),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z550,Z4495,Z550,Z550⟩,⟨(R u60 Z1432 60),(R Z5446 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6862 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3564⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4926,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2579 49),Z7330,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4211,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u24 Z1098 24),(R Z5202 u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1976 u110 110),(R (R Z5996 u35 35) u99 99),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2990,(R (R Z7597 u35 35) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4352,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1348,(R Z5322 u20 20),Z1348,Z1348⟩,⟨Z2249,Z6540,Z2249,Z2249⟩,⟨Z3339,Z7797,Z3339,Z3339⟩⟩,⟨⟨Z569,Z4532,Z569,Z569⟩,⟨(R u29 Z1471 29),Z5475,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2467,(R (R Z7002 u35 35) u99 99),Z2467,Z2467⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4947 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5626 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 Z2667 120),(R Z7407 u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z957 u20 20),Z4977,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1832,(R Z5681 u103 103),Z1832,Z1832⟩,⟨(R u120 Z2773 120),(R (R Z7452 u64 64) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4254 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1158 24),Z5230,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u72 Z2071 72),(R Z6236 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z3060 60),Z7705,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u106 Z495 106),Z4426,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1384,(R Z5376 u20 20),Z1384,Z1384⟩,⟨(R u45 Z2298 45),Z6644,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3462⟩,⟨⟨Z591,Z4599,Z591,Z591⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R (R Z7128 u35 35) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z5002,Z988,Z988⟩,⟨(R Z1868 u99 99),(R Z5727 u103 103),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u120 Z2867 120),(R (R Z7473 u64 64) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4294 u20 20),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5256,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨(R u106 Z2176 106),(R Z6340 u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7738 u35 35) u99 99),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4463,Z531,Z531⟩,⟨Z1411,Z5429,Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R (R (R Z6784 u35 35) u80 80) u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3503⟩,⟨⟨(R u78 Z714 78),Z4675,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1555 29),Z5554,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),(R (R Z7239 u35 35) u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),(R Z5031 u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,(R Z5794 u103 103),Z1948,Z1948⟩,⟨(R u49 Z2907 49),(R (R Z7534 u35 35) u99 99),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z334 72),Z4330,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1307,(R Z5286 u103 103),Z1307,Z1307⟩,⟨(R Z2215 u35 35),Z6432,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7780 u35 35) u99 99),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z556,Z4508,Z556,Z556⟩,⟨Z1444,Z5454,Z1444,Z1444⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6936 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3572⟩,⟨⟨Z783,Z4931,Z783,Z783⟩,⟨Z1606,(R Z5600 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z7362 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4216,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1111 24),Z5209,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2001,Z6020,Z2001,Z2001⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7604 u35 35) u64 64) u99 99),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4374,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,(R Z5335 u20 20),Z1355,Z1355⟩,⟨(R u60 Z2259 60),Z6560,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3359,(R Z7811 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z573,Z4546,Z573,Z573⟩,⟨(R u29 Z1478 29),(R Z5483 u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7017,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3620⟩,⟨⟨Z900,Z4954,Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5641,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7419 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,Z4982,Z967,Z967⟩,⟨Z1836,Z5696,Z1836,Z1836⟩,⟨Z2777,(R (R (R Z7456 u35 35) u80 80) u99 99),Z2777,Z2777⟩⟩,⟨⟨Z257,(R Z4262 u20 20),Z257,Z257⟩,⟨Z1186,Z5237,Z1186,Z1186⟩,⟨(R u120 (R u72 Z2075 72) 120),Z6268,(R u120 (R u72 Z2075 72) 120),(R u120 (R u72 Z2075 72) 120)⟩,⟨(R u60 Z3067 60),Z7714,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z499,Z4431,Z499,Z499⟩,⟨Z1391,(R (R Z5392 u20 20) u103 103),Z1391,Z1391⟩,⟨(R u45 Z2305 45),Z6680,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3467⟩,⟨⟨Z600,Z4604,Z600,Z600⟩,⟨(R u93 Z1527 93),Z5533,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2521 113),(R (R Z7140 u35 35) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4088,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z5007,Z1023,Z1023⟩,⟨(R u109 Z1905 109),Z5745,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2872 120),(R (R Z7485 u64 64) u80 80),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4307 u20 20),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),Z5262,(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u20 20) 24) u56 56)⟩,⟨(R (R u106 Z2183 106) u110 110),Z6364,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3207 u110 110),(R Z7753 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z541,Z4479,Z541,Z541⟩,⟨Z1416,Z5434,Z1416,Z1416⟩,⟨(R u45 Z2384 45),(R (R Z6830 u35 35) u99 99),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3540⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4702,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1565 29),(R Z5564 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2554 113),(R (R Z7258 u35 35) u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4194,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z5049,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R Z5823 u103 103),Z1957,Z1957⟩,⟨Z2946,(R (R (R Z7538 u35 35) u64 64) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u72 Z380 72),Z4336,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1323,Z5301,Z1323,Z1323⟩,⟨(R Z2237 u99 99),Z6504,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3320,(R (R Z7785 u35 35) u99 99),Z3320,Z3320⟩⟩,⟨⟨Z560,Z4518,Z560,Z560⟩,⟨Z1451,Z5459,Z1451,Z1451⟩,⟨Z2453,Z6948,Z2453,Z2453⟩,Z3589⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4938 u20 20),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1629 u64 64),(R Z5609 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7367 u35 35) u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3820⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4222 u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1139,Z5213,Z1139,Z1139⟩,⟨Z2032,(R (R Z6068 u35 35) u99 99),Z2032,Z2032⟩,⟨(R u60 Z3009 60),(R Z7629 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4382,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,(R Z5347 u20 20),Z1359,Z1359⟩,⟨(R u106 Z2269 106),(R (R Z6576 u35 35) u99 99),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3382,(R Z7847 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z577,Z4556,Z577,Z577⟩,⟨(R u93 Z1486 93),Z5501,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7073 u35 35) u80 80) u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3637⟩,⟨⟨(R Z906 u20 20),(R Z4958 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1731,(R Z5655 u103 103),Z1731,Z1731⟩,⟨Z2734,(R (R (R Z7435 u35 35) u80 80) u99 99),Z2734,Z2734⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,Z4967,Z923,Z923⟩,⟨(R u106 Z1749 106),Z5666,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2756 u56 56),(R Z7441 u80 80),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u72 Z186 72),Z4232,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1145 u88 88),Z5222,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z6136 u35 35) u99 99),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7698 u35 35) u99 99),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4401,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,⟨Z1370,(R Z5358 u20 20),Z1370,Z1370⟩,⟨Z2277,(R (R Z6596 u35 35) u99 99),Z2277,Z2277⟩,Z3422⟩,⟨⟨Z582,Z4571,Z582,Z582⟩,⟨(R u93 Z1493 93),Z5515,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),Z7088,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z4070,Z35,Z35⟩,⟨Z979,Z4991,Z979,Z979⟩,⟨Z1857,Z5712,Z1857,Z1857⟩,⟨(R u63 Z2804 63),(R Z7461 u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4274 u20 20),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1194,Z5245,Z1194,Z1194⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6312 u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7731 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R Z4438 u103 103),(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1396,Z5419,Z1396,Z1396⟩,⟨(R u109 Z2319 109),(R Z6749 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3488⟩,⟨⟨(R Z612 u80 80),(R Z4628 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5542,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2526 49),(R Z7188 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4099,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,Z5016,Z1031,Z1031⟩,⟨Z1936,(R Z5762 u103 103),Z1936,Z1936⟩,⟨(R u120 Z2883 120),Z7517,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z320,Z4318,Z320,Z320⟩,⟨(R u93 Z1281 93),Z5271,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7773 u35 35) u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z546,Z4492,Z546,Z546⟩,⟨Z1425,Z5443,Z1425,Z1425⟩,⟨(R u45 Z2395 45),(R (R Z6850 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3550⟩,⟨⟨Z748,Z4923,Z748,Z748⟩,⟨(R u93 Z1580 93),Z5588,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z7300 u80 80),Z2575,Z2575⟩,Z3769⟩⟩,⟨⟨⟨Z156,Z4203,Z156,Z156⟩,⟨Z1091,(R Z5197 u20 20),Z1091,Z1091⟩,⟨(R Z1971 u110 110),Z5976,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u106 Z2978 106),(R Z7566 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4347,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1333,(R Z5316 u20 20),Z1333,Z1333⟩,⟨Z2242,Z6525,Z2242,Z2242⟩,⟨Z3331,(R (R (R Z7793 u35 35) u64 64) u99 99),Z3331,Z3331⟩⟩,⟨⟨Z565,(R Z4524 u103 103),Z565,Z565⟩,⟨(R Z1463 u124 124),Z5468,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2460 u64 64),(R (R Z6992 u35 35) u99 99),(R Z2460 u64 64),(R Z2460 u64 64)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4943 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z5619,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u120 Z2660 120),(R (R (R Z7402 u35 35) u80 80) u99 99),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z4971 u103 103),Z933,Z933⟩,⟨Z1829,Z5674,Z1829,Z1829⟩,⟨(R u120 Z2764 120),(R Z7446 u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4246,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1151 24),Z5226,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u120 Z2068 120),Z6192,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u60 Z3054 60),(R (R Z7702 u35 35) u99 99),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u106 Z489 106),Z4414,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1381,(R Z5371 u20 20),Z1381,Z1381⟩,⟨Z2286,Z6620,Z2286,Z2286⟩,Z3437⟩,⟨⟨Z587,(R Z4589 u103 103),Z587,Z587⟩,⟨Z1500,Z5522,Z1500,Z1500⟩,⟨(R u113 Z2513 113),Z7100,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4078,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z984,Z4996,Z984,Z984⟩,⟨(R Z1865 u99 99),Z5720,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u120 Z2817 120),(R (R Z7467 u64 64) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4290 u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1198 u88 88),(R Z5250 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2164 106),(R Z6328 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7735 u35 35) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z518,Z4451,Z518,Z518⟩,⟨Z1408,(R Z5423 u103 103),Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6768,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩,⟨⟨(R Z617 u80 80),(R Z4643 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5549,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2531 49),(R Z7195 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z5024,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1945,Z5777,Z1945,Z1945⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z7531 u35 35) u99 99),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R u72 Z329 72),Z4326,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1293 93),Z5279,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R (R Z6416 u35 35) u99 99),Z2212,Z2212⟩,⟨(R u120 Z3305 120),(R (R Z7777 u35 35) u99 99),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z551,Z4496,Z551,Z551⟩,⟨Z1440,Z5448,Z1440,Z1440⟩,⟨(R u109 Z2409 109),Z6867,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3566⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4927,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),Z5596,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2586 49),(R (R Z7344 u35 35) u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4212,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u24 Z1099 24),(R Z5203 u20 20),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1987,Z6004,Z1987,Z1987⟩,⟨(R u106 Z2991 106),(R (R Z7598 u35 35) u99 99),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4362,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1349,(R Z5327 u20 20),Z1349,Z1349⟩,⟨(R u60 Z2250 60),Z6541,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3351,Z7798,Z3351,Z3351⟩⟩,⟨⟨Z570,Z4534,Z570,Z570⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2469,(R (R Z7003 u35 35) u99 99),Z2469,Z2469⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4950 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2673 120),(R Z7408 u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z958 u20 20),Z4979,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1833,(R Z5682 u103 103),Z1833,Z1833⟩,⟨(R u120 Z2774 120),(R (R (R Z7453 u35 35) u80 80) u99 99),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4256 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1161,Z5233,Z1161,Z1161⟩,⟨(R u120 (R u72 Z2072 72) 120),Z6252,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u60 Z3061 60),Z7706,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u78 Z496 78),Z4427,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1385,(R Z5377 u20 20),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z6648,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3463⟩,⟨⟨Z593,Z4600,Z593,Z593⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z7137 u35 35) u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4083,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1017,Z5003,Z1017,Z1017⟩,⟨(R Z1869 u99 99),(R Z5730 u103 103),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u120 Z2868 120),(R Z7479 u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4295 u20 20),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z5258,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u106 Z2177 106),(R Z6344 u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R (R Z7740 u35 35) u64 64) u99 99),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z533,Z4470,Z533,Z533⟩,⟨Z1412,Z5431,Z1412,Z1412⟩,⟨(R u45 Z2337 45),(R Z6786 u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3505⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4676,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z5557,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2551 113),Z7241,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4190 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R Z5034 u103 103),Z1042,Z1042⟩,⟨Z1949,Z5802,Z1949,Z1949⟩,⟨(R u113 Z2921 113),(R (R Z7535 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z340,Z4331,Z340,Z340⟩,⟨Z1311,(R Z5287 u103 103),Z1311,Z1311⟩,⟨Z2219,Z6440,Z2219,Z2219⟩,⟨Z3317,(R (R (R Z7781 u35 35) u64 64) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z557,Z4514,Z557,Z557⟩,⟨Z1445,Z5455,Z1445,Z1445⟩,⟨Z2435,(R Z6938 u80 80),Z2435,Z2435⟩,Z3574⟩,⟨⟨Z784,Z4932,Z784,Z784⟩,⟨(R u24 Z1614 24),Z5602,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u113 Z2603 113),(R (R Z7363 u35 35) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3811⟩⟩,⟨⟨⟨Z176,Z4218,Z176,Z176⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨(R Z2003 u35 35),(R Z6044 u80 80),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7614,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4377,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5338 u20 20),Z1356,Z1356⟩,⟨Z2260,Z6564,Z2260,Z2260⟩,⟨Z3372,(R Z7816 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z574,Z4547,Z574,Z574⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5486 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2485 u80 80) u110 110),Z7039,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3632⟩,⟨⟨Z901,Z4955,Z901,Z901⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5645,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2713 113),(R Z7421 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4064,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z968,(R Z4983 u103 103),Z968,Z968⟩,⟨Z1837,Z5700,Z1837,Z1837⟩,⟨Z2785,(R (R (R Z7457 u35 35) u80 80) u99 99),Z2785,Z2785⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4266 u20 20),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1187,Z5238,Z1187,Z1187⟩,⟨(R u120 (R u72 Z2076 72) 120),Z6284,(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u60 Z3068 60),Z7716,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u106 Z500 106),Z4432,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1392,(R Z5403 u20 20),Z1392,Z1392⟩,⟨(R u45 Z2306 45),Z6693,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3469⟩,⟨⟨Z605,Z4614,Z605,Z605⟩,⟨(R u93 Z1528 93),(R Z5534 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2522,(R (R Z7142 u35 35) u99 99),Z2522,Z2522⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4090 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,Z5010,Z1024,Z1024⟩,⟨(R u109 Z1906 109),(R Z5753 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2874 120),(R Z7486 u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z300,(R Z4308 u20 20),Z300,Z300⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6368 u35 35) u99 99),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3208 u110 110),(R (R Z7769 u35 35) u99 99),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z542,Z4480,Z542,Z542⟩,⟨(R u60 Z1417 60),(R Z5435 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6832,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3545⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4703,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5572,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2555 113),(R (R Z7259 u35 35) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4195,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z5193 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R Z5826 u103 103),Z1960,Z1960⟩,⟨(R u60 Z2947 60),Z7547,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4338 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨Z2238,Z6508,Z2238,Z2238⟩,⟨Z3323,(R (R (R Z7786 u35 35) u64 64) u99 99),Z3323,Z3323⟩⟩,⟨⟨Z561,Z4519,Z561,Z561⟩,⟨Z1453,Z5462,Z1453,Z1453⟩,⟨(R Z2456 u64 64),Z6949,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3591⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4939 u20 20),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1639,Z5611,Z1639,Z1639⟩,⟨(R u113 Z2616 113),(R Z7376 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3823⟩⟩,⟨⟨⟨Z181,(R Z4223 u103 103),Z181,Z181⟩,⟨Z1140,(R Z5214 u103 103),Z1140,Z1140⟩,⟨Z2035,Z6084,Z2035,Z2035⟩,⟨(R u63 Z3018 63),Z7630,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4384,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R Z5352 u20 20),Z1360,Z1360⟩,⟨(R u106 Z2270 106),(R (R Z6580 u35 35) u99 99),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3385,Z7849,Z3385,Z3385⟩⟩,⟨⟨Z578,(R Z4560 u103 103),Z578,Z578⟩,⟨(R u93 Z1488 93),Z5510,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),(R (R Z7081 u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3639⟩,⟨⟨(R Z907 u20 20),Z4960,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1733 u42 42),Z5657,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2742,(R Z7436 u80 80),Z2742,Z2742⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,Z4968,Z930,Z930⟩,⟨(R u106 Z1753 106),Z5667,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2757 u56 56),(R (R Z7443 u64 64) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z187,Z4234,Z187,Z187⟩,⟨(R Z1147 u88 88),Z5223,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6156,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7699 u35 35) u99 99),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4402,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1374,(R Z5363 u20 20),Z1374,Z1374⟩,⟨(R u106 Z2279 106),(R (R (R Z6600 u35 35) u64 64) u99 99),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3424⟩,⟨⟨Z583,Z4572,Z583,Z583⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),Z7089,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4071,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,Z4992,Z980,Z980⟩,⟨Z1859,Z5715,Z1859,Z1859⟩,⟨(R u63 Z2805 63),(R Z7463 u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4278 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1195 u88 88),Z5247,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z6316 u35 35) u80 80) u99 99),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7732 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z512,Z4446,Z512,Z512⟩,⟨Z1404,Z5420,Z1404,Z1404⟩,⟨(R u109 Z2320 109),Z6753,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3489⟩,⟨⟨(R Z613 u80 80),(R Z4631 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1533 93),(R Z5543 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),(R Z7189 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4100,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1035,Z5019,Z1035,Z1035⟩,⟨Z1937,(R Z5763 u103 103),Z1937,Z1937⟩,⟨(R u120 Z2887 120),Z7519,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R Z321 u8 8),Z4320,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1286 93),Z5272,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6396,Z2199,Z2199⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7774 u35 35) u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,Z4493,Z547,Z547⟩,⟨(R u60 Z1426 60),Z5444,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6851 u35 35) u99 99),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3555⟩,⟨⟨Z750,Z4924,Z750,Z750⟩,⟨(R u93 Z1581 93),Z5589,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z7305 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4206,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1095,(R Z5198 u20 20),Z1095,Z1095⟩,⟨(R Z1972 u110 110),Z5988,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2979,Z7581,Z2979,Z2979⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4350,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1346,(R Z5317 u20 20),Z1346,Z1346⟩,⟨Z2247,Z6528,Z2247,Z2247⟩,⟨Z3333,(R (R Z7794 u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z566,Z4530,Z566,Z566⟩,⟨(R Z1464 u124 124),Z5471,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2461 u64 64),Z6994,(R Z2461 u64 64),(R Z2461 u64 64)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4944 u20 20) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5620,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u120 Z2661 120),(R Z7404 u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,Z4973,Z934,Z934⟩,⟨Z1830,Z5675,Z1830,Z1830⟩,⟨(R u120 Z2771 120),(R Z7448 u80 80),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4247,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),(R Z5227 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u72 Z2069 72),(R (R Z6200 u35 35) u99 99),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z3055 60),(R (R Z7703 u35 35) u99 99),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u78 Z491 78),Z4415,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1382,(R Z5373 u20 20),Z1382,Z1382⟩,⟨(R Z2293 u124 124),Z6624,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3439⟩,⟨⟨Z588,(R Z4591 u103 103),Z588,Z588⟩,⟨(R u29 Z1501 29),Z5523,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2514 113),(R Z7106 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4079,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z4997,Z985,Z985⟩,⟨(R Z1866 u99 99),Z5723,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u120 Z2820 120),(R Z7469 u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4291 u20 20),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1199 u88 88),Z5252,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2166 106),(R Z6332 u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3158,(R (R Z7736 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4452,Z519,Z519⟩,⟨Z1409,Z5425,Z1409,Z1409⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6770 u35 35) u99 99),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3498⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4644 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,(R Z5551 u103 103),Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R Z7197 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4114,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1039,Z5027,Z1039,Z1039⟩,⟨Z1946,Z5781,Z1946,Z1946⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z7532 u35 35) u99 99),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4327,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1299 93),Z5280,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2213 u35 35),Z6420,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3306,(R (R Z7778 u35 35) u99 99),Z3306,Z3306⟩⟩,⟨⟨Z554,Z4506,Z554,Z554⟩,⟨Z1441,Z5449,Z1441,Z1441⟩,⟨(R u109 Z2412 109),(R Z6882 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3568⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4928,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5598,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2588 49),Z7346,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4214,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u24 Z1107 24),(R Z5206 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1998 u35 35),Z6012,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R Z2994 u124 124),(R (R Z7599 u35 35) u99 99),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z406,Z4364,Z406,Z406⟩,⟨Z1353,(R Z5328 u20 20),Z1353,Z1353⟩,⟨Z2251,Z6548,Z2251,Z2251⟩,⟨Z3352,Z7801,Z3352,Z3352⟩⟩,⟨⟨Z571,Z4535,Z571,Z571⟩,⟨(R u29 Z1475 29),Z5479,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2478,(R (R Z7004 u35 35) u99 99),Z2478,Z2478⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4952,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5630 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2678 u124 124),(R Z7412 u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4060 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z959 u20 20),Z4980,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,(R Z5685 u103 103),Z1834,Z1834⟩,⟨(R u120 Z2775 120),(R (R (R Z7454 u35 35) u80 80) u99 99),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4258 u20 20),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,Z5235,Z1167,Z1167⟩,⟨(R u120 Z2073 120),(R (R Z6260 u35 35) u99 99),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u60 Z3062 60),Z7710,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u78 Z497 78),Z4428,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1388,(R Z5380 u20 20),Z1388,Z1388⟩,⟨(R u45 Z2302 45),Z6656,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3464⟩,⟨⟨Z594,Z4602,Z594,Z594⟩,⟨(R u29 Z1507 29),Z5530,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R (R Z7138 u35 35) u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4084,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1018,(R Z5004 u103 103),Z1018,Z1018⟩,⟨Z1870,Z5738,Z1870,Z1870⟩,⟨(R u120 Z2869 120),(R Z7480 u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4296 u20 20),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),Z5259,(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u20 20) 24) u56 56)⟩,⟨(R u106 Z2178 106),Z6352,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7741,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z536,Z4471,Z536,Z536⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨Z2382,(R Z6788 u80 80),Z2382,Z2382⟩,Z3506⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),Z4686,(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5560 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2552 113),(R (R Z7248 u35 35) u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4191 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z5042,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,Z5805,Z1950,Z1950⟩,⟨(R u113 Z2928 113),(R (R Z7536 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z343,Z4332,Z343,Z343⟩,⟨Z1321,(R Z5290 u103 103),Z1321,Z1321⟩,⟨Z2225,Z6496,Z2225,Z2225⟩,⟨Z3318,(R (R Z7782 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨Z558,Z4515,Z558,Z558⟩,⟨Z1447,(R Z5456 u103 103),Z1447,Z1447⟩,⟨Z2446,(R Z6941 u80 80),Z2446,Z2446⟩,Z3575⟩,⟨⟨Z787,Z4935,Z787,Z787⟩,⟨(R u24 Z1620 24),Z5603,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2605 113),(R (R Z7364 u35 35) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4219,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1120,Z5211,Z1120,Z1120⟩,⟨Z2030,Z6048,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7616,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4378,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R Z5341 u20 20),Z1357,Z1357⟩,⟨(R u60 Z2261 60),(R Z6565 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3375,Z7827,Z3375,Z3375⟩⟩,⟨⟨Z575,Z4548,Z575,Z575⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u110 110),Z7054,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3633⟩,⟨⟨Z903,Z4956,Z903,Z903⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5653,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2719 113),(R (R Z7422 u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,Z4985,Z969,Z969⟩,⟨Z1838,Z5708,Z1838,Z1838⟩,⟨Z2787,(R (R (R Z7458 u35 35) u80 80) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4268 u20 20),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1190,(R Z5239 u103 103),Z1190,Z1190⟩,⟨Z2083,(R Z6296 u80 80),Z2083,Z2083⟩,⟨(R u60 Z3072 60),(R Z7717 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4434,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1393,(R Z5406 u20 20),Z1393,Z1393⟩,⟨(R u45 Z2310 45),Z6696,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3471⟩,⟨⟨Z606,Z4615,Z606,Z606⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5536,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2523 49),Z7154,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4091 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5012,Z1025,Z1025⟩,⟨(R u109 Z1917 109),Z5755,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2877 120),(R (R Z7492 u35 35) u99 99),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨(R u29 Z1255 29),Z5266,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u106 Z2185 106) u110 110),Z6376,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3209 u110 110),(R (R Z7770 u35 35) u99 99),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z543,(R Z4482 u103 103),Z543,Z543⟩,⟨Z1419,Z5437,Z1419,Z1419⟩,⟨(R u45 Z2386 45),(R (R Z6839 u35 35) u99 99),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3546⟩,⟨⟨Z724,Z4704,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5575,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2556 113),(R (R Z7262 u35 35) u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),(R Z5194 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R Z5830 u103 103),Z1962,Z1962⟩,⟨(R u60 Z2950 60),Z7548,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4339 u103 103),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1328,(R Z5313 u20 20),Z1328,Z1328⟩,⟨(R Z2239 u99 99),Z6516,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3325,(R (R Z7787 u35 35) u99 99),Z3325,Z3325⟩⟩,⟨⟨Z562,Z4520,Z562,Z562⟩,⟨Z1456,Z5464,Z1456,Z1456⟩,⟨Z2457,(R (R Z6950 u35 35) u99 99),Z2457,Z2457⟩,Z3593⟩,⟨⟨(R Z802 u8 8),(R Z4940 u20 20),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1645,Z5612,Z1645,Z1645⟩,⟨Z2628,Z7381,Z2628,Z2628⟩,Z3825⟩⟩,⟨⟨⟨Z182,(R Z4224 u103 103),Z182,Z182⟩,⟨(R Z1142 u88 88),Z5216,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2041,Z6088,Z2041,Z2041⟩,⟨Z3041,(R Z7631 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z455 u77 77),Z4387,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1363,(R Z5353 u20 20),Z1363,Z1363⟩,⟨(R u106 Z2272 106),(R (R Z6584 u35 35) u99 99),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3390,(R Z7850 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z579,Z4567,Z579,Z579⟩,⟨(R u93 Z1489 93),Z5511,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),Z7082,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3641⟩,⟨⟨Z908,Z4961,Z908,Z908⟩,⟨Z1735,Z5658,Z1735,Z1735⟩,⟨Z2743,(R Z7437 u80 80),Z2743,Z2743⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31843 ok31843)
