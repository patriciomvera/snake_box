import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s32812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 828743699055116308) (lf 57349)) (node (lf 55528357437477) (lf 7379508356586416799760) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904130) (lf 8265096202707324796972) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911015) (lf 1269808) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926016521) (lf 10939990040) (lf 135255500439656) (lf 40134926016521)) (node (lf 128104447385737) (lf 810731501045317656) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738501) (lf 8265096207105371308084) (lf 14832738501) (lf 14832738501)) (node (lf 7852679219) (lf 1044936279022436408) (lf 7852679219) (lf 7852679219))) (node (node (lf 43432789794827) (lf 864786796906020910) (lf 1153052359644790852) (lf 43432789794827)) (node (lf 11215908654132681343016) (lf 7379508364282998194206) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038389123694614) (lf 7896161338824648720460) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 210014103650366) (lf 6124985639985762959368) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 954862087049461892) (lf 117660831105102) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 112161460944936) (lf 1564851) (lf 1564851)) (node (lf 15101321431) (lf 1130537656284774412) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 8707601870102859120652) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3424633) (lf 9002902903167637831702) (lf 1335443)) (node (lf 1368103) (lf 7822284257551779889168) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 2097307) (lf 15906726091) (lf 15906726091))) (node (node (lf 110510650499205) (lf 13087522846) (lf 828752495148138532) (lf 110510650499205)) (node (lf 26941055131661) (lf 8265006119719660945432) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879339913230) (lf 138551887888456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104664576213) (lf 140750642962500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 783713206245908618) (lf 954862087988478004) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337364) (lf 7822284265248361283614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510272537) (lf 1130484879457419272) (lf 6510272537) (lf 6510272537)) (node (lf 3482023) (lf 9002758780282980319240) (lf 3482023) (lf 3482023))) (node (node (lf 963857191810515078) (lf 7526956208386795044880) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074925) (lf 1008898681950814248) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 1130511268139532302) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 8707754992490189996044) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3506559) (lf 129753513033766) (lf 11074084997)) (node (lf 1384489) (lf 6420178589958019465240) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 954858784151945262) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 137999849750566) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9597722763) (lf 11275624488) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 1062952877763674252) (lf 6346436652957855711262) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916691) (lf 7527172407557188288576) (lf 14295916691) (lf 14295916691)) (node (lf 16577872086) (lf 1099005862830047336) (lf 16577872086) (lf 16577872086))) (node (node (lf 9731940489) (lf 15033172035) (lf 9731940489) (lf 9731940489)) (node (lf 9002839869819446395028) (lf 7896161313535881281566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 9076842994153359736840) (lf 3408145) (lf 3408145))) (node (node (lf 828746454143238280) (lf 6420223621556246741008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 7852630117) (lf 137998641790996) (lf 7852630117) (lf 7852630117)) (node (lf 3342663) (lf 134149948997646) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 918813493921341456) (lf 127555697705016) (lf 2617434119)) (node (lf 57727112224777) (lf 7084324427007554584600) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 7527136372163099492404) (lf 5302231115) (lf 5302231115)) (node (lf 16040943791) (lf 107762541953072) (lf 16040943791) (lf 16040943791))) (node (node (lf 112709673787531) (lf 878307491996762156) (lf 140750776483888) (lf 112709673787531)) (node (lf 855780147877691534) (lf 7379472335485979164702) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330671253) (lf 9298113881832055013440) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056427) (lf 5460866824533992112136) (lf 2056427) (lf 2056427))) (node (node (lf 5704458261) (lf 954873085252239432) (lf 5704458261) (lf 5704458261)) (node (lf 101716973658265) (lf 95668786282536) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 1130494775330652172) (lf 16980386013) (lf 16980386013)) (node (lf 3473695) (lf 1153002877862707212) (lf 3473695) (lf 3473695))) (node (node (lf 122606218043535) (lf 7527046280379342618640) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115624304824) (lf 864785691690139692) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 85222217875478) (lf 1892455) (lf 1892455)) (node (lf 3211609) (lf 8560181040999756775438) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3342697) (lf 8560117993903508357140) (lf 1106053)) (node (lf 99517413531813) (lf 9297969740255699828752) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943859833552900) (lf 9298167914032467279916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266164902) (lf 16845930564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79791760605864921497911300) (lf 918841536568459288) (lf 17181802604) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 105563317338136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480269) (lf 9298167918430513791028) (lf 15906480269) (lf 15906480269)) (node (lf 16443662547) (lf 1130537659237564472) (lf 16443662547) (lf 16443662547))) (node (node (lf 81604190059559036492267526) (lf 918829992434565166) (lf 1153052359779008582) (lf 81604190059559036492267526)) (node (lf 11215908654132547092496) (lf 7896017198347805163550) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 135804653068487) (lf 963886874261880910) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224555201) (lf 9127198728) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 47830836371475) (lf 1135023665269669972) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 138549740404776) (lf 1466539) (lf 1466539)) (node (lf 23623114846) (lf 698139315632504846) (lf 23623114846) (lf 23623114846)) (node (lf 3457327) (lf 8707610877302113878028) (lf 3457327) (lf 3457327)))) (node (node (node (lf 872488965) (lf 3375485) (lf 11006246948) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 900799095546380304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023044231) (lf 864786791201767470) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792478765) (lf 137999715532836) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 92919001391241) (lf 900827138461597726) (lf 140748494602276) (lf 92919001391241)) (node (lf 59926672416781) (lf 8265042148516679974936) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101173905) (lf 123158993305676) (lf 15101173905) (lf 15101173905)) (node (lf 139104664461493) (lf 1062958374113345606) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9346855575561) (lf 1135006073083625524) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 7527172388865490616350) (lf 134702322573477) (lf 134702322573477)) (node (lf 794709) (lf 1130493675550572552) (lf 794709) (lf 794709)) (node (lf 3211529) (lf 891787497708060680) (lf 3211529) (lf 3211529))) (node (node (lf 31337759301641) (lf 6198817656675055681552) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389107757) (lf 9298167911833444024360) (lf 8389107757) (lf 8389107757)) (node (lf 1892515) (lf 1130531059349127182) (lf 1892515) (lf 1892515)) (node (lf 3506497) (lf 1153056753933271052) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 774708755769425936) (lf 17181229094) (lf 13221601413)) (node (lf 57727112241189) (lf 7822131139562495524888) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 7896161322331974303790) (lf 7047028745) (lf 7047028745)) (node (lf 16980484269) (lf 891803996086911014) (lf 16980484269) (lf 16980484269))) (node (node (lf 7453250302387237781643) (lf 92369916117032) (lf 1153049059096592422) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 7084306415907579953182) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 9298059838636526469184) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974965) (lf 140754334580840) (lf 974965) (lf 974965))) (node (node (lf 5570207763) (lf 900825483422752832) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542185) (lf 9298122870339612098590) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827027) (lf 1130538755527983112) (lf 1827027) (lf 1827027)) (node (lf 3277077) (lf 78074720927756) (lf 3277077) (lf 3277077))) (node (node (lf 1269907) (lf 7379454313390888255504) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 7822230229749414133804) (lf 12953575583) (lf 12953575583)) (node (lf 7852564517) (lf 891797948303196180) (lf 7852564517) (lf 7852564517)) (node (lf 3457357) (lf 738668407435853838) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134560903) (lf 954852740864573456) (lf 17181376568) (lf 10134560903)) (node (lf 57728185999369) (lf 7895981166252251250712) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 8265006135112823734324) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17248936173) (lf 127553751547952) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552868493) (lf 918828887084204067) (lf 140753461166128) (lf 112711552868493)) (node (lf 1071961176664227982) (lf 7895981169550786134046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364884) (lf 918844280381472840) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 208915598835772) (lf 8559919828922833928200) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 83418980840614172431630340) (lf 1135017065582231619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 783718699374067752) (lf 105565532881048) (lf 105565532881048)) (node (lf 1135030266232471756) (lf 1130504670935449612) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3195173) (lf 91268860657676) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459918) (lf 6641611572038928285712) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441922744) (lf 9298023798844391161900) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986864231) (lf 1044920335768289302) (lf 7986864231) (lf 7986864231)) (node (lf 3473755) (lf 90169885884436) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1153055654958497812) (lf 1597573)) (node (lf 125906229469349) (lf 9664315408) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172896167502018) (lf 7896017207143898185774) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 16846225512) (lf 15638257865) (lf 15638257865))) (node (node (lf 84122371432583) (lf 1134996726496591896) (lf 17181868148) (lf 84122371432583)) (node (lf 3154485291) (lf 116558433779736) (lf 3154485291) (lf 3154485291)) (node (lf 61028197556295) (lf 116561118134336) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87420906365063) (lf 1008901984982138926) (lf 1153055660595642472) (lf 87420906365063)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 1135030259721961550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 127552476479496) (lf 3187075) (lf 3187075))) (node (node (lf 87421443301511) (lf 5829855753602429288464) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056363) (lf 8265006128515753967656) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 16845488142) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 1044912086343614476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 129753378816036) (lf 1409392645)) (node (lf 127005338443943) (lf 918813494055895056) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 9298023799943902789678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590604) (lf 891802896575283236) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 6198790635083801870468) (lf 963857187447791646) (lf 8707755005684329529380) (lf 6198790635083801870468)) (node (lf 90673421238059478307651596) (lf 954846689524039704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1646737) (lf 15033172046) (lf 1646737) (lf 1646737)) (node (lf 1135041812513849524) (lf 1130537660177088582) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10035244958226898321416) (lf 13422362659) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702859493557) (lf 7822338308443889827870) (lf 134702859493557) (lf 134702859493557)) (node (lf 696345) (lf 137997836484616) (lf 696345) (lf 696345)) (node (lf 3178765) (lf 9076626821371245559816) (lf 3178765) (lf 3178765))) (node (node (lf 3825410057) (lf 86871082516496) (lf 3825410057) (lf 3825410057)) (node (lf 16980123837) (lf 7379481350381815316524) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1130538755930636302) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 91268994875406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 9664225296) (lf 15570108464) (lf 1105927)) (node (lf 31338833174537) (lf 6420223625954293252120) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012103) (lf 9298167915131978907694) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 1062940781927301158) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3020038157) (lf 783720896249823267) (lf 1062950674377408560) (lf 3020038157)) (node (lf 61026184060943) (lf 7822176178857304195102) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327135158293) (lf 8265060184905422045248) (lf 64327135158293) (lf 64327135158293)) (node (lf 974905) (lf 1130537662727225452) (lf 974905) (lf 974905))) (node (node (lf 12013707411) (lf 105558351306816) (lf 12013707411) (lf 12013707411)) (node (lf 3825639465) (lf 94569274638376) (lf 3825639465) (lf 3825639465)) (node (lf 1728715) (lf 1130484879725854732) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 7305550241306580729868) (lf 3375389) (lf 3375389))) (node (node (lf 19059408916) (lf 7895963147455695224848) (lf 19059408916) (lf 19059408916)) (node (lf 11806208975238779568176) (lf 109962706092076) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 1062934734143586324) (lf 15638241477) (lf 15638241477)) (node (lf 3408207) (lf 882783596853985294) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208351879) (lf 1134996725959720976) (lf 134153572876356) (lf 11208351879)) (node (lf 101716168335525) (lf 95667712540696) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 7822320306140008218676) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105583) (lf 130852286480432) (lf 2105583) (lf 2105583))) (node (node (lf 7527046280383705464964) (lf 107213927071788) (lf 1153029269094957112) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 7084333437505344225310) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 7896161336625625464904) (lf 1761367) (lf 1761367)) (node (lf 141304224719037) (lf 6124958618387998687240) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 99516071190661) (lf 954875276826345539) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 9297942731852075089960) (lf 516147) (lf 516147)) (node (lf 794719) (lf 1130512367516958732) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 108861046964236) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 7527055287578597376016) (lf 352291) (lf 352291)) (node (lf 614467) (lf 7822338316140471222316) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 1098963531296833558) (lf 7986798631) (lf 7986798631)) (node (lf 3408225) (lf 107762072190996) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 135249997512726) (lf 1597575)) (node (lf 8412526040113757855906) (lf 138548129792016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 112161863598126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1049465172316979368) (lf 16375832692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187370119) (lf 878296495940796446) (lf 8560036937906308562980) (lf 110511187370119)) (node (lf 15772000427) (lf 7527136356769936703512) (lf 15772000427) (lf 15772000427)) (node (lf 12322920488879339946054) (lf 112163608428616) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8389566549) (lf 1071964473856475204) (lf 8389566549) (lf 8389566549))) (node (node (lf 96217938911367) (lf 12080930868) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 138549069316126) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167561) (lf 1130480481410842632) (lf 5839167561) (lf 5839167561)) (node (lf 3293443) (lf 6789140484234552836104) (lf 3293443) (lf 3293443))) (node (node (lf 118208171532423) (lf 6641512492847125954576) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 8265042157312772997160) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 85221681004558) (lf 1892581) (lf 1892581)) (node (lf 3391797) (lf 7305793435686459179020) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 11140464678) (lf 4630683653)) (node (lf 1035923583082487970) (lf 954842291477528592) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 57729259987013) (lf 7896107279136445759534) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788191944442740780) (lf 1130533259848810532) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 7379454317793767399558) (lf 878296496611885096) (lf 828753594659766310) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 8265096191712208519192) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 974963) (lf 1062977065811017832) (lf 974963) (lf 974963))) (node (node (lf 1225005488064790536) (lf 1335374) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322458773) (lf 954849988058923038) (lf 134702322458773) (lf 134702322458773)) (node (lf 598041) (lf 1130512367248523272) (lf 598041) (lf 598041)) (node (lf 3162383) (lf 1153029265873731592) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 711647911196475408) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 738675560972320788) (lf 7315726437) (lf 7315726437)) (node (lf 3162439) (lf 108861181181966) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 864770297789153296) (lf 16509747248) (lf 4764803079)) (node (lf 26940786647049) (lf 7895963151853741735960) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490495625) (lf 12080234548) (lf 13490495625) (lf 13490495625)) (node (lf 7449927759) (lf 1130538757541249062) (lf 7449927759) (lf 7449927759))) (node (node (lf 5167489029) (lf 810742495423397932) (lf 1098986069003108400) (lf 5167489029)) (node (lf 91277957943849737030778894) (lf 6420241643651337650206) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 1008911876090347584) (lf 64327135043605) (lf 64327135043605)) (node (lf 860217) (lf 140754334629998) (lf 860217) (lf 860217))) (node (node (lf 1220629) (lf 918844288233209928) (lf 1220629) (lf 1220629)) (node (lf 4362543129) (lf 774711500119310376) (lf 4362543129) (lf 4362543129)) (node (lf 1663131) (lf 16845471756) (lf 1663131) (lf 1663131)) (node (lf 3490077) (lf 81373255860236) (lf 3490077) (lf 3490077))) (node (node (lf 1288081172555022350) (lf 6641602564839673528336) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1441187619047669808) (lf 117659287601196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15906676901) (lf 1130537656821645332) (lf 15906676901) (lf 15906676901)) (node (lf 3277139) (lf 140747018207246) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13356032135) (lf 878296495538143256) (lf 135253218738246) (lf 13356032135)) (node (lf 128105521160359) (lf 7895990173451506008088) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495254455082844172) (lf 7896125296833490157620) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 2105577) (lf 882806692436803640) (lf 2105577) (lf 2105577))) (node (node (lf 1171471) (lf 1135001675037114412) (lf 9076689904751377694788) (lf 1171471)) (node (lf 35737416605737) (lf 7822203200455068467230) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 954875276826361932) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513899808129212) (lf 8559928836122088685576) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 810731505810817156) (lf 1008918477656555596) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548467) (lf 8264952085320225423400) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1130533258238197772) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 135249326424076) (lf 3309863) (lf 3309863))) (node (node (lf 1400995) (lf 8264925050528321617936) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 954857684640317484) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 11007123492) (lf 15638257863) (lf 15638257863)) (node (lf 3539297) (lf 130851816718356) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 140747420860436) (lf 90117)) (node (lf 88255274414894044227608610) (lf 7527082309176361648144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926090784102505085681668) (lf 9298113870836938735660) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781959) (lf 2056240) (lf 16577781959) (lf 16577781959))) (node (node (lf 40134926082057) (lf 864774695835664408) (lf 17181769832) (lf 40134926082057)) (node (lf 128105521160329) (lf 7822230218754297856024) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480325) (lf 9298113875234985246772) (lf 15906480325) (lf 15906480325)) (node (lf 7986896979) (lf 1130531062167699512) (lf 7986896979) (lf 7986896979))) (node (node (lf 25840603750407) (lf 864786790463569966) (lf 1153056757691367492) (lf 25840603750407)) (node (lf 11215841098488869093392) (lf 7527082316872943042590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804116164807) (lf 8265096220299510841420) (lf 135804116164807) (lf 135804116164807)) (node (lf 1720439936224313406) (lf 82472499068936) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 954862087250813060) (lf 963886874261880899) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564843) (lf 11274928168) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1107970729880502284) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 9002749775282748817420) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3449251) (lf 9076843001849941131286) (lf 1597587)) (node (lf 56628003282983) (lf 8265006115321614434320) (lf 56628003282983) (lf 56628003282983)) (node (lf 98531217821735768159698950) (lf 138550143057966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 2097403) (lf 16040943819) (lf 16040943819))) (node (node (lf 92919001325701) (lf 864780749256523806) (lf 891802890870849572) (lf 92919001325701)) (node (lf 59926403964965) (lf 9298023787849274884120) (lf 59926403964965) (lf 59926403964965)) (node (lf 1679561) (lf 13690847308) (lf 1679561) (lf 1679561)) (node (lf 139104664576181) (lf 140754334285892) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 783713206245908614) (lf 963877534721294388) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593222676) (lf 7896071241543333707806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 712777) (lf 10402988040) (lf 712777) (lf 712777)) (node (lf 3514795) (lf 1153012773199069192) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 684626313432203280) (lf 1253401) (lf 1253401)) (node (lf 499765) (lf 9298113868637915480104) (lf 499765) (lf 499765)) (node (lf 1925351) (lf 891797947900542990) (lf 1925351) (lf 1925351)) (node (lf 3375425) (lf 1153030365653811212) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 130853024677926) (lf 13221568645)) (node (lf 26940786663461) (lf 86871619387416) (lf 26940786663461) (lf 26940786663461)) (node (lf 7047028805) (lf 963865983540903982) (lf 7047028805) (lf 7047028805)) (node (lf 16980484325) (lf 1130504672680280102) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 864783498371137576) (lf 1153022670817132582) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 6420223629252828135454) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309215443) (lf 900825483825446976) (lf 16309215443) (lf 16309215443)) (node (lf 16577773782) (lf 1130537662458789992) (lf 16577773782) (lf 16577773782))) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 8265096195010743402526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1153049057083326472) (lf 3457297) (lf 3457297))) (node (node (lf 101165338640520) (lf 6641584550441164013584) (lf 101165338640520) (lf 101165338640520)) (node (lf 516143) (lf 7379508371979579588652) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1130504671472320532) (lf 7315693637) (lf 7315693637)) (node (lf 3162443) (lf 135249460641806) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 918841536031588368) (lf 129754720993336) (lf 4764917767)) (node (lf 31339370061833) (lf 7527046284777389129752) (lf 31339370061833) (lf 31339370061833)) (node (lf 99740291179273090748661770) (lf 864790089736650804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 138001863180336) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552835723) (lf 900814488306286627) (lf 1099005860212703280) (lf 112711552835723)) (node (lf 1071961176664260774) (lf 7527046288075924013086) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134704470204565) (lf 8265105220901695832128) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072701) (lf 76974940848136) (lf 2072701) (lf 2072701))) (node (node (lf 46732801155093) (lf 963880284506996808) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288604825) (lf 7084333443002902364200) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832804045) (lf 85221546786828) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 675616913140924428) (lf 3490079) (lf 3490079))) (node (node (lf 855771350710796430) (lf 774698305979777040) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 7822284272944942678060) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 882790749182656534) (lf 7449944167) (lf 7449944167)) (node (lf 3359067) (lf 1153052356020912142) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 7305793440084505690132) (lf 1138821)) (node (lf 95119098552453) (lf 105562780467216) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747322053) (lf 98967723868206) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 13288824902) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869319544422404) (lf 107212584894488) (lf 135255903092846) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 109961363914776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 121509793800333) (lf 109964048269376) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662515) (lf 1130538758749208632) (lf 16443662515) (lf 16443662515))) (node (node (lf 81605370723237347941498886) (lf 918841538044854318) (lf 9076897071433748742214) (lf 81605370723237347941498886)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 1135023662652096590) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 101164197019656) (lf 17248821441) (lf 17248821441))) (node (node (lf 10256777027746147745798) (lf 1135024762163740739) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466523) (lf 864783492666884136) (lf 1466523) (lf 1466523)) (node (lf 17248821471) (lf 698140415144149006) (lf 17248821471) (lf 17248821471)) (node (lf 3522863) (lf 1153012773467504652) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 101166076067876) (lf 1409359877)) (node (lf 10847144904496058220550) (lf 7822320286348798918672) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1035945575462789314) (lf 7822284274044454305838) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792429645) (lf 828752501791981604) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 110511187435657) (lf 918841536971112478) (lf 8560118002699601379364) (lf 110511187435657)) (node (lf 59926403915789) (lf 918817892102406168) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679505) (lf 138552156323916) (lf 1679505) (lf 1679505)) (node (lf 139104664330421) (lf 1130533262130511942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26939175854093) (lf 12886237248) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 900806792127774750) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510256153) (lf 747682759421771784) (lf 6510256153) (lf 6510256153)) (node (lf 3227913) (lf 1044909887320358920) (lf 3227913) (lf 3227913))) (node (node (lf 1677910025) (lf 6346391609265000529936) (lf 1677910025) (lf 1677910025)) (node (lf 1024061) (lf 6641611587432091074604) (lf 1024061) (lf 1024061)) (node (lf 1990891) (lf 1062934733740933134) (lf 1990891) (lf 1990891)) (node (lf 3522881) (lf 81373390077966) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 878296495001272336) (lf 12348489776) (lf 11074183301)) (node (lf 31339370061863) (lf 7895918115857467949080) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490512069) (lf 8265096203806836424750) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 954855490918711336) (lf 1153052357631524902) (lf 1155085)) (node (lf 61026184060971) (lf 7379454321087469649950) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 918839882334961728) (lf 1744981) (lf 1744981)) (node (lf 7986913337) (lf 1071986464089030764) (lf 7986913337) (lf 7986913337))) (node (node (lf 3422740499) (lf 918839888039215168) (lf 3422740499) (lf 3422740499)) (node (lf 35737953542169) (lf 9298167906335885885470) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 140754333794312) (lf 1827019) (lf 1827019)) (node (lf 3326229) (lf 6051171644292049518604) (lf 3326229) (lf 3326229))) (node (node (lf 1269899) (lf 7527028265980833103888) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 7896017206044386557996) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1130512368053829652) (lf 6778560549) (lf 6778560549)) (node (lf 3490125) (lf 747675606690611214) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208302727) (lf 954870333050617872) (lf 108864805060676) (lf 11208302727)) (node (lf 89464347826474012186542088) (lf 8264916047727113371672) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 138004279394352) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835717) (lf 918828892922937388) (lf 140753863868464) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 8264916051025648255006) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098995421161226388) (lf 7896125307828606435400) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 208915598770236) (lf 1152998479547695112) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 99516071190675) (lf 1135017070347386952) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716906541208) (lf 7822203205952626606120) (lf 101716906541208) (lf 101716906541208)) (node (lf 1826911) (lf 882790748511567884) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 9395634188) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140077751713934) (lf 95667175669776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441906360) (lf 7527172396562072010796) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449927751) (lf 1130531059885998102) (lf 7449927751) (lf 7449927751)) (node (lf 3539291) (lf 91269397528596) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 10066722838) (lf 1138823)) (node (lf 99517413499013) (lf 116557896908816) (lf 99517413499013) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 8264952088618760306734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 15838961772) (lf 15638257833) (lf 15638257833))) (node (node (lf 92918464454791) (lf 1135014318682636312) (lf 17181884534) (lf 92918464454791)) (node (lf 90068884478223274941366282) (lf 117657945423896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028197556239) (lf 117660629778496) (lf 61028197556239) (lf 61028197556239)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 1008913530592428078) (lf 1153056760107286632) (lf 96216999387271)) (node (lf 1089970077883973778) (lf 112160789856286) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1108003719927611542) (lf 9298167936022699835476) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3195139) (lf 134149546344456) (lf 3195139) (lf 3195139))) (node (node (lf 118208171548823) (lf 6198790635077291409424) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 900812289685913640) (lf 2056347) (lf 2056347)) (node (lf 876645) (lf 738675560569667598) (lf 876645) (lf 876645)) (node (lf 3309873) (lf 1098955282677366796) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 134151425392676) (lf 2483134469)) (node (lf 127004935774343) (lf 7822338300747308433424) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 7527172397661583638574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 1130512369127571492) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7379382255801213173892) (lf 963877533244899358) (lf 9003056033251550101540) (lf 7379382255801213173892)) (node (lf 95119232770189) (lf 963853888912998424) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843345) (lf 16912449614) (lf 1843345) (lf 1843345)) (node (lf 1103514964915290292) (lf 1107994370387132486) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1224988445433233416) (lf 13422362691) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973625493) (lf 7896125284738862252062) (lf 101716973625493) (lf 101716973625493)) (node (lf 794697) (lf 1130504670667014152) (lf 794697) (lf 794697)) (node (lf 3195149) (lf 1153022668803866632) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 7084261372214724771856) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 140747891392526) (lf 1990819) (lf 1990819)) (node (lf 3227973) (lf 9529851918) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 15838576688) (lf 1006706695)) (node (lf 57728185999399) (lf 92369177608216) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512009) (lf 105565196386356) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1130533259983028262) (lf 1957999) (lf 1957999))) (node (node (lf 5167521805) (lf 783720904101576748) (lf 1098979471933243440) (lf 5167521805)) (node (lf 61026049777679) (lf 7895963155152276619294) (lf 61026049777679) (lf 61026049777679)) (node (lf 7852433477) (lf 9298077853035035983936) (lf 7852433477) (lf 7852433477)) (node (lf 958569) (lf 140754334613612) (lf 958569) (lf 958569))) (node (node (lf 14161191059) (lf 954868685058244672) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 7084324435803647606824) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 698140415009931276) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 8559928838321111941132) (lf 3391773) (lf 3391773))) (node (node (lf 19059408908) (lf 8264898028930557345808) (lf 19059408908) (lf 19059408908)) (node (lf 11806208975238779568176) (lf 112161729380396) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 1130533258775068692) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 891790796242944014) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 1135014318145765392) (lf 135253084520516) (lf 13355835527)) (node (lf 92919941079177) (lf 7379481339386699038744) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495254455082893380) (lf 9298059832039456702516) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 17248919785) (lf 138004682096688) (lf 17248919785) (lf 17248919785))) (node (node (lf 918828891648401546) (lf 954857689941966892) (lf 8560181064089500958776) (lf 918828891648401546)) (node (lf 35737416622121) (lf 7379481342685233922078) (lf 35737416622121) (lf 35737416622121)) (node (lf 7986667591) (lf 8265096218100487585864) (lf 7986667591) (lf 7986667591)) (node (lf 9445872513900345131228) (lf 639585917098639368) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117108257235077) (lf 954875284275494988) (lf 117108257235077) (lf 117108257235077)) (node (lf 516139) (lf 98967321215016) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 1044920335097200652) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 127552744914956) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 783705505234534416) (lf 417827) (lf 417827)) (node (lf 680003) (lf 7896125292435443646508) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1130537656955863062) (lf 6912794663) (lf 6912794663)) (node (lf 3473761) (lf 108861583835156) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 17181098006) (lf 1204363)) (node (lf 8412490009117514285188) (lf 7379562399781945344016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 11677581358) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 16846323828) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111943) (lf 783715955963707422) (lf 8781397866791225835556) (lf 110512261111943)) (node (lf 11745452171) (lf 864774696573861912) (lf 11745452171) (lf 11745452171)) (node (lf 12322848423038629232654) (lf 13422411848) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8389566517) (lf 1130534361507938372) (lf 8389566517) (lf 8389566517))) (node (node (lf 6420178585566483398790) (lf 864790095440904244) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 7379562407478526738462) (lf 64325255864357) (lf 64325255864357)) (node (lf 712789) (lf 698136016694919176) (lf 712789) (lf 712789)) (node (lf 3326211) (lf 9002749773083725561864) (lf 3326211) (lf 3326211))) (node (node (lf 711652314142883974) (lf 83572547584016) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575917) (lf 8265060171711282511912) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 137998239137806) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 8560172032700990390284) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 101166210285606) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 1134986279256702992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 9298059828740921819182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980484331) (lf 1071946881670430756) (lf 16980484331) (lf 16980484331))) (node (node (lf 7379454317793767399556) (lf 783718705078321192) (lf 1044926379994775590) (lf 7379454317793767399556)) (node (lf 846771849111306380) (lf 9298113859841822457880) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7718215763) (lf 123159664394326) (lf 7718215763) (lf 7718215763)) (node (lf 974935) (lf 1130533264412213352) (lf 974935) (lf 974935))) (node (node (lf 79724190736521) (lf 14362632278) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 963857187447881758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792315561036808216) (lf 1044920334828765192) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211535) (lf 8560181037701221892104) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 7822131135164449013776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 747682760227078164) (lf 7852597349) (lf 7852597349)) (node (lf 3211591) (lf 127552879132686) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 900809545336029200) (lf 2097200) (lf 1543626759)) (node (lf 57727649128485) (lf 8264898033328603856920) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595131529) (lf 116560312827956) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 140754334040102) (lf 7449927727) (lf 7449927727))) (node (node (lf 5167751181) (lf 11544059948) (lf 140750642249776) (lf 5167751181)) (node (lf 131404458746023) (lf 6641602572536254922782) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704470319301) (lf 1135012667535769664) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693418338862825528) (lf 1130538762775740532) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677893651) (lf 109956397858883) (lf 1677893651) (lf 1677893651)) (node (lf 3825541145) (lf 7895981175048344272936) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956932425629850) (lf 738675560435449868) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 6051198665889813790732) (lf 3522845) (lf 3522845))) (node (node (lf 1288081174635470870) (lf 94567664025616) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1441187618913452080) (lf 123156845821996) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443547845) (lf 10403102742) (lf 16443547845) (lf 16443547845)) (node (lf 3293523) (lf 1153022669206519822) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1122313) (lf 783709901133471768) (lf 17181491270) (lf 1122313)) (node (lf 128104447402121) (lf 8264925054926368129048) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980237) (lf 8265060178308352278580) (lf 13758980237) (lf 13758980237)) (node (lf 140753462198504) (lf 1130511270958104632) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 25840603766799) (lf 1135014320024813612) (lf 1153030369411907652) (lf 25840603766799)) (node (lf 26941055115281) (lf 7895990176750040891422) (lf 26941055115281) (lf 26941055115281)) (node (lf 65426781003799) (lf 963882476215320652) (lf 65426781003799) (lf 65426781003799)) (node (lf 9335178535360133824700) (lf 8781289765007005958152) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 954846693886673028) (lf 1135019267223158860) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1548459) (lf 9297969753449839362088) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 1071941932861472780) (lf 778319) (lf 778319)) (node (lf 3457321) (lf 17181016076) (lf 3457321) (lf 3457321))) (node (node (lf 1466531) (lf 9297942718657935556624) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 963864884029276204) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 16845668388) (lf 15638257831) (lf 15638257831)) (node (lf 3162467) (lf 134150351650836) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 548871) (lf 3228009) (lf 7231952420594004721684) (lf 548871)) (node (lf 88255274378863047984037892) (lf 810727102998806544) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 8265105209906579554348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 12349300792) (lf 16577781927) (lf 16577781927))) (node (node (lf 79790579942186610048679940) (lf 900827138058944536) (lf 134156257230956) (lf 79790579942186610048679940)) (node (lf 828755251310133384) (lf 7896017195049270280216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758931085) (lf 8265105214304626065460) (lf 13758931085) (lf 13758931085)) (node (lf 7986896947) (lf 1071957876786708536) (lf 7986896947) (lf 7986896947))) (node (node (lf 43432789794823) (lf 900815587818102830) (lf 9076843028238220197958) (lf 43432789794823)) (node (lf 11215908654132681342992) (lf 810734799580200990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118211661586583) (lf 8265105227498765598796) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050849) (lf 90169080578056) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237015) (lf 963886881576763476) (lf 1237015) (lf 1237015)) (node (lf 1564827) (lf 117659019165736) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 1130538755796418572) (lf 14967038111) (lf 14967038111)) (node (lf 3506477) (lf 1153011673955860492) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 9076897045045469675542) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 9298023783451228373008) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023060679) (lf 7379562416274619760686) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 747687708499165220) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187370117) (lf 864777994370547742) (lf 1044925280483147812) (lf 110511187370117)) (node (lf 26941055082509) (lf 900803493592891416) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758963857) (lf 116561923440716) (lf 13758963857) (lf 13758963857)) (node (lf 134706483601589) (lf 1044943975603830854) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 783713206178758790) (lf 1008905283517022260) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839069209) (lf 16845438984) (lf 5839069209) (lf 5839069209)) (node (lf 3547567) (lf 828737101985349640) (lf 3547567) (lf 3547567))) (node (node (lf 13745439023113) (lf 7822104113566684741648) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107765) (lf 8265105207707556298792) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 1130512367651176462) (lf 1990887) (lf 1990887)) (node (lf 3408193) (lf 1153049057351761932) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000375941) (lf 734173610343907344) (lf 134151559610406) (lf 10000375941)) (node (lf 31338833174565) (lf 7379409281792660979736) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 1008901980485697582) (lf 4899512329) (lf 4899512329)) (node (lf 15906676909) (lf 882796796832153638) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 918826693899681832) (lf 9002893904764476096550) (lf 11476787339)) (node (lf 1062952877763625100) (lf 6641584558137745408030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 7822320312737077985344) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259798) (lf 1108013062084804712) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 9298113863140357341214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056413) (lf 1130534357481406472) (lf 2056413) (lf 2056413)) (node (lf 3490065) (lf 1153052355618258952) (lf 3490065) (lf 3490065))) (node (node (lf 101165338624136) (lf 92368640737296) (lf 101165338624136) (lf 101165338624136)) (node (lf 516127) (lf 7527082324569524437036) (lf 516127) (lf 516127)) (node (lf 7315693605) (lf 882790749048438804) (lf 7315693605) (lf 7315693605)) (node (lf 3375437) (lf 17181032462) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4765048839) (lf 89619861979152) (lf 134152767569976) (lf 4765048839)) (node (lf 57728186064937) (lf 774702704026288152) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772262603) (lf 7822284277342989189172) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 108862053597232) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743109) (lf 900814488306475052) (lf 140753058463792) (lf 95117487743109)) (node (lf 1071952929991475342) (lf 774706002561171486) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1098999269653364932) (lf 9298122889031309770816) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 208915598835820) (lf 7231754255613330292744) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 3556941829) (lf 1008916280780783688) (lf 3556941829) (lf 3556941829)) (node (lf 864792845361676440) (lf 7379481348182792060968) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353237) (lf 137998104920076) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1153003977374351372) (lf 3522847) (lf 3522847))) (node (node (lf 999886538786652302) (lf 7822194185559232315408) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 891797948437413910) (lf 7047274567) (lf 7047274567)) (node (lf 3391835) (lf 1153055654555844622) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 8560172037099036901396) (lf 1204357)) (node (lf 125905692598437) (lf 109960827043856) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 7084360467899201519662) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047028777) (lf 16845946950) (lf 7047028777) (lf 7047028777))) (node (node (lf 79791760605869320014209030) (lf 954852741401444376) (lf 17181818990) (lf 79791760605869320014209030)) (node (lf 1044936279962468488) (lf 112160387203096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 891820488761327684) (lf 16577880275) (lf 16577880275))) (node (node (lf 87420906365067) (lf 963865988708352046) (lf 1153055658313941062) (lf 87420906365067)) (node (lf 11289920812058490978322) (lf 9297969747952281223198) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1108007568553951430) (lf 1008923970718318670) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304157438144) (lf 107761266884616) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 87421443301523) (lf 1135024766928781398) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 7822284270745919422504) (lf 2056371) (lf 2056371)) (node (lf 17248821469) (lf 1130485979371716622) (lf 17248821469) (lf 17248821469)) (node (lf 3178801) (lf 828739301008605196) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 108862657576996) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 7896107262643771342864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 963880284776317062) (lf 7896071250339426730030) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792429613) (lf 882795697320525860) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 110512261177481) (lf 107212987547678) (lf 9076626836764408348708) (lf 110512261177481)) (node (lf 90671650296583557193433100) (lf 7896125281440327368728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1843401) (lf 14227767374) (lf 1843401) (lf 1843401)) (node (lf 1135041812513980628) (lf 1071965573368102982) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175854089) (lf 12885450816) (lf 26939175854089) (lf 26939175854089)) (node (lf 103916265447589) (lf 7822320294045380313118) (lf 103916265447589) (lf 103916265447589)) (node (lf 696393) (lf 1130494775062216712) (lf 696393) (lf 696393)) (node (lf 3293449) (lf 1098953083654111240) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 6420178585559972954128) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 95669054717996) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 1071941932995690510) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 1153002877996924942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 783715955024183312) (lf 13153894448) (lf 13221666949)) (node (lf 26940786663433) (lf 8264852997332330070040) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595147973) (lf 8265105211006091182126) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 1044926383417786406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957195) (lf 1008898686447255592) (lf 882806686598234160) (lf 1140957195)) (node (lf 26941189316623) (lf 7527028273677414498334) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327135158341) (lf 7822338327135587500096) (lf 64327135158341) (lf 64327135158341)) (node (lf 974953) (lf 1130534364192292972) (lf 974953) (lf 974953))) (node (node (lf 5570224147) (lf 918839882200670272) (lf 5570224147) (lf 5570224147)) (node (lf 4362543157) (lf 6420241649148895789096) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 698136016963354636) (lf 2056415) (lf 2056415)) (node (lf 3211543) (lf 639588116121894924) (lf 3211543) (lf 3211543))) (node (node (lf 156134677839884) (lf 756683907470262288) (lf 156134677839884) (lf 156134677839884)) (node (lf 105565935485086) (lf 9297969755648862617644) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906709733) (lf 1044920335634071572) (lf 15906709733) (lf 15906709733)) (node (lf 3539277) (lf 8560036925811680657422) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355786375) (lf 963877532305375248) (lf 127556503011396) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 9297933715856727310360) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710789) (lf 7527172400960118521908) (lf 59928551710789) (lf 59928551710789)) (node (lf 17248936169) (lf 129752774836272) (lf 17248936169) (lf 17248936169))) (node (node (lf 774698310208405636) (lf 918841537910636588) (lf 7305793459875714990136) (lf 774698310208405636)) (node (lf 26941189365801) (lf 9297933719155262193694) (lf 26941189365801) (lf 26941189365801)) (node (lf 9003002017000365523092) (lf 963880277192065096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037500) (lf 78074452492296) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 117108257235091) (lf 112155421147171) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532782744) (lf 7895990182247599030312) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510338135) (lf 1130511268005314572) (lf 6510338135) (lf 6510338135)) (node (lf 3260709) (lf 101164465455116) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 7084333429808762830864) (lf 303139) (lf 303139)) (node (lf 565315) (lf 900814488709169196) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 1071941933532561430) (lf 7449927719) (lf 7449927719)) (node (lf 3318163) (lf 9932505108) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 108861718052886) (lf 1204359)) (node (lf 125906229502117) (lf 117657408552976) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 105564793733166) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241449) (lf 15973179502) (lf 15638241449) (lf 15638241449))) (node (node (lf 110510650499207) (lf 756694358199435294) (lf 747687701318516772) (lf 110510650499207)) (node (lf 11745468587) (lf 123155503644696) (lf 11745468587) (lf 11745468587)) (node (lf 61029271330887) (lf 123158187999296) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389566579) (lf 1062957274601717828) (lf 8389566579) (lf 8389566579))) (node (node (lf 96217938927759) (lf 1135002774548742190) (lf 1153056760912593012) (lf 96217938927759)) (node (lf 1482805) (lf 117658348077086) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 9298167937122211463254) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3219847) (lf 135249057988616) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879239) (lf 6346364587667236257808) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 7822320299542938452008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843811) (lf 747682759824424974) (lf 843811) (lf 843811)) (node (lf 3326257) (lf 140746883989516) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 135250937036836) (lf 4630618117)) (node (lf 127005338427527) (lf 8265060158517142978576) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 900815588220796974) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 1044925283906158628) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7379454313395251101828) (lf 1134996726899245086) (lf 1153049058962374692) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 1134990677303214104) (lf 130303739125925) (lf 130303739125925)) (node (lf 123158994157712) (lf 117661971955796) (lf 123158994157712) (lf 123158994157712)) (node (lf 1135041811574325428) (lf 1130538759688732742) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1225005488064806924) (lf 13423370312) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 134702591025317) (lf 8265060166213724373022) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510157849) (lf 882790748243132424) (lf 6510157849) (lf 6510157849)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 7379409277394614468624) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091061) (lf 783720898397323308) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 698140415546802196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293509) (lf 101164599672846) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 864770297587589136) (lf 15972810800) (lf 1543577607)) (node (lf 57727112241161) (lf 7379454317788934766616) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 109963242962996) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 1071947981182058534) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217707533) (lf 878297596391964716) (lf 140749836845104) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 8264898036627138740254) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5704818709) (lf 954868679756595264) (lf 5704818709) (lf 5704818709)) (node (lf 7852597305) (lf 1130537662861443182) (lf 7852597305) (lf 7852597305))) (node (node (lf 14161207443) (lf 1008911880586788928) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 7379472340983537303592) (lf 35737953443865) (lf 35737953443865)) (node (lf 1728667) (lf 1130485979237498892) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 8707502790911056789516) (lf 3440925) (lf 3440925))) (node (node (lf 156134677839884) (lf 9297915697060171284496) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047702584) (lf 11543363628) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 1071941933398343700) (lf 16443613413) (lf 16443613413)) (node (lf 3539279) (lf 1044913185855242254) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 756694357796782104) (lf 17181474884) (lf 11208417415)) (node (lf 128104447402149) (lf 783709903281045528) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495237412451287052) (lf 918833285265195060) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941737) (lf 138005084799024) (lf 1941737) (lf 1941737))) (node (node (lf 918828891447050372) (lf 963864884029186092) (lf 1153030368606601272) (lf 918828891447050372)) (node (lf 26941189333009) (lf 7527055295275178770462) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839052823) (lf 9298113886230101524552) (lf 5839052823) (lf 5839052823)) (node (lf 9445872513900345131196) (lf 7231763262812585050120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 117110136316053) (lf 963882476215304259) (lf 117110136316053) (lf 117110136316053)) (node (lf 1414164371881738282) (lf 7379508369780556333096) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6376054863) (lf 1130531059214909452) (lf 6376054863) (lf 6376054863)) (node (lf 3211559) (lf 129751768203276) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 7822203192758487072784) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 1107970730551590934) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 127553281785876) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 140747555078166) (lf 1335435)) (node (lf 8412526037914533249156) (lf 7527136352371890192400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 116559910174766) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 16510050422) (lf 7315742763) (lf 7315742763))) (node (node (lf 84122371432581) (lf 810737553727979550) (lf 9002758795676143108132) (lf 84122371432581)) (node (lf 15772016811) (lf 7822284261949826400280) (lf 15772016811) (lf 15772016811)) (node (lf 12322920480632667160590) (lf 117661166649416) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7852433461) (lf 1130537660042870852) (lf 7852433461) (lf 7852433461))) (node (node (lf 711647915559436422) (lf 900818892459933748) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864341) (lf 7527136360068471586846) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510272585) (lf 1130481580922486792) (lf 6510272585) (lf 6510272585)) (node (lf 3350935) (lf 1153011673687425032) (lf 3350935) (lf 3350935))) (node (node (lf 7895918115861830975622) (lf 7084234350616960499728) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 9298077839840896450600) (lf 532541) (lf 532541)) (node (lf 1990885) (lf 1130504671069667342) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 8707745985290935238668) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3441023) (lf 108862791794726) (lf 9463472261)) (node (lf 1035920284480454790) (lf 9298113855443775946768) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047028807) (lf 7896125293534955274286) (lf 7047028807) (lf 7047028807)) (node (lf 15906726061) (lf 1107975678689460260) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 810740302842593320) (lf 1098969576328527910) (lf 1006739467)) (node (lf 1062952877763674276) (lf 8265105198911463276568) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102158438002440724053245970) (lf 138552827412566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928259798) (lf 1071984265065775208) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 9731956877) (lf 14362894422) (lf 9731956877) (lf 9731956877)) (node (lf 9002857885867424759972) (lf 1008893184392675358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778315) (lf 1130531058946473992) (lf 778315) (lf 778315)) (node (lf 3244303) (lf 9076689871766028861448) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 9297870661063897497616) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592287) (lf 9297942734051098345516) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1130494775867523092) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 129751902421006) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 900799095143686160) (lf 107764488110136) (lf 2617368583)) (node (lf 31338833158153) (lf 6420241640352802766872) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012041) (lf 117659824472116) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 101165472088112) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 864785690750451747) (lf 1044943972181000240) (lf 81000834017446539126980612)) (node (lf 131403384938639) (lf 94568603549726) (lf 131403384938639) (lf 131403384938639)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072827) (lf 140754334695542) (lf 2072827) (lf 2072827))) (node (node (lf 3556941843) (lf 109964249645128) (lf 3556941843) (lf 3556941843)) (node (lf 106115288703145) (lf 8264916056523206393896) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 1130493675819008012) (lf 15101305045) (lf 15101305045)) (node (lf 3359007) (lf 666609713886167052) (lf 3359007) (lf 3359007))) (node (node (lf 1288081174635470862) (lf 7084324422609508073488) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 141300197744825) (lf 138550008840236) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547813) (lf 738675561106538518) (lf 16443547813) (lf 16443547813)) (node (lf 3342675) (lf 7305793436785970806798) (lf 3342675) (lf 3342675)))) (node (node (node (lf 22541666230281) (lf 783715955561054232) (lf 130857453863016) (lf 22541666230281)) (node (lf 101716168319113) (lf 9297942723055982067736) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 963869282075787316) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990771) (lf 891813891691561016) (lf 1990771) (lf 1990771))) (node (node (lf 43432789811215) (lf 810743601377476654) (lf 9076843027138708570180) (lf 43432789811215)) (node (lf 35737416605713) (lf 8264925058224903012382) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 1008918473160114252) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 81372987424776) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 954862087250813074) (lf 116553870327843) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548443) (lf 105564391079976) (lf 1548443) (lf 1548443)) (node (lf 6375989279) (lf 1130534357749841932) (lf 6375989279) (lf 6375989279)) (node (lf 3326251) (lf 7231862344203410636812) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 98965710602256) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1008900880974069804) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 11141341222) (lf 16577847527) (lf 16577847527)) (node (lf 3260771) (lf 135249863294996) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 7305739396888977145876) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 7822230214356251344912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9298122878036193493036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 13154607172) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760533807327459983364) (lf 918823944382414872) (lf 135255768875116) (lf 79791760533807327459983364)) (node (lf 1044936279962468516) (lf 8264952076524132401176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832738445) (lf 9298122882434240004148) (lf 14832738445) (lf 14832738445)) (node (lf 16577896691) (lf 1130534360702631992) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 900827139535339566) (lf 1153049061244076102) (lf 43433863667727)) (node (lf 11215908654132681310224) (lf 7822230222052832739358) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 135804116164759) (lf 9298122895628379537484) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050817) (lf 91268592222216) (lf 17249050817) (lf 17249050817))) (node (node (lf 47830836387863) (lf 1008922877850550356) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 123156577386536) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 140747891376140) (lf 1843297) (lf 1843297)) (node (lf 3359023) (lf 7305658327697637818380) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1089541) (lf 3219847) (lf 91270471270436) (lf 1089541)) (node (lf 10847144907794660253730) (lf 7527172381168909221904) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 118210990497927) (lf 7527136368864564609070) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 90170355744804) (lf 1941613) (lf 1941613))) (node (node (lf 110512261111941) (lf 900806791725080606) (lf 1098968476816900132) (lf 110512261111941)) (node (lf 59926672416805) (lf 7896107267041817853976) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843405) (lf 117661435084876) (lf 1843405) (lf 1843405)) (node (lf 139104664461525) (lf 1130531063107223622) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1187857) (lf 1008913530995081268) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 9298023791147809767454) (lf 101716973740181) (lf 101716973740181)) (node (lf 712729) (lf 738675560167014408) (lf 712729) (lf 712729)) (node (lf 3178761) (lf 882780298319101960) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 7895891089861657165840) (lf 1677910037) (lf 1677910037)) (node (lf 499757) (lf 9298122875837170237480) (lf 499757) (lf 499757)) (node (lf 1892547) (lf 1044920335231418382) (lf 1892547) (lf 1892547)) (node (lf 3473729) (lf 1153051256375050252) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 756694357259911184) (lf 135251071254566) (lf 11074117765)) (node (lf 22542605918217) (lf 711652309242986520) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 1135002771931119662) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484301) (lf 1130511269750145062) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 92364211552291) (lf 9003056034351061729318) (lf 13624270987)) (node (lf 1433647) (lf 92369580261406) (lf 1433647) (lf 1433647)) (node (lf 16309182611) (lf 7896107289032050409536) (lf 16309182611) (lf 16309182611)) (node (lf 7986913385) (lf 1130538761970434152) (lf 7986913385) (lf 7986913385))) (node (node (lf 1543675923) (lf 16913031292) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 8265105202209998159902) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1130537656016338952) (lf 1810587) (lf 1810587)) (node (lf 3195157) (lf 1153055654153191432) (lf 3195157) (lf 3195157))) (node (node (lf 1302683) (lf 7084306408210998558736) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 810742496161595436) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 1130511268542185492) (lf 7852564549) (lf 7852564549)) (node (lf 3391821) (lf 6125057700878335901710) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597689991) (lf 107212048023568) (lf 135252279214136) (lf 9597689991)) (node (lf 57727649128457) (lf 7822194189957278826520) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 7896071253637961613364) (lf 13758980235) (lf 13758980235)) (node (lf 16040960233) (lf 138001997414448) (lf 16040960233) (lf 16040960233))) (node (node (lf 112709673787525) (lf 900827139401121836) (lf 1071986461069115440) (lf 112709673787525)) (node (lf 1071961176664260750) (lf 7822194193255813709854) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 990909030104334484) (lf 9298167925027583557696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711436585663037500) (lf 7305541231908302716936) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 5704687637) (lf 1135017068199903304) (lf 5704687637) (lf 5704687637)) (node (lf 105565532881064) (lf 7527055300772736909352) (lf 105565532881064) (lf 105565532881064)) (node (lf 16980353229) (lf 828747552983023628) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 90169349013516) (lf 3178789) (lf 3178789))) (node (node (lf 999903581552459926) (lf 9297933711458680799248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922748) (lf 8265006130714777223212) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274535) (lf 1130512368188047382) (lf 7047274535) (lf 7047274535)) (node (lf 3440987) (lf 82473304375316) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 8560181044298291658772) (lf 1335429)) (node (lf 99517145063557) (lf 112159850332176) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 7822230230848925761582) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282128667113555558440) (lf 15570526312) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79791760605869320014209028) (lf 954870333587488792) (lf 135256305746036) (lf 79791760605869320014209028)) (node (lf 1044936279962452104) (lf 10201186328) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854107422429315212) (lf 12885540928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880243) (lf 1130512371275055172) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387275) (lf 963865983540813870) (lf 1153056757825585222) (lf 96216999387275)) (node (lf 12148170899) (lf 105563719991326) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 1135024762163740750) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162371) (lf 108860778528776) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879251) (lf 1135030262339436640) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 7896071247040891846696) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 10403037198) (lf 140752589668572) (lf 140752589668572)) (node (lf 3211569) (lf 891789696731316236) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 127554355527716) (lf 4630585349)) (node (lf 96218610196615) (lf 9298059812248247402512) (lf 96218610196615) (lf 96218610196615)) (node (lf 1035937878814244998) (lf 8265006131814288850990) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792233005) (lf 1130511269615927332) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261243017) (lf 954852741804097566) (lf 9002893903664964468772) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 8265060162915189489688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101141137) (lf 14362001486) (lf 15101141137) (lf 15101141137)) (node (lf 1135041812513980596) (lf 1130534361642156102) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 26939175837705) (lf 13087801408) (lf 26939175837705) (lf 26939175837705)) (node (lf 103916265447573) (lf 918821190637289502) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704851481) (lf 85221278351368) (lf 5704851481) (lf 5704851481)) (node (lf 3326217) (lf 140746615554056) (lf 3326217) (lf 3326217))) (node (node (lf 1677893641) (lf 6641539514444890226704) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 90169483231246) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 810737552788455440) (lf 13288128560) (lf 13221798021)) (node (lf 57727649128487) (lf 9297870665461944008728) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 9298122879135705120814) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 1130531060959739942) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167489035) (lf 1134999476013858856) (lf 1044936275599491120) (lf 5167489035)) (node (lf 61026184060967) (lf 756691604051656734) (lf 61026184060967) (lf 61026184060967)) (node (lf 46734814781461) (lf 7896125303430559924288) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986815033) (lf 1099008061853302892) (lf 7986815033) (lf 7986815033))) (node (node (lf 10134659219) (lf 105564055650368) (lf 10134659219) (lf 10134659219)) (node (lf 31339638497305) (lf 6641602578033813061672) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826971) (lf 698139315498287116) (lf 1826971) (lf 1826971)) (node (lf 3277079) (lf 7231763265011608305676) (lf 3277079) (lf 3277079))) (node (node (lf 19059081228) (lf 7822176171160722800656) (lf 19059081228) (lf 19059081228)) (node (lf 1581121) (lf 105564659515436) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1130531059751780372) (lf 16443580645) (lf 16443580645)) (node (lf 3359055) (lf 1153012773601722382) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134610055) (lf 1008913528579162128) (lf 130855037943876) (lf 10134610055)) (node (lf 89464347826477860678565896) (lf 6641611576436974796824) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 900818886755680308) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958121) (lf 138004547862576) (lf 1958121) (lf 1958121))) (node (node (lf 918813498284261508) (lf 94568939372588) (lf 9076680890955053170744) (lf 918813498284261508)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 1098999269653250196) (lf 1135017065582280776) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304224719085) (lf 6051171642093026263048) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117110136283283) (lf 954875282128011340) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 8264925063722461151272) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 891797947766325260) (lf 6510338127) (lf 6510338127)) (node (lf 3309861) (lf 107761535320076) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 7379481334988652527632) (lf 319523) (lf 319523)) (node (lf 581699) (lf 918828887218683948) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 1130534358420930582) (lf 7986798663) (lf 7986798663)) (node (lf 3375457) (lf 101165002326036) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 127553416003606) (lf 1335431)) (node (lf 6641602578041397330052) (lf 123154966773776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 109962840309806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638012073) (lf 16846274670) (lf 15638012073) (lf 15638012073))) (node (node (lf 92919001325703) (lf 774708756708950046) (lf 6789149506826970382372) (lf 92919001325703)) (node (lf 11611234443) (lf 138548666662936) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 138551351017536) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389566565) (lf 1130533261996294212) (lf 8389566565) (lf 8389566565))) (node (node (lf 96217938911371) (lf 1135014320159031342) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638579221) (lf 123155906297886) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 698134917183275016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 17180983304) (lf 3260675) (lf 3260675))) (node (node (lf 118208171532435) (lf 6420151563962208682000) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 7896107275837910876200) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1130494775464869902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277107) (lf 9076626823570268815372) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 17181212708) (lf 2483200005)) (node (lf 783718705347707014) (lf 9298077826646756917264) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 7822320302841473335342) (lf 4899528773) (lf 4899528773)) (node (lf 13429788191944845393964) (lf 1062939682415673380) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7379454317793297612932) (lf 774711505823563816) (lf 1153055656032239652) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 7896161310237346398232) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 123159530176596) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 140754334302278) (lf 2023543) (lf 2023543))) (node (node (lf 1225005488064806920) (lf 13690830915) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702591025301) (lf 9298077834343338311710) (lf 134702591025301) (lf 134702591025301)) (node (lf 794649) (lf 1130511267736879112) (lf 794649) (lf 794649)) (node (lf 3293453) (lf 8560172030501967134728) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 7526983229984559317008) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091053) (lf 7822203208151649861676) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 10403086356) (lf 1876069) (lf 1876069)) (node (lf 3342661) (lf 107761669537806) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 864780748316999696) (lf 16375513136) (lf 2617319431)) (node (lf 31339370061861) (lf 756688305516773400) (lf 31339370061861) (lf 31339370061861)) (node (lf 15638012101) (lf 112162266251316) (lf 15638012101) (lf 15638012101)) (node (lf 7449960495) (lf 1130537658029604902) (lf 7449960495) (lf 7449960495))) (node (node (lf 3020005381) (lf 810742501865848876) (lf 1044942872669356080) (lf 3020005381)) (node (lf 91277957943850287122169870) (lf 9297915704756752678942) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7852433429) (lf 963875879145553984) (lf 7852433429) (lf 7852433429)) (node (lf 958521) (lf 1130538762373087342) (lf 958521) (lf 958521))) (node (node (lf 7748434236364146507923) (lf 1135012670153392192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 7527046293573482151976) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 10403020812) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 1152999579327774732) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 6420241635954756255760) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 116559775957036) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1130534358286712852) (lf 15906676933) (lf 15906676933)) (node (lf 3162451) (lf 1062927584633159694) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355901063) (lf 774708756306296856) (lf 127556637229126) (lf 13355901063)) (node (lf 101716168335497) (lf 7822203197156533583896) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495254455082893324) (lf 7822338320538517733428) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2105581) (lf 17181925424) (lf 2105581) (lf 2105581))) (node (node (lf 918828891648401540) (lf 1008900885470511148) (lf 1153049060304551992) (lf 918828891648401540)) (node (lf 35737416622097) (lf 783713201815928862) (lf 35737416622097) (lf 35737416622097)) (node (lf 7986667543) (lf 8265105225299742343240) (lf 7986667543) (lf 7986667543)) (node (lf 9445872513900345000124) (lf 7305550239107557474312) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 117110136283269) (lf 963882483530252364) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564861) (lf 7822230227550390878248) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 1062934733606715404) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 134149814779916) (lf 3227943) (lf 3227943))) (node (node (lf 1368227) (lf 7895990169053459496976) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 9298077842039919706156) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1130538756467507222) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 129752305074196) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 8560181045397803286550) (lf 1597579)) (node (lf 8412526040113556504708) (lf 864770298527350800) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 117659421818926) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 16846340214) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454789) (lf 10940039198) (lf 1153012775078117412) (lf 92918464454789)) (node (lf 1417261) (lf 7896071238244798824472) (lf 1417261) (lf 1417261)) (node (lf 12322920488879339945998) (lf 123158724870216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676543674628493180980) (lf 1130538759554515012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 783705509597364358) (lf 918833290969448500) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 864777995108745246) (lf 64324987297813) (lf 64324987297813)) (node (lf 794711) (lf 698139315229851656) (lf 794711) (lf 794711)) (node (lf 3449251) (lf 8560036922513145774088) (lf 3449251) (lf 3449251))) (node (node (lf 963853893275631750) (lf 7379382255796850196496) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389140541) (lf 963862685006020648) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 882790748645785614) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 1153029266142167052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000343173) (lf 3473791) (lf 127554489745446) (lf 10000343173)) (node (lf 1035923583015338118) (lf 6198817661073102192664) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899528713) (lf 8265060175009817395246) (lf 4899528713) (lf 4899528713)) (node (lf 139104127639757) (lf 91269867372582) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5033271307) (lf 11274616867) (lf 140748628820006) (lf 5033271307)) (node (lf 1062944631225090188) (lf 9298122867041077215256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430150867) (lf 138553498501216) (lf 14430150867) (lf 14430150867)) (node (lf 16577872102) (lf 1130534363923857512) (lf 16577872102) (lf 16577872102))) (node (node (lf 9731956873) (lf 15033172003) (lf 9731956873) (lf 9731956873)) (node (lf 9002857885867424759956) (lf 1134993975838097438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 190221820510282) (lf 1062934733338279944) (lf 190221820510282) (lf 190221820510282)) (node (lf 3375377) (lf 1153030365385375752) (lf 3375377) (lf 3375377))) (node (node (lf 101165338640532) (lf 6346436645261274316816) (lf 101165338640532) (lf 101165338640532)) (node (lf 532543) (lf 98967589650476) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 85222083657748) (lf 7047258149) (lf 7047258149)) (node (lf 3293511) (lf 130851414065166) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 900827137522073616) (lf 108863999754296) (lf 4764852231)) (node (lf 57728185999397) (lf 94568200896536) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044945627757707400) (lf 123157382692916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13503516619794991923246) (lf 138001057775664) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95117487743115) (lf 864785697394393132) (lf 1062958370958917680) (lf 95117487743115)) (node (lf 131404458745999) (lf 7084324430306089467934) (lf 131404458745999) (lf 131404458745999)) (node (lf 134705007206597) (lf 8265096213702441074752) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056435) (lf 5239505895649074839560) (lf 2056435) (lf 2056435))) (node (node (lf 3556974613) (lf 954873077803057187) (lf 3556974613) (lf 3556974613)) (node (lf 106115288703129) (lf 6641611585233067819048) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 747682759690207244) (lf 15101305037) (lf 15101305037)) (node (lf 3408159) (lf 7305577262904345001996) (lf 3408159) (lf 3408159))) (node (node (lf 105014031999119) (lf 7379472327789397770256) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197728441) (lf 7527136367765052981292) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 747682760361295894) (lf 15369543845) (lf 15369543845)) (node (lf 3424599) (lf 8560172033800502018062) (lf 3424599) (lf 3424599)))) (node (node (node (lf 40133852274697) (lf 810737553325326360) (lf 134155988795496) (lf 40133852274697)) (node (lf 128105521160357) (lf 98966247473176) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 1008905279020580916) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 1130512370469748792) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863553039) (lf 11678277678) (lf 1153049061109858372) (lf 43433863553039)) (node (lf 35737416572945) (lf 9297942726354516951070) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 1135019264605536332) (lf 65426780905495) (lf 65426780905495)) (node (lf 210014640521278) (lf 6051198663690790535176) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7822230218758660702340) (lf 117653516173379) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056381) (lf 109962437656616) (lf 2056381) (lf 2056381)) (node (lf 778271) (lf 1098963530625744908) (lf 778271) (lf 778271)) (node (lf 3375405) (lf 7305649320498383061004) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 7084360451406527102992) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 1135001672419491884) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 16845684774) (lf 16040911047) (lf 16040911047)) (node (lf 3309923) (lf 17181081620) (lf 3309923) (lf 3309923)))))))
set_option maxRecDepth 524288 in
private def p32812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481a2f8c1ef0be208aa93fc1ef0be608aa8edc5fb23b5486e0f781a92436023293ec2cd045149ee1638124a4f31efc9388228a4ef0fbc2f784f3084149d627886c0a4e7467c3dd52718fda1de2937c5ab0cc949b61678228a40f0fb42e384d3080d14561fb844f240d144e28985490a2946ee03c91baa4d712fc28852698d0e176c2da526789aa101a8a3c3f5228d49962f784ff08411cb63f6872ca4c701a405b5261807a04ec91f525f8b9e186292dc1ef24b51cf640f873ca4bb0034004819a833b00240ce525b8bce0184115442b87ee10aa3a7c8190e9d0d16039842e86830d141bc8340a33b01e48ce5259832616142885257a4ae31ac1d48bc0a4af0e7c1cc839b179940be92b9259205e0974830525984c209a481552579e223c2c12f8f04a4ab424481b831f1ffd494e77e8f13063e3c12928c1f5008e085a35ac14f02f11ac635a859d0d6120c606a91eb0c5e0ac4418878390361e0a927c69b0d3a3382926c29105ad492e2ef821e89bb13742ad5249818203b2923c6870d5d491634385db0d5d07a61be83770b0607a211fc3cb047d20263d08808840b07b401982ab0409490e060811ea483030408d523f818203c291ec14f01820092361c6dd0e191b0636085a50d8548ee0fb8605047d48e61e391aea46f047c14b80c1058548d61c182bca4670dec1c183e6a4630af4162829701dd48be06080eea45b072c077522b81820472193c32702f148a60fc82970049482e02c920aa44f44b41b18178a44b0f1c1f052238be6107e1f7841ea4430fbc0328420903b206440e521f86fa0e3c15d521d83ee18042da521b845648660918726a42f09f415d5215a42a282434c8a06a42b1a6c34e8a3ca42702243b4c7692423209c3944791903e1e42907c60f0452483609188008f1b20943c6520b87de107c04487b98f7220943935209802a006c08e52078086105a346c5b50dbe1a342ad520586b2322a410c3bb07a51c7e38f8820880b0fb42025203904a1ee2900d201240640fc121902ea407096c1279026a40340a48288249207147fe0f68204a3fb01a405951fb874a1b9a344c6df0d1147e670e86cd1c1d47de39a876a8d131a242ad51f58d561bda8f9c14f02f547c6230847481ef064c2c281ea81e703cc00580f6a3df0f0408381dca3bf0eec8ef51ed8d4e1a842da51eb875218bc37546f98b120f5c1f5c7f50fee1ea20f3c1c703cd060e2b386f882fb05f4006818287d307d402085dd066a09f410e40bb87d60ddc1f440b98176002405c51e9809a104a38ac4c500460054288850f0c0610ba389c0070e2a1c4a311c62308d110ce03b8432a3cf162438091e5906e1fba219c3f70a16180c21951e38ba210428edc1f704f208f226fc059025e137c82750138b7e081226fc12f00aa404c097805700a20fdc81c860723b5136e26d84df0ab547862fd823ca3bf0e7c1eb51dd8896471a8edd1cb0866414428586cd20b147661fa81f5009e00928ebc44d2391475614a82ba8e8f209c3a34815904a20528e9cdaf1b5a156a8e8d1cd1005473e2ef804f08291ed63f687b4a39b209c3b451cb88a247262fc91c68ee3012c19c817e8e3b1c743b8474b8e3a1d2a064c1cb0191465e063811c8ebb465c3ae442d87ee10b28e3c3f7085d47162ff91c38c0e0b8a8ddc3f72375470610580248e4b1d942c487250ff146fe1bd82e6a36746cc3ae51bd8ca60b9a8a2c7210ec11f4e8a287d2a377181c21751b98c0a08f28dbc1f7047d46d60a7819aa36720e43f751b182da05cc01251af852a0b9a8d6c56309cd46ae1fb8432a35346642c451a783ee181c11f47b38f661cd640f8734a34b0ec41f347cf90721f3a3a4c8190e91203e40f880ea3471a1c35651a18dba1be28cfc8270f614676303823c800b001400085c30c6a1014407881f0f65466e3a987f08e431c843e94781905a1e028ccc82b0fe1465e41c8828a32b1ed43f6876ea3270ebc8b447e18f62209c3f051918f36208c3aa518f8326070a8c6c7b1104e200a8c5c1c7039604728c4c3bf078630928c3c29505c546162cc86bea3071b4c36b9060a303419436c907ea2ff1d64419517d83a61bac8bdc0cb0c4e45a28bcc5fd0d7d45de03e8f08a2eb20dc4145173907645c64159160a2df0ebc1f05161874645828b6c36307c144ae1af912aa2d707e40fd8394a2cf459c1ea5169852a0b028b3d1250e01459636e83b70c9e1bea8b1c067016a002c08e51618d361ba28afd14b07a9457639087430269456e3d28753905a1d4a3a2d14b07a51c8e3918744a2b30da4825515784120ecc15d5155823207a23ccc82d0f31454e1fc83fb0ab5454607582130585453e0e886e902b21a4c274514d852a0ecc1ca514b90561e928a4c1750389451e2ed84168ff71d9c091c8250ee50486090801302451eae39287aa8f171c943c547118e221fec2cb5145903620fa8a1c70105ae20fc3c4c81b0f1145062bf87008f0f20e43c3513f829e009289ec1c703d144ee25f84e8905720b4415513983ba44de3d1913590721d72899c1dd226321043b1c7f70ec520de41c8836a25f032c160512d86ba44ae1d683e0a2530ecc15e512787ae449641b88390f45448e1dd839d05de44861eb80d1223f1ea488ec1d30eb31c8c3ac43db8ade16221ecc3db06de0f6288dc39d03a144662b983bd03b5445e312838f0ab5) (ReplayFast.packedGroup 6 0xc643db871d040d4c5626a8406a627096c2219194a623010415f51958b9647fc8ca8406a61f177c10e530d945a267c0c389b4a6170ebc1f0930987060b02983c04308b202d2982c5df04354b160a380bd00624b12981c069036e02c2962c3ef258a018a980c041042d4a9e01c83ed028e1d24953529d80da4a72967c03b080e081c26592cea5ff179c12a8228a5fb015c12a92baa5f7006c0cf528f8be60194091928f04514be616e92f78c0246da264c2dd2025018e03184c8a5eb1e7c3f8478d80be4a8c168878ca5e70a742da52f189c61062977c3c907cd1ece2e180bd006a0aa406e87b308094bb6272817ea57f018495f52eb866e1392974c7c30ea14b9e1e383e4a5cb17fc8d54acb8aba139a4d3c5370a3e269a3f5c61f0fd505be0b781568b8f171c2034a5594aa2e5c0c38acaa5c716f441352db859a08a296ac043259b174420a52b98bee186294dc3c903c54a662fb9298a15728141a68a1ea12b42548559097049e4282939d27308414a362c181e4a4fb02f4389527989c6451a938c06d085920e60368838a4d3119c0644e339c6238cc2ad47198e321de2932d1f50b7a00e4401919f080d2a9e28f8537154d486e2f2841ea41f017416685e7045147d62de860ea307488c8c0d27124fd0a86150831706e945562eb8414a22f1a442da50a58e1602ea84cc5832279425684a90a50496426284ac25304ca4252809c60104751d263a48006907317e42184155a2a60552418c6050d7d08b602e822c905b094490d48278bce483a412c5b92599208e2f592789037019494d4819875220c23ffc6e1222d1ff68c191808fef0fd496d47f580a64ae23f6c05724f91fae1fa92688fd3019494647e587de4992193c151064d1f8e0f690128fbb1b748fa420383da080a103c1ed040d10061f6840088070fb4201440987da1022112c1ef044910861f78420845307bc114422783de089a3edc3cb22a9108e1f784228f5b110c96a47658f5a1d923adc7ad0eb51f2e3fb87f48f431fdc3e542938f420a4a38dc7a10e351e563d087948e5f1e84397477d8fda1df238cc7ed0e311efe3f687be8e6f1fb439b47c990361f223bdc81b0ef51d0e40d87428f37208c3cd479f905a1e7a1bac82d06e91f1e41687c68f8720e43e1471790321c5a186c81906191cce41387328f2f20943cb4463904a118a387c8250e1d165e3ff85968fb31ff42cb453f8fd614fa3ebc7e90a7d1f0e3f1853e8f3f1f9429f44bd8fba12f23cbc7d709791df63ed84bc8e2f1f6425e44638f86118a1bac79f06e90c363cb830c85271df414940078e2e001a387c70f000d1c6638c80068e371c6c00352a380be4a8a93fc06524fd4a2e21f928a868b0fdc1a2423f83ee08fa925c1f5249508162e28204a447019491140f7838e03da311c3f90c45060e36e8182a3df15f48f751e987ea47a2970c3c722dd478e1fa91e282af07240ab46918dbe1a4211dc1f7047508e60fb823888d30fe4234421f83ea087a10ec1f5043908660fa8218843707d410d423783ee08da209c3f5082510661fa84188c4b1b8431246f78dba1bda37ac6dd0de91bce36e86f288630fdc218431383f60c4a10bc1f5042d07960e381e483d7071c0f541e3838e078a37dc6dd0df54b7e1d586e8882b0fd420a441187ea104296ec07523714abe30192aea3b701d48ed51a780f2469a8e7c3f5239d45962b39164a5b7121420a52d9897e1432162c18d00490afe15f837b05894b5e22791c6a4cf110c93352d58072499a907c24f241d4b4e03692d18bfe471a245c5d709154b3e18a817ea59b099430752bf84a64afa965c5430a19483e0f782cf241d4836906860ea3cf15c48f352c981624b1e005811ea58b1c4c3dd52c383ee181411c51b983ee46e2936c31502d1499e1f685bd24cd1a268ad83d089930fbc93641558d12156c0aa84c889c3054c2ad44dd89c21372960c1ef05a608a2203c3ed080d08ae0f7822aa57f07bc2f3822aa4f307bc95182d324f14af60948088a57700ac0d7808aa4db13d421047e783de49b23efc53f0fbe208c3f352b98bce49f295bc5bd0bc6183a95ac12f0111023e34385db011d4ace30286bc90131cbc404860ea563202439752a9828e069c0c5450983724aa2281c5090a054abe1fb80770a1610c240fc56309d1205e2fc842f87ee01b4217422d859a17cc0f792af102e207c3bb822ca55f125c32fc61b0cbd2036413880c8e73209439c52ad903e205a94ac2a90b8611c494a52ab8ee60c0a183c1ef060d4aa601f80b68f3b20e43ce8374a54f051c0d384d5007205a2952c3b3068549f60f7824d24f94a6e27a929aa54717ac24b841ea5370fbc12885f3253649fa950c03f01654a7e34386bea53b0fdc2fc8455085d46760fb919ca3c306cc05b44ef83ee4782275c4eb0a8613ba93bc06524ed105e1fa8416a53749c4210478d82161cf43de430784520c1c3b9c78d0ee54a6630c859d0d794a5e2fd827b250f116c943448b87ea01242455277a4ee49c42f852958c3618d2949c0c1024e047a948c5a70b520092947c2c7023d4a361f7926524fe49c693887be8917123420a447d891611f42ad45038a06156a945c05924ed08f60fb823ca51317e422692878ba21862047c4e3066e1aca046c08d0002023a942c3ed005e101a941c7530ebd484614e83948f6348443d85281805e)) (q (ReplayFast.packedGroup 6 0x3a54754803528fa38dc10d824104e609d469f8eb9025e111c02c85e528ff16f49ae547d87ea3a5401a82a511da034ca3c947b8cde3ae2a38c3f51d2a172c152803507ee3aa445c827b1a7e10eca38547990960fdc75483f51d2a10e412d87e311ce22e43b780ad0e5a34fca3bc05901113a862a3855907ea123c1fb946f054e17144768ea11ad635bc01d866f1ae6179421c947584b651ce98c87e29d4311c4750547180b24e3a750c3f50ce23a82a37c59f07ee0fd4a3782a911da11c40698e2d1d1a212c10d827304ea34d474884410962239aa37c1c91ad635bc6ad85c304360904138827304ea359c68b8d73005e111c02c85e50c1e200c403919f0e5a101c04584cb034606b40bd8d4ea8c70df41c782c11aee358c0e481cb1af651b40fb9463004a090412d859f0436356aa36cd7b1aee16e41be838f0582358c0e483850396357c17182cf28d20a9c6ad81f523b200946b583f71ade019421c8826a8d307240e588d511a60092a31c5e30b7207240e581f7004a0fd41fb8d6b1ade10e43078801240651a4a31946b854e356aa34c1f70392072ca34824104ce345c02080250b3e086aa34c1cb039247646b585e303ee519401283f70b3e35bc10d8439254609cc3078d4d1a2e201c01780590e5a0224a33c127231551960e581c923b235ac01380410096345c6a7844724ca183c26c88071afe1cb42ee9465035a359c1388218a8cb072c0e3808d2726049c08e8d4ca8c70fdc6b784392546239c6a694618962462a3eec565076a1f7210cc3350431517e06d81d2a8bb05d41b081c0a763036c0e993b108ed516e8af86eaa8b307e40fb82e0a8af065c0cc8024a8ab15c43cf5453897e139aa28c33905d1513e14d82e6a89b190c31d85b48d531a8c35485b4a8970bec03e8138a2870a4407f9142a89316942cc86b2a88f16140c981e4a88b16140c981e6a2870bc41e1865d2285510e323848ea88315bca1fd43b287b466c2c4543b874e03440e942e98bba087a172c2e907060b92a03c579280d50e61a68c54a86f041c32e82d6a86b449437f54338d361a7467a541f8ac2507aa18c3c705c550be2628156a85b0f1c8b6542b87624682a14c3b10e120f9a1f2c3ad06be0f92a13c071046d45061e29140a84b0e840ff83510645508e2ec821a8f170b5c3c5849ea7cf05649f35421878e44aaa0fc7092341507603a91b4a8370eb49e351bd81f246f2a0cc5d90431505e2ae93c2a3f71a6c8fd54158e0e02eaa09c2190bba176437d541186be02ea23bc46108ed503e322863d0b694fe62bb93f8a81b1aeca05c3bf0dfd502641a93c8a80f0f149fc53fb876e4feaa02c0e501be00923a2c7450dd120be8a586ea874b0e9441753fb8ac24feaa01c5db0829500603882e6a79b07f49e653ff8982055a9fec14105814fee38293daa7f31aec37f53f785764fd62ec821c905f0c843cd882f0dd14fce1b1809703854fc61d586270dd54fbe10493ed0dde0af29f6c20906794fae1d793c6a7d312fc28753e78d260cfa64ec6bb19394f96230849ea7c705641a053e187561baa9efc07100494f7604b828ea7b719248d040e98c9603a41605145a28a127a9ecc3c522661bfa9ebc57b08c21f4a9eac65d0e014f4e0af81d0a7a34a0c0e847d38e021f4c24f53cf87fa473c23a93cd81960afa9e5c6990dd14f2634c92dea2eb45d437453c7878e0f9a9e2c3c705cd4f0e2c0858ea7834ec423a53bf8742036c9dec16703a94eee2ae858ea7730d8c05d53b7a76207529dac11505cd4ece2fd82388f171e2c3ea53b18f921d5a9d7c0a902854eb6301842ea7571e8441953a98bba08629d3c3a522c2057c419875903a14e96234855aa747012c10b53a18ba608629cfc07708594e763a187608f73015c21f85f301161ee421053318b964cc29cdc9a3132e041c4c853998ba64e5e020821aa72b095c998483988aa20e29c9c053025a021289fc06f227d4e462f98228a71f4cc40979212a71b1cb404652f980e24be29c5c02d025e484c9b744df8116137c04653898b7e183a9c3c07325a11ec601592bb0f62499a2e3c4d90b8d132603884c8a70b179c02993838e4e4e06091822aa6ff00ac2229314a6bf177c9af537d8ed2081a9a7c04b269d4b3e2e592cea6f7161489e5379801208729bbc68b06254dd603a823ca6e7012c2ee833904394dc60248412a6df16fc998536d8bbe013c20c536b8f4a0f529b4c5e5088200b49b3c5bf26b94d96017808aa57b00a402992bca6c7053c199817ea6c309c48ce535f809e105a9aec80901114d6e0d8808ca6b3112c3fb53578b7a4d4a9aac5d108ae1fda93cc04d24f11fde02487f6a6a7101c20284b926a311dc3e487d689df09d427747e78bda1f9a9a7c27f0ba64d36199821ca69701e48eb53498bda1fb29a3c07723914d0e2e58404a67b17e499e46258bda00a4094934288cb1194312534589aa46529a1c2d32683022499fd21904514cf62288344a67701d427753398c0e08ea99bc05325461ee4043533580d602da963c13f258e02ca999d18d0c1d4a3e033813b01824a3a998c033054a47fa997c0390632081a996c06104554cae2ee821ca653150428853278b32086a992c3b322d14c8e0ba913aa643063c0ab531f80d206dc05b531d850201ac277531b8ba6086a98cd1cd1006183a98bc60725ad1c7601d85cb262a) (ReplayFast.packedGroup 6 0x441be838b009a17446a7833b0b6a0c6433e88d91756196c3884d1f8bc6183c22091a71add241e1be838f0582072c0e38dd1169922666ab85470ab202b4021848f06fa0e3c160846f1c2a245c0e581c71132241c102876b101e1e4494a8b551d9e367a5aac2d102560c0a483c0430396071c716847117662d5c168809f0236364a44cc04311322d5471648998482010c12d8243120e11c474887b71c8911be2378e148f6f17ec11d446f8a8e15640e581c923b2123c056804b00820df41c782c10f6e22646b58d171a9e170c2378d5f047617842fd8d7304ce5192237c24d08dd2266154889916ab11c4483cbb30cba2fba44cc2a91a6a04bc44c8e450476181c2fd8e8d1d2211041338b55096226fa44cc2cf049a2d323dbc04b0082072c0e491d9004e090410787b70552226469a8dc5025e241c722890b859e17b402b83030ee608a2483c241039607248ec827104ea39e474881ad0bc6241c41292b109bd241e22091a71d19226615484710b864a545d98bc510220b3c3da84050812059c6dd8d1f04ea111c6e647b78482012c02081cb039247646b58d171a9e170c2378d5f04ea35cc2f1946488df0b3c2f6805704521dd48cf937e815b0df41c782c10ab207241c28547039611bc3db81f503fa476424f80ad004a123c1fb889912160aa4a378d7b1ad635bc6af946d05c60b3c6b982810c2e345c21d890692170fdc2a38559091e0e3c1c28d771d963a547548d3f05c6394416780db121534fe2f58035048209cc13a8d3f1d7204bc21d805928fd2266709837d071e0b042a38559039607243db91d9091e07d401280ad03fa11bc1c2946f05c63a823dbc46f06fa0e3c16081c9070a072c3db8899122e52146d582e705c607dc0128e371cda518c6b986791b0d39b61fa84711c0d38de48b8d771c6e034c06c884b28f23ae409f947104b234fa6d5c9170392072c0e394691cda3a847658e37059e0b440198e511b5607dc08d8025024e169ca3c823b1d720904a384ea1a8d2072c0e381250392072c47881f7004a0fd4a414e6da8d2072c0e38d7b1ba30b440928d4c922f245ca358d7691331edc237837d071e0b042ac81c9070a151c0e5848f07ea00940fb82e3112e23c4a348917113235da48bc2a5055238da478c8f105a20b3472a48f18ab2153c2a385551b2a238616791d2912f072c0e381248f6f11bc1be838f058215640e483850a8e072c0e38e6d1ac639c471387b70556123c1fa802503ee0b8c71f946905a604946cc446f86fa0e3c16085590392151c0e581c708de39b46b180ad1c4e0aac3db848f07ea00940fb85a9112e38fc470824124f6081473287670be601940918229058e049447781071b3123860fb8e3f116e09243378e688f6f389c15581c9039652142388e6107ea00940fb85a11c7e105422c84571a5e0a2412388b6815b358c736837d071e0b042ac81c90a8e072c0fa91d9093e00942478e6104820fdc23885c3006a399447680d110c623844ac8405015a1edc697872f28ed238621c843b1cd20a0469748999abe35346ad82cd054e51a224fc1c903962262237c46f06fa0e3c1608ea10392072c24f82a70552356c0fa80250b3e086c12082a907ee35bc0e581c9054e356c8ec8d6b0a8e15642478d5f071e0e1447882e11a9a2384166862f121523c603285f311aa345c017843b117123866af838f06fa0e142a382e11a9a0b3433891a1122d22e60e581c7024a462c16381272681127e237837d071e0b0475085590392151c0e58dd1091e520424f88d5048251f444cc21b03ea167c012449f86fa0e3c1608ea108de37442a38559091e5204a4280f90ca607241c281cb038e2354a4481f5004a167c47888991172087c2be8461225a127c47087d5077a1d940ee54898392072ca458025291222e2a45c8b7291319bc1445487877a0f52a42c1c9039623ac4768024a9030e3c0e483850396071c1709469290600944778897290223aaa41c1c711e223b444c9481820e367c2388d4ca8fb51f412182591a5551f6712824d1a4d51eea3d825b049e3892a3dce35048639326e8c37d071e0b04750947b1ba2096c121866f1c9951ee0e581c923b237e26e8c1cb03920fd401288b7038e225c47791d9070a19bc14488d528b251a433881071b65235609f918a88df0df41c782c11d4207240e58d771ca211bc01281f50b5238dc1528243116e374474a927b1d5223543ba91cd26de51ea93dd1c7089e11341444dd186fa0e3c1608e5103ea38dc1218d77054a22dc2d485590a8e0ff4998848f0ece23ac09180d31092235475491c7239602b414448d58396071c2f9806511a911be1be838f05823a847288d770ca6072c0e383f507ee3a5475480350be601942378e37054a172c12191ff1ba21d9a237ce5107ee3aa403285f307ea3a5401a859f0396071c10d821f048211bc75c82811a7e04bc21d80890e4e374609188d5a5b608a493d8daa88df090472883f71d5201942f983f51d2a00d41c78385087216f46e8947d0f6a1efc2038405083e108423784b90aea1e7c3e8849f01f20b3417080db11a951f603285f30396071c3bc920f045236ac1638ecf827e046a6e8c3f51d2a0fdc75484390c1609047288065006a34fc146812f06660cd40448dd11d9e1ca48cf85c69d4315640e48547039607dc01283f507ee167c2478ea11aee))) (q (q (ReplayFast.packedGroup 6 0x38d26b5cea91ad5470e6fc82571c093b3e2ac854f0a8e15546b782a51c653b2e71282cd1b253ae64e580db137d3aa61528e2c9d4307d402080249d2b0d841424e85a5721442740c08924321f9a73cc143138139b61318e809ca3357c72a8e4916aa365271ec029005e35aa71bd1f701b938ae3fd87e69bab00b40148d5a9ba309649984dc9809651426d5c0db13ad361e1c783850396071c09291c3068935de7468d171c59350e017947e9a7f356c6b78d1780b24da25d5c065104d2d5605e812b0f1b125c3c649e184b64dba483c0590841236630f921c9173092471348978392151c2aa817b25d605e2408c5d70e6d202610982ba8f67016402b8e65233a38fa3cac24104d2098472e934d1c4d1cde2418414860b016412e83048cfb0944182c1b1011502fe0e481cb252102b633e8204800b38040028e12814301540d28084800b02b41be838f058215642a38555000a02fc1828737008600fc24784e70f6602844048b5508ba114c74887951d192026154847117e2278426a812b11aa36223d9c5550a8e010c01f84e70ab2123c18282a9101211c45f884d50f664b446e448098086381a3cac5c504b6179421e87948fff02f409580dc8f6715642a383fd086e123c5f54795a632081239bc0bf1a450c160138d170086010401f8d6b122e356c6a783050cde35ca182c25b0fc61dbc3da9266817f355c00280ad004e0df41c782c1025e0c1439b8059017e1e4c6d38897058e0b74726824d0be608a445c8775087647347488205009e38d23c9c0590b72099c22085e526b902fe02c83ef025e009c05e8793017e3a44027804d1c6a37340f68259040a1d9c3b7870f0e5a056c04240bf825e10ec05f47938b72099c22085e510124af239bc0270e6e04bc1548ea504ce1e4c3ba878f06060b1c44b8da3241e4bdc72447938b7215640e4854f0a8e15540e5919f239a081471991d91d1a11c422384048e6f04bc2ac85470bfe471c21a844b091e1cdca3087948e6f04bc15480bf0e6e3a44163826706064af439687928f2b0aa46cf84710962278239bc12f00a602fc748873704ce0b3497f921925791cde0298e911c8a16e4133823b271e38b413886d91cf119f63b7872d09bd11be0e581c705ba0492182c66f000902fe23887b2800b02b4007801106fa0e3c16085590a9e0e142a3838b0aaa1ffc23782e3000a0904182825904ce098c39b80bf1c763af433e8e848e6f0e2c2aa8d5b1ae6359c33ec5d30bf646e45d540bf8a8e1564056854f0aaa1ffc1c7838508de0b8c0028241060a0964133826311b2123c1738027001e00441be82c1025e19f470780bf08e24cf474640bf8552278405f8e2d1cf24d8474640bf8552071c57185c3252a204440987370f6a1e5405f84088cfb19f474885c3252a11c421d88e990221ed4202467d8bd60fbc154861b0bf6241c7158e790ba6170c94a84710b6a202c474867d0e21241e2fd838b0aaa476c8dc89070ba62eae2da82190d21241e2a7841b0aaa145c7168ddd1c7a11c427f8bf291b3003c008838b0aaa013c4838e34860b0014120838f070a11bc17185470a9e15642aa87ff015a003c008838b11b20c141fe8b5504b634ec483c5fb0ba246e42da869108ae497a182c8d91a2e0aa41be838f058202b41c2846f05ce385401385590a8e072c0e3848f1a6a170c94a84711022204c57187370f6a1e54204811d017f03e4163812701ba0c145f780bf077a0e742be81dd0ebe1d4c3cf84cf03a123661c7838508de0b9c09f81cb038e0e3c1c2846f023a0b9a002c38f070a11bc17382c7015a0df416081cb038e0014483802711b22eac68b8043008235ac48b8d5b0b860c0c8ff8d27a39a1e3a5d5c2a906061e3c40691cd252a08145aacb55009e010c6934b559a6a010471648d98ab2151c6bd8d430552010c2478e9908e22d5c04f89e0800b0e3c1c2846f05c60b9c16380ad004e001448b88d90b8a47fc3b5879106060e3c1c2946705cd00161c7838508de0b8c17380ad06fa0b042ac81c90a8e072c0e391d9091e0014483c1270239001602581cb039247641638027038e00144838b5517560aa4181878f0f2620343969295010a37140d181a51a3f49746f14bab9ad610ec5d54b55839607248ec8b550111241e6bd8e99055211c45e94005839607248ec8907000a02345aac7290e56467c3c88303055235ac6a785c326fd001602a81cb039247640e381a316aa066c30d8d531bc60aa4238800496ab01646ea8ead035a4d84742490780b210d45d58b55120e3ab25d5c435120e35ba5aac2a906061e3c40692951d1a241e303834491b3009c2ac854f0a8e155448b8d5b1c7604bc46c83030f1e1e4c406872d252a38b40268db91132137c042843500b2241a44cc1c9038e068c0d2819b1bb911be23788991bf1241e1a28e3291b3178430385fb1c6238d402c85b908824d7244cc89908de2364120947d04b2096c11d85fb1a75236646c846f1c2a245c102876b0f222d540e581c7024a363a46cc89906fa0e3c16080ad08de385448b85470a9e15642aa87ff004e356c68b85c504b247fc3b38123120e23646af80570fcd236630d8d5b0b8a009c12c91ff239a200c3b7872d0ece07b400780111a3e35cc2fd82791ace23646b583ed17561c4433e86150b692eae2f58d6f267a35340d8939291b3359c6ad81ed001e) (ReplayFast.packedGroup 6 0x1ce43358dec8e73179403147138bca11040438d4d1aa61e54387c7272406018a24fc441000a01440438e13093e00a46a68d5f104619ac6bd449f800a11040289267010e384c2ac854f0a8e155404487270246127c6cc8d950fce474c3348db2893f1104002805124ce021c04487272406048c70992a3093e021c2208e13241e19ac728459188d608ce2de840483db17cc3f641899c2639a46d38d73087e2d5439d41098f6600140289267010e0e3c1c281c7243e37546d680890e521c9c8e692030fca0fbc11982c705c201d411781091cd238d46b98da71bd207b49c782a5017a1c4c2c88ac103121082084c3ef24ce001402880871baa022439387392406179421087eb1b26356c6ee80bd0212062445f870e8fd7499c0438d168fcb3a947328ecf0fc638c2119c0051a7e499c02880871baa1ecc6d680890e4e480c119810b1a2e35aa119c00500f60a24119807524ce01440438dd51c261ecc6d680890e4e480c39491cd002e39a471a8d731b4e37a4998938f16aa1f9474885c91d7a3b143f58ec09b5b10fc2248ea49a7f375490f87b324ce021c0e3810b0fea34fc21f8ecf1b464bdc5a64d3f810e499c3d98dd5021615642a7807b000a01442a3855501121c9c9018e791a7e35ac7194d3fa4ce37543fa921f000a014493381c71a7e4e2c15292f71b4d35ae6c992a31c751fd69bf8e651b3239a473885e3092e482a3d9c07b000a01e43fa8289070a01cc1c782e100a200240438e130cd620443d98e4d1c4a38fc6af8d6b1c89204622588108f67001402887b31ce23af471d8d7b1d3235ae223938a8f67375490f800500a2499c6ab87790e5a02243d982d3169a36b46b584471d5136b673484471cc1355e2f687e704520b4c6cc47f5800a01cc03c8051010e384c3358db90fea39c47308e3f1b3239a46b184470c491fd60438d570fea36b46d38d9525c6367a3fac7950e4e1cb409188071b761fd49a48ebc9b77393472a92b71c8936e6225838a9aaf384c21a838b0892111474847b39b4e111c6cf4795a57a355a39ec5bb0c1d16568d486ea8717120c8e7410ba6ba384a043ce13048219d40859361071617340028079048219d4085838b0b9a00149b0807100ea0e3c2a783850aaa16541338ea51bd2369c39e80871b720b9c75e85171d8a0b44962473d9d4a125c39dc66b1d79165633a810b26c209041c585cd000a01c403a8e651b321e5424b849f8cd639c21c5c38b1cd20984713438b84ce096471a410b893e348a043c61f0cea09041c5855526c218046dd93750f2a099c12c8ea51b4e37a471a83ef00b204b42ec85cd000a35cc00c8009005202f490e821d04360ccc19a829f1b9a1a440d2814725860b1c085873b0e7a1ccc38987bd0e561ffc2ca9471010e11ac7488435239d1e5633a824126fe37847328e690f6609842f28e27083e17642e687c1000a499c6b1872f001200a40438795034a36fa6ddcdbb04d2099c72e4dbb9cda39a22e6c0470b9936e61c78385258650048dc48d5a8fa38fc71382471a5d22e60d980b08b9b176415c821a893f22e46fe806b0b9a09047008005093e470a45cc5cd1c0a092c70045cd848237c42e691b90cea47e241cc489245917366dc81b70482153c2aa88d51172173422a8e85107122e66f888d507ee3a8445c48d59be223546dd4eb3827600126ddcdf11b7209049b48dbb015602946fac1cb28f600126ddc5cd036e153c2aa850f071e0e146dd4df19b7206dc120809900ce01ac03693690a9e1554287838f070a17346ddc66725720bac6dd8dfd1be2368c7598ead05a613dc60f4df19c2a13d460f865d195d378e1698497183536ee2a7838f070a0bac2aa850f1b16377c6f28ded1bea13cc16992909b7309041c783850a8e15546dc948500ce01ac036806905c2377c6f08d8b1bca093c12182cd1bd237743339399269e0fa46f68dbb1b6a37c427684971bc6136462054859b7207240e3819b1bb5127e15c849e9b7336e4a41c009007a0012a3dd22d0c9603b2962c4ff188522e6a3d8e69117238fa6ddc45b0c964b526dccdb902820014035867526d136e639b81850482153c2a38555017202c421a845d08a60144033806b0a1e225c2738dbb1b72176410d82b9258a3a446e694831d494b160f785e7049e36646b18e65258a36fa6dcc5550a8e139c2a781850a1e36e4a4294831d4a092471854859c5a09247484db99b9a09246dc4dbb8aaa151c273854f030a143c7248e451b76520e27a84d5034e2adaa40c24d059a06a49c99219044951fe4ec80db140551e60248485245951de1c7837d039603bc0798047057951c621d841ea8df0504a36c03d016951ae0e481cb03ee01e401252138b9600ec90991fea8d3091c0444ea18392072c75054678afe0772a32c9170556389aa31c5b904aa183aa30d13707a951462588120a6ff39a42208e64a67301e499c536f9a4638041338e0ea6d33804707824f1bf94d869b08e3f04ce39329b0c24d04aa39a29aec6691c4134fe69f8d72a6832784693cd2706054bde560810716b14bae16792ab0fcd4ac61258b608e931d240b45291892e310a40dc43f103549ee0d584f50f71499e0028e011aae04ac0978d8f00ce348a8fbd267088647da933ce8d087a3a428fbc4371d49001600291d98cee388239bc5d70086116439b449f8082127a754cd73054a)) (q (ReplayFast.packedGroup 6 0x4bc22a7c459008602da24fc45b102d108e034814f0366067a114c2290846099c12a8fca88473f541268fcc84533bc4779824f1df1061e77882431ddd058e17a8fc91f96091c779410b8a7214dc2938cf680a307240e5805081370c7c1034087a41a08a2001c003010e348a04ac3630509021e04d80870127019c75940879c26021c04a806d0e6e024a04ad4830129024e70384371c15021e04d9483010e384c0498095893e0012049c38f0a9e0e142aa81c700da0254035806901260244170850f16ca2954211409b9c26520c6fa810b2906021c709854f0aaa01b4035809b0132019c034850f02c60e141c782e1038e27044c989a913a2061c211c72b1bc1042e709854f0aaa1c4c002926700da01a4287810b084639946f0855909ea28b2211c0870e260014933838500d60e3c03382e10846042c036854f0aaa01a42878e13038e156439589c9012e4c32395cddf059a362a2acc73723ed108e036854f0aaa01a428789ef138227dc04b8525132d042e389800500da153c2aa80690a1e0e14035838f00ce0b8493380871c26199c08588f10ab20a044e0410b870a01ac1c7806705c201b47328e3f0216108a2acc00500da019c1c2806b071e0b8493388f10ab227bc4fb89f3083a3b3a389ce13290620e2387c06510451566933838f06fa275c4e082810575127e0a0883888df00ec2e591fe884739940328e71038e019c0348d991aae378424b82d30ef22bdc5b487bf012e108c0c38a74883f192c0774163824e20e493340038006384c3398e20821717ac2f98e548213172c997408f82ce05844cc400380061124707405183ea011c01240039c1e023c03d8e1300060fdc0288027005e00b4015946b08de0422028ce130cd6023c001810b00a20fdc043816328d6012402280471cc2107c093812d2316367a0b1c08f0006042c02880871c2611bc722849f00ae39846cf812d02c60222237c5d726b1058e73088f108dd01467098489010e0024028807900e648b40938811011239149c28d9e8217000c04780871c26072c1fe810b02c600240288073091219ac41c80f5024e0a7c15c80892426389c765846e82c7384c335810b0b7a0ff400183f7011e021c0b18e3f00ae156402287b11b7d15667098489010e07240e58839004a03d409381f5053e484c7134163893e23c40b1805308de151e096808888df1c9c3968123100e4bfc6dd41639b2a151c02b88268217000c1fb808f00f251ac022810b024e38040968163231636220b1c16300f2021c09685470bc61354932416387ee51ac023804500f211bc0b18127010e384c24480f3053e156402987b08ab34d146c941639b7e04b46c4410b810e000c1fb946b011e011402385bd02c6042c03c838f070a156417391a68ab303e495b85478ab2153c2a38555093e474a0b1c009038e200c403919f239a1cb42038089011a01540d1816324ba36d20b1c1631131107e0e38e2d1b8a16fc74c85e30c1e201c396808d0142068c68f416382c6081a0c4c5bd0bce183a084ce2d1b8a17642e682b9043e0ccc14640038216023c7098003024e04247328e7100b220e401385e50196021c7098049008e3984713848901e60a7c3f187670ede480c3da81888213049c70985590a9e151c2aa812d0212107c8e988390c4b00248c5441f8bca021c709841f091248b407980270092011c14f8e2d0b7e51ca20fc5e500b2032c043802f256e200c400919f2406062620f8421092a12449ab4109810e384c7568489107251e40798027008e3a3414f8e31256e47443f14003811e021c0e481c7031207dc312800302123ab42f1870f256e201c3968089011a014402a81a303363792387c0871c2607240e58e8d07ea0124012870f00a24d9a084c0cb010e384c0e580590bca482c04487290e4e1cb48cf91cd2406201c21081090e721c4c74c872b091a1f8c14f80f48e2715d42de871308091ce62ba80cb0092011c74c8e3b0b7a4d0c389c46126a504260438e13092e4adc68b81090092011c6bb41098912072c389813d01dd000e0fb80871c2607240e58027000600bc016872b0e1e1e343898071004a0fd46bb82b902111c3e2ac854f0a8e15540e58e330e1e3a32395c1cb1d321c3c71d47138396367c3878d928c4b062404780871c26072c31287f5004e1c4a312c071093f04f48c54189811e021c1c7838505c6062402b849f1cca39c441186251b311c4e017802d1cc2389c387c48d057203d2312c1c7027a048224fc189011e385402b80871c26072c3f392eb0ef20a7c3968089004e04220c4c08f010e384c0e58e491a2e389415c80470213122407a408f810e001493380510f660424038806f021636b424f808f1abe39246ef80290bca1c3c044408f810e0014084807102161ecc6d6849f00de014493385e70c4a38f4014802b1ac635bc6a981891af6353c5d5882d0b76359c0478d7e8c4b001402880870bce499c9c18088893f001402892671cd235cc7268ebd00523a020c4cd731aa6357c6c184410fd104263d9810903123a94732800500a20024933810b1ade368c0438e131d5a1c4c312849f1ca11c4e21a844707163a3224fc2d11c26176404392bd0e561e44181829f043609c436c8e7c83131ecc002805124ce021c0c484410bca127c03a871300520224905872724061ce40318d8a8e73001403a8e13092e) (q (ReplayFast.packedGroup 6 0x73231bd21d02b20f643d287532235164e31c85930c6d4e2e9c58295026e0ed41df945b04120af4327839d27a9516e90e904aa71704dc1da938b04120ceca25c64906f1510e3a9941f873a074a9c5d21d07b21e8c41b83bf271550760c981bea80305d41a052cf8616474c96782ac9be30ecc6f8833aa7ff082415f53ef85fa448209bc137197d4fb614a83b527dd4f9e90987b2a7bf4a0c3d953d981a23daa9ead21325454f4e05784b4a7630ed4104864924620de49ccc1710675060e3238182a7230e743d9538b984232c4149c57b27a904de1498347073e0efc1ea87a506c204dc9c5938f873e4d0c767538b8dc64e16386905a826f0d1c1b09385073e0efc1ea87a70e861e9441587531d664bdc09b864b254504de726839f026d4e161a3839f077e0f543d2875309464a8a9c1cb6f01f62b529bfc06700de06f29b4c3bd1c7d4c368ce851285270a4c9ab930ca6cf4d7c9aec5430aa2123a986c3bf26194d5e17e8bdaa69307f41a0469783f63f32149c2930d2d46f68a091bd28cd0a4e14a83b3073e0a4c104915726920af2149c3bf058e0e7c1499353a43a0f529a4c62701964d16375917f1af54d0e41587531af61bac065862726494cee1c0833aa65f192c91753158dc20a641ca53139b4e2cf2746c57f1d191a5e34b8ead1d7a4c361cf92ff87ae1e943a992f6858b0644162469798420e7c17b91df0f4a1d4c8e982f723be1e94415839f0d2e4bfa982c06701691a5e1d982090d2d4bfe371870d25e34874834515d8f4a0f5a149c7a505264bc23c2d15d0ec11c8e09a87230f094bf6a1d8bbaa5ef50ec5ed4813831a4ffa373c41d09351a5e19d834106f21a4c31386e68c3b07140df806901690a4e3d2882b0ea60ecc14f92df1af61ecc97b8697019a187414988130c6904de64f92df03a204dc3498159010238145c352f78f4a1e8c4f9830b0f394bce1e081dca5e320ac37552e383920c3c8a6518b87564b140e841198232462a96dc21302e20d0296ad1eb275638b2967c1fd06754b168bf92dea57b1e0c3ab52a38f6632a2948c213245d4a0689e80c11cb949ce9168394a4971eac8ef522da27a031472e4de98c2e37a290fc359152948761ab8b86a427456c1eb520fa26e0f5a906c3411ab613aa905ca6b06b23db28fcc35706b2296a716c62f1c5947961dd83bd15f9474e0ac81d0a3a3515c0f351c386b229ea8cac04502f53b161c4837b071e3b128c5c1170049450e0b580248d230c4434851178096086a7e6c30f00493f2e1d9914d22d60c442da4fc9875250ec8bf86ea9ddf1a4c1a14ecf85fe0bf45ae4ecb85c63aa41734ec5a2d64bcc1ca4ec1877a2c5a75ec2f705fa2eea759ccb101fe3082756c3bb18413aa6038823c9d4b0bf4a1d915b07b10dce17e83729d4308241444e9986220e52746c0fb03b93a167dd86cd1f853a060fa8335042a445a73ec7b31a0539e66f883429c770ecc71d4e719cca311407e8afc9cdb1ecc5cd4e69842a0afa732c0fb01fe2cf2730c297023d39760f3913d00de047a72ac049083139468e682029c9b0bfc17b8b6e9c933c2481c8e4580d608da71fc0fd0afa077271ec213057d38ee15e8e35864a0e52719c2f723bd38c61ac90689c5b035423b4ded8c5e37b2713c29908c938963d583d49c274b7c0ac869309d520661de81dc86e70e7c8f58819106a0dcc3d583d69c1708241bc833a9c0b0ecc1048379068537f66ee867a9beb0a548944df187120b0a6f6c0d505611e863d087849bd302bc3ca4de5876608546f0c2950579377e06a944a9bbb198433185b49bab09649c745278872149a6e6c057290137162f394629b7f0e7ca2d4dbb874e4ec233ec0570cf90c1621f8304815b00cc0564db584b64e2a3d8c4430f6136ce01d9312847f09d499d407980f208fa04dc5c9013536b602c94709b4f15ec8a140a1805602826d1c5672885367e2bf93d89b330e8c9e944df8052137a6cac3b327d9364e22492fc9a2f098468b4d8b807646526c4c03926292a9e2998aa69b07017496d477d87e61df23cbc3f30f2d1c5e1f98716897b0fcc25e430d83e60c32149c1f10525118e1f884629aff0e9ca2f49f78afe27da6bdc3ab03a51c4e03687129aef00ec9a14d6f80ca4e4210cc5dd043135ae22292808b8f00e42e34d67836a50726afc24f241d1f6e1e490988cbf125c2f582d10cbd1cee0e387da8657176439d4151865605422aac5db0aa9356e02793049aaf0ec4a0f4d5385024e626a7c45b25a93536027924a9a7f0f24a224d1f8d12517a61cc5830b1d2bde1ea915b28bd29568e7848b057528b62bf8829106a44d441b87ab03ba450416891de93ef0f1437f49f387561d4c41581d127ce4b7a4e8c16113270eac0e848f1876a05d4355833e917f22642da86df0622453244cc2310cc6461a41cc35907b120b61c1882386ee0af240bc1dd273a04da3a4c0bd00621d22408c70723491fd68f286fe8a7f118429f437987120de410482bc8fdb0b8c17380c127bd1fae1cf93ca8fd3192c16047e58c9e060a3d9c0d303a51e56104828e8f1b30e432e8cec8e77011c15c821e8e73175446c4527805e16f42f2852701161ca4393919f2406101c28d89068a4f179401785bd0a62149c9398406847f181c8d58585047e079a0a8c15126ed1cae02b92fe8e27114ca374559a33e47349674555809a) (ReplayFast.packedGroup 6 0x30245dd839d1d7a0eec9eac3d7271f452c96f4d11a58a34429c5c6030d7d4e0e41b829317f929ee1d693d5268a29ec1e1943b0ea2381458b534582c62f6a962d2c528754bf695e82aca1770f24895425f84be42ea376c75b0dd9314662892c525f929ee0b18a7aa687034457551f98a82139a8cac5530a8a139a53dcafd078a29ea88fc7511ce30f0c702d1351d19312ea388f0b207609548304a7b95fa4bf43a891351ce2519a407c80f05e20bd45ae480f96de0bec5dd463994f614c4625413581fe04d20b1c1630c92049c8fc863902c6459410483b31c0a4e2c9ff463982c619241d991f90412378431c880f1d5a0d1c9ff80cb19bf0e74557d11f07a9203e0b183b323f208246f08aaf024e4d0c35582090766512c9ff833b057a03ac8ca81f90532008c00a86a90c260a3c25180b28c730ecc8fc82091bc22abc23581630d5618e49a182410dc60a7c18a8cdf268a0cdc7fb8fe90b8a080c3b5880f0b254d161d991f904124e0a557d345271e3ab41a381630d564d0c1ce8aaf284f456c1ea538f82c6049c8fc82090766512c9ff833b271701149185383857a0e0ca444cdf99be2a829abd497007a4d5a73ece7d154147e631c91f926860db273ec3370d563fb466fc16119bd1f4e2bd87d2955f0e7473e81d10f6605845575375873a4dbe0b081d0a3f34d0c9a291f920960bfc5c353458c7232529a1c639262b04dc64a432987120ca415e52ffa3f22e441ad8aa09c9b39345c882f5185d45de79790bf048e42a231cc6391022058a31cd17702c60e0c1ee8649076618e437a52a38766084c9ee51b98b0a06640f55177a82a058a8a6c7070c9219ea192c0d3039d058e97f8163064a0f1c64a4eb380d646e2732c3ab0f65392632e8fbe949b03fc66c4325864a3992404c67301750c960b183c907720e0c65f83b318422c5c746875f0ea60eac6bd92a301961fa20b1c1631cc908d67a1825b1e39058e8a68e4906ba0d7c7598163052a32fc09393150c0208d42fd9239101203e45c38a4d00fa348c1924a4da2ee293298ac3b302c639241f3835d1d6607dc14a823d1d9600640358b87271619b49b7514d82c63acc724835d038e0d7c14a8127170e4c5411a85fb10120c9403e8a94864b3c246928f11229a096c1928f0490130ecca4b8808a62b4dd475481e2a4e71aec65d5177878a519c8bb875ea4833c8c797824f1e8545de1d59342901320240584eb382c6461c1d98e818ce20f9a724d2e102c74bfca458163192a08841af835d284e4e3c610948d1c923ecc9c180fb00fa29320b1c1631ccb4bfc64a4e6187564d12376c8350dd9058ea4581631cc20d741af8c21291a49cc0338e651f6539861d983e706ba0d7c7409243024e4904a4b8e6118413a061d9835f06ba0f9c093821301625262730d177291a4e0c7d94163a9160d741af8e611d66058c1928e809d67049c9648b8722ee30820b1c06900de30845c38eb302c5490e33b82be9d0348b41d981c7262a1614360854906ba250c1f3835f024e3a0492192c929335274939cb8722ef0bd48bb8a94a48701dc33c86710c11107e20f82baa45b079c037913c9cc30ecc0939273245a078c9218e61057548b6610927329160d741af922d291a40e47849029048e2e1a916c3b3024e02c4a4b800d0576067c2c2922ca4e752640e3948b06ba250c1d983e706be049c109833301625274a4d8395245249cc0ab854903cd49ce1d9948b07ce049c1ae835f042602c4a4e92730ce25234a4fd0391f660b4c82a549d96de29ec03e8f071e12093c33c8f10a4e707840939499038e0ecc1f392732937380c6ff82cf0ce2385aa4cd48b07660d7c0938389061e0c9415d94992487490c0f15499824e067c2c29280a92f00f4058475d8eba1b92a4acd311a66099469e4d319a62397c1348e6aa9271ab419e54918c2616d2a47c6d70dd1523617a8b86a9174bfca44c3b307c23252a42c03d0165518e964930300d2002c0069463033d51f6033947d016152062fb86bea8130eac0e8875b281151f6005811aa8f7497403480b0a8e751cc12e8251204d51ce78382451e0951c6a38825304a23c42a38d03f04d23c1aa35c3c327f1518e2c28e5ca593078c03392c8a8bf05640e0545b93e620ea9f6c069033d4f7601e82baa7ab0f241f053b180d608f29c5cde50cc2198c9c58ddca71f08dca13807503c54e2e36f8fcaa6af004c07752ff879e4bfa6f2c6451bc94d4e96191a7046e01d428952ff997e4bfc14a9385076604dc1cf83bf26a60af4104938f23f24daa9a9c39f0c4e192c37588330eb24a8a97fd38505ee3082777c1591ddd205e07e857d102d4bc61ce83d69cdb0e7c3744b9b8e1a41a2361c6c31c45244e5758e8d177518e619a82bc826f04dc9ab8137073a0efc97f46378d6e27da09bc137076a0efc31b82ff0c720d1c1b08e4d052a19241ce82bd07aa0cd43d291650ea639b231cc637026e0ed409386390fca4ec4978463985fe0efc093891327622e6c1ce86390f65244e32482f7076a45949a9820928964ffc15e833b27da03ac07181f9053205ac48986a9004a184c9ee53538c920efc7269325073a032c0e986398ea61e949a946378c6e18e41a383d90f4a1d4c1ce92a28c7304dc324863722ca0cd41a383d90f4a1d4c1ce82bf0196074a31bc137271619240ac83bf0c6e4ffc065839d2426))))) (q (q (q (ReplayFast.packedGroup 6 0x474a9ccd399170d52a6a5494eb18d1544e7b58f0902523ecaa88c03d245d04de0058136aa1f002c004811caa1b0104058411b8036005408d550b8d1e0c4aa76c57b01fe53b2a84c56523414ef61d193bcaa0f08dc7228075037554162b284e4aa07452c4105501832a019c0e151d18b0a4742a44c3af078e5222a7fc255217d3a361e18e8ca4a3161493544eda75250649288d4d274613b2a7ec699190153ee0ff9036a9f340dca7bd3a928321bd2a7ac2d3217d53ae1e794eaa9e70e7c37554f1897e46b2346c6030d1953be1b19414a9db19749f2526f8b4a49ba3f2c3b70fc953aea548359150d4f7e9ef8e3e9813007400b8c08a9d30edc1ca54a187465282a73d1710f4a0d341ec54e5841a0afaa48c61529214e0e1d1938328e1538e00d8015023d344e34e8d12a9c3189c15f54dfa2b652c2a6ec649268a1bd2a6dcc5f069a3252a6cc66b057d459e1df9166a9af114c05954d5a88a1b02a69c69b0dd9534682d8fc5025a3c5aa67c01b001a03baa66c01b01dd46f689a88372379532e2bb857b1a1953261cc94b0a98f0bdc82d53e7873a4f9aa62d47d28e152f61d594bca9870d2ca138d98a983082c051828ea97f45fc73254bd9076210c18e8e24a97707d40fb8286a707059c9c154b9841603ac15f54b7807a03ba8b6c3c922d952d61e494b3875e0f9aa58c3bf293952be32386f2a95b1e8c41b93f88e330fbc38c54ab87ea0fe455c8da2a9530d341a98aa0a94f17e42da54a58d0e512435f54a38792204238cc0650e3235baa50d1710f4a52761a683d4863b0eac18e549b808a492238dc15d02ca1c6aa45c2bb0bb2522aa4cc29522d2525e15e8047291b174c10e548b80820872a44c29522fa20ec3af91bca8fb1d6c41a9160863b1d4c41581d1063a4b7a754c5fb1d5151c61d1816703a145f61d58753105645f28dec3c52379519e34d92c4a8c71a6496254598b321abaa25d22f05754c3e027930ea7c7173c357539998be0d2464a5383a3220c829a4c00d002a02c2376c3ab0dda35ea9a2c2c1057a4d0e023932aa62b114c2875313803a003c07752fd87f60fd4272521181e63dea098c13124214bde95e87a2a5e30f1c40843e5878e1c1c1f252c9906e502a899c2e705c601c49154ab9803e00440764aa9841e4e62535c57f078a076a489c3b50d56159437d4551878a519a0bbc40f02ee46b2276c563091e154427648399072010419d416382c614e42988cf282c72ae42968aa8826304c41ae835f02c62f6c89989131e12049c53593d8a3fb49748fe447988f24eac8f5521fa43e3252098c1312423058c5ed92f7192a0efc3a982fd0f4a4bc2098c131075a48928f2c69327c5470e32980f905c944ce5c382fb17b53af625f840b23593a6617d8b909cfb07e40fb82e29c0b45041e2857f2265302608e945890730cec41c821a97fb08c4172480f8dc248423c5c4bf0ac6102c272465b85ae01d417046398dbe3a6216bc2e705c2180411e41378012047a098c13705ae4c5409883b502c6196c31c8f6b18120c2c32383351cfa414c81482ab0f162eea31cc163026e196c06582d702624c541da8347024e03cc1858e7d1d5a337a16bc1310e0e04dc1ae835f02620ed40b1865b0fba0b5c31c93d9101d18e631c82d717f9302606880d317e92ff609383e71e123dac1e4934301f651f47d942d7824e060c079413182c604dc32d938505ae058c09b865b06be0d740988f6b17fa03444074bfd8792049ca318f088263058c09880d117b50b5e0b181370cb60b5c9c24a6ba92e00f400980ec901f29ac03e8b5c85af049c06582d717fa04dc1ae83c9101e058c32d8f0912272a5403e8b86901f4b24034949685af058c09b865b026232548f2891305ad04c60b181370cb60d7c1ae8c21152a04c458b465b901e0d7432d4bfd826e0d7c98a4a7b898a156a3c5c78b14d529361cd83d6922747941cd83d70f463084702931290730cec2ee833e8f170efc5fe8839224a0a4a381c3c301fe19742bd84610f15196e75e8a4d185d0b5e5f38c09073e448489b891285ab2104381413181f60f0c7028b870e7e01f409841cd878a38fa09bca7b05ae0b5409b8163149a0ed418581cd0cb50c2e2b3830a949b0bdc1788be6826f29ec0b18c2f026e3af48e1904a8617191c37d41cd874e034414881cd0616293295ec83713ed482ea1d82b1a57a0ac2628c0af0c2e0a3216ac2d518a2448c16a8c5102c63af41dd839d22424e0c3d14c5182c63142890c3bf07ad0b560b183152242339c6178be70756034416a51d380de066a890d1d3197d07361d387510efe073489082aca3a730841d682d707564d1406882f1052250ec3a887570f060ab40fe833d06170c2c1e1879ca24305649a44d118b0a07aa600c79d0ea250ea526c3a7067a0cfc0fe92fd23a5196e093816301e62f9c5fa813701a6482a16bc65b0d5629ec0b183151a223004526912101a20e9c16b51219a2203fc66c83bb01a2487c66f4a4d81a20e9c18a813705ab50ec52682d49803058c6888be7180204dc1ce8ebd077629ac1eb915b26dd34466178c5197760e7475e83bf2241196e53d869302c6512c6288d1101a20e9c18a82d7a8760b561e1829105e21d443ab87870e861e0c16b82d502620ac4156865b00ae091c2e2802d040e4e043b34d1182c61a4c53d8c51289603fc688544b97ce) (ReplayFast.packedGroup 6 0x3e142f280f304b616fc3078803239a2fac1538fa697d72fac5f6820323fe11bc23083a3006e4edc23a485b887a3e8a3e6c06b008209cc05a46238ce23e52264c4b3094e03cc3388f95099212cc25380f30cde19ac33884ad0ca6188c02c885b1a2e099c2f287cd025a3dd46b98f688f9b1794133805900f603cc4ef8a29144e272423083a70512473c6a184751f3a1f343c9875b005607526b9c5b91b8a021c40082f124062fb47ad92209a2f129c25986710cde03cc7d2485b88823e92311c4b3094e03cc3378671095a216c7d185ff25a210ac00980090b02188c2248d751ae611147cd8413082a1374515c5db2275216e264807b0966129c079866f0cd619c42568d1710b6217c4ef8a271f4e18bc51785612342355c379837706f60ed450d8a0105f20bbc4e489ef0512198433182e11b9247b49c38f5f02ce28aa68bc12d1ee24e1c7a444c98966129c0798671095a46ec7d184a7096619c40798f95095a129c25986710cd619bc07995ab1f4a11042f280590ca6345c09684c91eea16e430788012406486c4838f5b05fa0bc47a484ad05ba429461244c99eea04b422085e500b2194c2dc860f1002480c90d89071eb63d2c13884c91e913d6e2ba8beb08c24f943e887530f8e1e7c1928475097249927a5c2a725f23d2a68bc4411a2e27244ef8a272b5a09c47c087930c5e00bc0158a2f1efa3d6c2b092790de556b603d828f239e3e9c3c9802f1f3d56ae7d282671ed5021e2f3808685ab15fc1e191ef0cba1d8c16a55a9877a15cc37c55a7875e45f2ad2c0fd2a61568e2c183c903cd4d0e01785c3080d1da615382590ed1478619a93428fff01a401f91e08e6b360c3ff87350eed1dce3b98300ab43091485f559f80ce02ca95ac029049a4ad2a34c02d28d14a5602b824d011148862f9922091d311c401a88e9252950d6815903b048e3c2a909d213223544861df8577286a4482acec55d09c956062c093e8a8db5604a3655778ae255daacdc56309c908ee035823aa7a30eac9e8559987060f8aacbc5490b1d56561d886f4a3a30f248e855938e121bda89dc55d227556461d88707030518fe2fc842a88cb18fc232549d87325272ac7c107228956361d181d0ab1701c43db5379847208dc2cc93788a4f01642934d87a70e361a182c02d0609532e2b894ca902705b4409429387860a4aac4c55d1871026e01b809a8fdb39f43f64a2d877628b2a90c5372a41561e1d381d2ab0b0ee41ca4aaf873a0efc557532182d64c82ac1d17f23d544be4f98d7b071244ba979c0fb25e55606009800901d955fe30385b4aafb15cca1e55418fe21622a89d5132a823bb40978f48aaf7012420a4e55891a395273cce79082555e61ce86f88863166421855778fea1622abac571281555ce2b883bf0df1054e0a9817aaa5707d4a95529187660af494882c0aae309547205495877e479a698d4951a6155be0628394933f0e2476544c18a66267a0b7c4c102dd267e29b899eaadb3c24828825520712bde1d38af6aad719244895495a92a098c1338e82aad327cc3f852db8e4a1542183c2cf060d0ca61d9821325b60ca419d556787f616c42d386bf0a2d554e065941eaa5707e415e4ac1aa562b0417f9552a2430e7c8904ac1958226a2ab2c5d90ca14c862629320aac70bdc5d95561868e0702aafd119158e0f62183c5ed060d44de89b8a4caabb0f1c8d34e79809e39e25a0c51f0a522d02194c3b30651347e1d382f91a3d556e45b82fd118555661da86a90df5555e1ce9486998f331c4d5554d83ea5532663cd7f136d07662b9872503b12126663884d05de2122663c2fd05ee234a187c533198d039e073802482df0c3c0b755558b4216bc32853978bb24e5a990c30f2641553e8e7954eaaa726ac17c952aaaa3356caa7c4e7067213928a1c045228555360fb8284aa972b1c6df55498bae104272ac5d71ca9551e01f9143016d55161878342aa8700fc1a14ac7961e0d5c5635541825a04ac7714ab78a6e2adaa9fc06d008202d2a9ec0d12a7944e61de9138956f147c2948ab6aa7b036c4db4e3580824c12196c32d1c6954ee0de8333038539e61d98049009a39e2a9cc38906f60d0a372c6990dc954de0c9850eaa4b174c95c4ac185fa2b02a8ec2452051546629989eeaa2f0bc46164b53aa322d4a7e6d16b1f9a0e52821c2d1059a410a5d7c7cb0b112d8e294853314552d4e5b195172a4a2d4a5b1cbaf16c60bec4f65519aa3a5462a9ac5a50b321ab2a49c1f503f6524a74ac06700e23a52524c5370a522922a99c52916894f561cf93d49d2b082474a4ac9aa662b2417b82ff158554ce4d689b305e626a2564caf105ea2b22a49c5b30b42524a8afc7eb073e457a56cd53315b20bdc4d5553385de0bf44d655318ae60ef4a97c58923660772a96c0c1007a03c2a95cac915be0bec4d955298a662c6a54ec5371539549ea3081dca3bf0eec8ef8a4d15d9331629985291989549617682f1138d548e2948b30953b14a454e55218a3e29a2a8fc35513895466a8c89d705f22702a8ec2fd05ee0bfc5a6551b87360e7c4f352fb80264beaa8cc2ef05e626faa8bc2f505da2772a8ac01500120602a7ecd7f22b62932a75c5b10b3e1acaa70c3ab0ea620ac6bd86eb019653829c1c69d2705344e2ee86ae991353ac6898c88a9d71a6ca7e476981161da48ff411b8236)) (q (ReplayFast.packedGroup 6 0x1b7468986ad04120ce42658dcf035a022c394919f2686100c75d846b0ca1182639e827504e23a0c7a586050da23b1a195c6d90e7a0cac7a5860504e21822195c4410bca016439e827104823e8c1958e5f1cf63a24397820f041247d40178803100e467c3968233011211ac093812f025a35a491f8d9c86570904293832a8e5f1b7c36e8d12865706c47d18e9d1cc611042f2805904820cac7aa890686571f043df872f100e022c26f8825005635b474b8dc706720caa7aac4f10e7a3e747aa4fa38e7a09c47d186d51cf53e8e12085269f3b1b7c9594eb180964d8a72cc3f70dc2155c1c9854d0a8a07d43668e590d1a17743698e568e7b1cf46ff4def8dbe4e2a39ec2110e7a3e746f786d31a8d37be91e8dee8e7b37bc91e8f9d1f46048c4008eb10882090439e85e70b76183a39ecf9d1d6211047d181231002179c6f78241247a481439e8e74a40b37bc7ce8fa30ef21cb409188011d62110491e8057256a37143698d81240a0cac7684eb19f46048c4008f9d1bde0904758923d0bce460422391f4a3031b4c74e4fa78b7a111c9424eb18dbe1b748c08fa71b721b4c7584fa79f4e10d42258dc51d553e9e2ef839106fe15142a9935f0fee13a41608fa6a47b1b7c36e9180a4471c9c9018d42a40b177c37086dd066a08247688d81091a19428c0c3351a253e8e1208f9d0bce015c1154f8b9c9e015c7358ebf0fce1de439692b51aea011c3df85ed03ea0fd42ef93591d4e488c24b80631b5237ac7d18f8a9f4f0ccc6a64fa380de00a40158d75247a373a7cfc6e107220e1c2ff938705c219927cecdef04fe38427c5ce4f00ae39ac1c8838705c63afc3f3870f0ef236a4396806f256a02249498d749f13177c7c493591ae93e267a585ff1d7e0a7c02b8e6b025e4baa6f7cdef04220a326f7c6131bdd3d969028a8a9bdf07d42e98f5f1bde1b8436f8f4b0b6a3d947c3c6791d6d3d967b2843b0c2e24d27c0c6df0d7d3df68c092209ecb19e47514def9bde084469e8f618cf2352a7afc6e10dbe0fdca534ed98dc2155c1c9854d0a8a3a7c74783f70d193ad636a8d469d0f17f46a24df78d9e35226f7c2110c160a32202c4710809379e2239364927b467c6b546c58d76307a27fc4ff0d8917c6751843b1a95089635d893c8423084421a85f1044a4eb42a685531b93143c3604d8d8a2249c2362c2cf183d0896112827d1a2d17c62f88211086a09f49578d17044917c610882250b6f10f47064433887a110c74742278fee0b02112c2811c2108461408211044e0894753422784220a041208f5f024609cc93f8e4e844b084414082411ebe048c1398e4f1cd608946f586df044e36a402e8d830be2178475a8ec6844f0a0413982111cd609047af81231c9e08946f5804107220e1c7c082e31ef908963708061265a1f9c2f082251d0e3afa108cf5f024609f41208f61042237242f38d5f24b61b7c2a685531b1a019c1138df70866379c28780650d8a1f9c2fe8dee8867180c2298344844f15342a986b724ee14441138de7059e4b946f7421184820a04139827d1ec216dc401919f086617842f382111db110ce1208f5f024610cc1158dc89d6b142c3624dc984e637fa108c27307ee010437086df0a8a154c0fa8f4b0b6a391c2ee82111cae171c6de81b3029e4bb2219cdc9086609cc7c44dc984e609f47b28f871b9201943678eb49f1338340328dfe9f0f39fc0328e429f03114c9c34f7d80d204fc2298121016651149cf4f6584e609047af81231eca089c6ff4f6584e609f47b086e1058e1b3472c82cf1dae17fc3324f5f84fa0a047af8e6b1ec31b6472f4f5f850209cc120827d100216dc7084f5b8b321af27a5c6e10dbe07d41fa85df0b693a1e16386648b6f1b842ab83930a9a15140fa85b707ee06242ef868d1a2d06267438e43031239ea743c3f70dc2155c36f83930a9a15140fa8e870d1a16d42ff8f4b1eab1b3c74f4f4ba56e1b3c76b4e8b9d9a4adc74b4e878bb2177474385e70daa395a743c8250daa3b422dbc1f50b6e3a1c76c8e8b23ea39ea76cc5e50bce392a745c82523ea3a5c3348ea29d0f1b8436f81f507ea177c2da85fd1a2d37263678e589a2f1b64304c6cd1d1516de2db86d91cfd16de2f285b71d0e209476686771db116de2f292b70c1e16dc2dc86091d2e19dc75146098dc21b7c1fa85b50c12345c03287e70ef21efc6a1d2752441345e36c8e428b7716f42dd8e9c8ff717cc1218d830ff611ba5f5c3b12b25132625384b30ce219bc07984c91f49188e03582770169132626484b3094e03cc33886231dd5216e1278065010d188e25984a701e6188c337866b0ce212b49698d1710b63e9c0798d4300ce2fac2dc8fa31f163e7c2f28065049e021c30782c71006200408f919f2406002c0598d8900c63d840d98f649a87019c5f58d429ae70a9c8ff4beba39e010c20a8413260e02cc2ed855d050e06e4acb84e890b7345c25692d30966129c07986230cd619c442d8bea9a873e8c21c8f9e90b74b4c42d4beb8966129c07984ad1ae6096c2df8dc90bce350c3078f5510060a9c8e68bea9b9316fc12d8f891f0e0a9c2f2931917d535ce25384ad1ae63e247aa8f811a86473c2de8f9c9ae716e46b98f871ea2350e02e8d429ae73d5c2dc805f1f16350e12782cd010d345e25692d30966129c07986230cd619c43e6885b1f46) (q (ReplayFast.packedGroup 6 0x17661c883871726194c32e91bb05c62d9225dc6dd095a12ec2bd849b0bb21c845d487f30b1112ee4638ba10e2215c42c484bb25e917662bd849b0fa21c8441587f322c2162469245bb93aa18bc4e6865d060516461c88387024e04f494a808905ce014c99c8d96806b05fc706402782fe009c75586771d6d009e0a281a90dc21b7c0fa83f70e7a009c7498ebb0b9a17646ba82110b6a39ac01a8e4f0bc217fc75f82cf09fe34f4020806d08a654fc3e0821c89ff09340978057267e4a52013c3f70dc21b7c0fa80270bfe16d42ec86711da5137e8dd8f9e804f07d401384df042217648dd84531ae1137e7018189849e37fa013c5bb0312137c73785f5231a009a26fc1450352137c76685cd272e13fc6be8d45094612ac09789c889bf05140d492b71006201c8cf872d004e137c01780351a821c4c6bc44df804e16f40a281a9080e137c10d85dd240e3b4226fc1450082012c0238d411ba635e40b084de804f05140d4942309fe009c2c845bb82fe07d474b85d91eaa3b620c4c3f7028a1b842ab83930a9a15140fa85bb0bea3a2c95b85d904221a340c48ed7247a3ad22fac145256e39ca2ddc5bb1cde19dc73b45bb9006467c0a281a90b763b342e68d7d006a1eb490385f48b77200409185bb1a8706a48ce45bb83520e441bf838705c616ec33b82c11ca61c4c167872b1a8116ee0a281a91cb60b3c3958b6508a6352a27fc6e10dba5592202c6691c4507be01a840482ff07bc6c291810aa615142728d850b7613fc20d81450352149c6a18d9b172a117c0bf86d30bca49946ec4d9b89a613546a3817f1bb1350e3978d848b7713fc6cd8e93083616ec22f81450a8a1b742a981ef09ca3b0ca1986d709a61b246388e831d8e0ccc6a14d9b8b761b7c36986cd03de351c76d82551062395a6b8cd4104ce39ba2ddc1ef09fe38442a9854509ca01040a281a907220e1c2f285bb0da63a746d080631be61cbc6cd8d711cad36860a287bb233e36246ec817f0db23a220bfc1a90ba60ccc0bf85d908664e8a6cdc06b260604fc16b8e44884713c42114d8589fe38426b8c24f1ce935b636f88309a873a4c6e785c70f5e480c7c086051a86393a0bfc041066606e49a4817e9a4b04c45bc41ef8bba07ba3f4c8e91ae91efe09f8e348ba7012c9a644ff8fd21b2427f87e90d6e174c0f786d125161eec8cf81451d3a3a243df934f09aa37623dfd3430cea1efa412c675210d1fa636f94810cf23b723dfced10d92421a0f7c1a90dbe1b749b981ee8beb3b549b98dd68be33a7c84384711b09145e1678b6489ff19d47b081a907220e1c22e8d530cde10cc71a87cd05d635b2219c39106fe4ff20f7d1950d59051621a814503de10cc8e784ff104a3e1c0f7443383de145c9aa84328a2f07bc4128f87028a07bc27fc6790be110ce0d485570a8a10cc6ad8675091d10ce1c8837f0fd107be7088825028a38342208d24828b20940d48041028a523498781ef08663a9a0f7c1a9028a4c3c21b8e08828b209421a81a907220dfc0f780b9028238340a284391c12356c39b82c0828b20940a2806700d601a40f781a9086a02e40a0839100320dfc27f8deb1aa619d416044ff9bfe38341c3839105c21b8436f854d0aa607d43df8da91b36174c2da85f70bea145c6d884ff1b5d1efe706838707220b8437086df03ea38442e985b50bea1efa0f7c387028a019c2a6806903d601ac4128391012207bc6d28e4b05c2399c1668c1b13d603f457741ef887a05141c3806700d60e4417081ef1c2217d46b6cdff1b221efe6f18e168e33393c9588e8283df0e1c1c8814500ce01ac1708091003206a437086df03ea16d42e982151cd644ac5a941458082209421a81a907220dfc0a283f50b3e086ca3782c1086619d475384371d25051621a81a9008202d41c88557028a51bc6fb41458352010421a80b7034602d4412839106fe0e1c1c6855303ea00940a2946f027e3d7c18a954702ae06dc41c82d70582541c39b87191c9635c46d28e8f1b9607bc02e83ed0f7d1c6621b8d6d1b42391c7318dc71cf600c405e81ef059a092c38c4825886a20946dc81a9008201b405b953f07ee0e442ab81f50e2604fc06480251ebe4c849384f5f83520e441bf8217043a17641604825904a1cf42248e930e7a07d42ef82111c9e06a46ad8e6b049a3e227aac6cf0d8e39ec91e8e9c9d6b1b1c76a4db9904a34dc21a81a91ab6177c1c8837f1b72089a6fbc13f0191367602e92ea904b110c4124d1387ee06a41c8855706fe07d438980b701920b040129321042d209639e8e108f8307bc18a80b703460fb41c88557027e05046d48d75019201740129547028a373c3dfc4d50e911cf60fa85d31ebd06b63388eb6835306b439e827104ea07d410885dd0f7d015602a81a91bcd1efe708872f8db218263698e88835b06b470642118dc21b7c1fb957e835b06b4108872f1a6e182439e82751a7a17941388d3304821b7c36e87bf0daa351c68986ad0672132c9328d208f7f1cf413a8211035a34f41388d330bba3ad2397c73d04ea08440d68d3d04e234cc7a586051bed182639e8275042206b421e8d3c835b10fc0d6432b8ce23b220d6c73d04ea09c41958e83035a1774201c6d71d8506b639e827504e20cac74180590dbe182474981ad1d861b2c4188ec6835b00bc39e827504e23a0c12086e10dbe) (ReplayFast.packedGroup 6 0x10ec78848678d321d1242fc399295a52c2402c6bb22e627da3f4d0a7213a093478d47c18d7e41623a2c39f0e891da62c295368e7b13ac38c86ae8e5f02ac0e2471987ea0fec2b284e686f30de46ca46f5876e192437a46eda7ca1f3c3a846e1830a1adc289468da8e650d233ed1710fe117862f08705095a123c33e45e1891e12cc25384ad12b2217c2f080d31ef5178625384b30bc119f601a896a8c13160428745f587924dea2f8d0df21460aac7c745e18022007c077448f8be210f424785e107ea19e483645f187ea123c1fb906a891f10dc24745e187ee41ec1fa843720e917662e28d728b8f0a9437645bb854e11ba2c8c3cb2889162e1fa83fb2a0915b606988ec8ad70f2c89e43338d76421a01ac33307ee0fd401a856b20d610f4836456b866610dc199848f806a0fdc2219076806b0fdc01a867920f500d62478435087619e478b859f0b4e416c30c867504820a0c140827b0cde42248349037209242342e1803b00ca38ac01a448f87ea19e483a446dab0635fa219c83705250cce1c5833308d9100626787c2866712b419943f98796079a1c5c38b07f2128c199438b871610043f88753105635ec23893e0880316242b585730ada15bc1fb83fb091d0fe61fc838b07ea1fc4219840112e5142606993c087170ccc28484b107151426284846d07ee0fec6bd87530fe216242b585730ada15bc247c8ad130214dca9b888a87f316242b5848e8717142423683ab07ea0e2c433856f0b121fc43a9882b13264b7c9e581590d2613ac435438b81960e2c33b80d30666128c284846d07f2150437183f50ad2123c20087f0891f0fdc1fd85890a3e14dc2b98977111254dc45543f987f20fd4247858b02b250244c989730eb620d496f869325f9162e1fa83fb0a52139c4b9450987160fd42c5858d1c12381c8a9446d866612c4371859f0b620fd4437846d026253148b086af130e20cc275875902b2264a269c3ad07cd12ee1df83d488db21bc09889268807147c4c244018ea620ac70989928667100c4b283330fe210042c444338ea620ac4c984d925bd100e20189610d32100c4b086e30b3e16c41fa92df10661d644c986ad02fd100e1fa83fb0aba100c27384318d2605648c5440387ea0fecace44018ade25721c5c3f520e90cce415875307ea4b7c4c9869302b2135c2758960865717143b442eb8cea0afa169c06b0a110216094808484a7171440691cd0c66080c37183150d5d089e25f91f927d107be2e181ee843341dc12d904e835b06b480a84f720f106b627a84f3203106a60bf8ff109a63fea0bfc4d709aa41c20a2c4e7280613a2043c03b080d01562b08bea806b0a9c12b91fe800306a400085df1ab60e441bf8035000201540d4930f066a4dcc7a5814508b2115c225817f0002115c22c81a9261e015419a8f4b028a021c36886d90ce23b1c69e8d310c0a3e2a0bfcdc31d0634cc73f8d170c0a390c9118d92810f1b647644055835200042ef85450aa601542e984e926be128c9b640558002015422b80870c123a0a043c00100aa115c397840280ab06a4000837f0bbe356c1c880358716089a013c0271c82094c72f4027849e0994721400182fe05140d480270c4e000401a80551d4e3a4c69e85c31c061c4c3f481ac80ab1cf469c845d1aa619bc21980551d5d00d6000817f006a3a9c0bf8f86806b1cf400080350352021c8ce8e6b1d7e0e441c38e4f05c60b3c38c40878002021c39e8e6b006a3afc749923d1a863b0c72780570fce24f43ba40878e7a39ac1268d431c9d00d6000873d0655000600080351d3619c475140358002021c01a421180d222e201ac035035a35143388d4a835b114c9698e16810f0004043817f035a3aba043c001004e16e4108923d010e1b4c76a40878dc217fc33282c71a86021c1339570810f051472c8057010d08461fb86e10dbe07d410885e10b6a177439742118c1601ec69880270b720514999860b00f634c401385b9028a183c403872d028a00bc6b587ad042219f410c8e1a800300047014219835207d42ee93730be908460d48e7b1d121eb49b98dc280ab0104329814503520e442a683870f9a4c1405a8e4b1b4a0bac03482d3186a27bc0f580fd15e500060138627035200d4000804100da114ca9f813f0866344c218821a800300d42f180270b7205140fa80011a6e099c30788010246015472382110bba460202ac2cf0e55000601a80270b7205140d488e900aa086468c91e11a8e00048cf8803256e06243638d6d1a9100060a281a9240e0004413919d1a5908660a285b911d2189c0d48267256e200c8cf821923c21b4c70d4219828a06a41c8837f058208646c085c71aa20ccc9d14055804e05142dc88e9006a182c0d48d31256e200c4008807233e048c396840108da34646b4802f00aa08cc6aa84bb058e0b3c99c8d608977009c31381a903ea1cac6b0821125ba17742f886c91b0110060a2860b1a624adc40287911006467c01a85e3004e194c2dc81a90a8a1b742a984012686499425d8d2126e613943138ba3172a18bc33d84ad06020f3c386446d828a182c69892b71006467c0d4846d0f5a134c69093731a8d12ee16382cf267234b2236c6dd0352051401392b7100a1e44401919f005e08cc3298035100e1cb42c885bb025a11b440083ed0bc6186c2dc817f097617622fac2111b79)))) (q (q (ReplayFast.packedGroup 6 0x4e4a042c053005202123a4c9930e9235ea4b0c58125b1257609e923e8c43188406184688023004489f4959802247424a3c0112ab11a5e0088696928700447e649358022450a162c011058904660088118925f00447e5492380223b123f6c0110fd922fe00888be91b3004446c473980221ce2473c011281d23860088ddc916700446fe48ad8022515a454c01123612286008944c8d530044354487380225012429c011245120c600891ec8b6b00442da402580220092115c27f2a49081e2f3805704ba08ac02b85bf04ba00b43ba8779239a1cb4103835301151b7e8e385a308d116de09f93048ab301b496b44df89be3c3c21b8f0c89bf111421f906a871b010c2094189886620a2013c02709be062436f88311a2d0a2e0a781b3007e1562013c4df0c160624711800107220dfc1c680270b6e0a2c450887310a611246948d47088634dc2ed92790cee1fdc19d8d211a823464161831905562d3a439c4491a65214e000838d06fe1a4c19e860b05161124694831b10e516de26f81891c462284000860b050e009c1c8837f0b6e380c38986770576214c5a848a18312000426f860b050e009c5bf4893a75a143a447c54d0aa637bc6e44873800234a46998d2d048a2dca431c0112a9a524238cc00110a638a46b282ab1cdd145e2fd827b276106260c484df8e3238420c4c7191c460004701888f09be01ec14484490ce206241c8838705c6145a2f0c05728d1137e4498e230e32380c44784df0bc20e441c382e3031200041bf8d2d051235141678677057a218c5a645e1911e380c2a68553275a17840db8d8c8bc30e441c384df05c6228403685e1000237fc6ac8dfb1b2221cc11248a180da4b1a449c5b71c06223c4498e0d1bfe380c447818924ed224e00088931a5a34a46a48d390b7e3e045d58e869127000470f8dff112616fc2de85b91c5e1cdc71c48939c1a3e045d585fd1c2d223e6b686cd1c3d221633882e690f3000471445179bfe145c70b48738aae15342a28553059a2382436c5e52711218e0008d29054e3502429c00110c6214c71c4863854e0a946bc45c38b8600ec153947490a70aa46ae47198cf2388a2f0c1412909089609582248b1700fc03481b30165146e1ce957d03a5123e25f84e487ef05840e743f580220b0415e80c12381094e1538252844b096c152934081cf004407080e680a300440288004833b00340ce403599ee146c6794019aada0064788824d207d0066133824f1e0d00462f08943006a00641fb88ad044a162c24788a90a521b844b0875100220fd41c5c1592235004611285e1128600440ba848f0e320e2a425c293226247ba2c5c58b0bc2147c4a1458b8bc2250c112853312c50fee1ab82ff07b108962f08943003200d445683f7096216243f78837044a1b842c54225803217844a19575044a0fec43695a51301162e01a88a087f700642f08943006a22b4a064225806a1aec45940359a9608940e38019073a00d428f83fb0dba15942c5871922a61aac0ac85851246537c88d43fb80220fdc1fd8769131908962f089430022257411240238cee424a008cd4b111e004429b88928023008c00887190b161aac0bc4019803224ba39ec3990e791b8689a883722321b84a05473d86960f522d8c3cb276916b62c2856a8b4f0e7425d440381f2100a2cfcfd929ea43a22b6c3c7230d100e821949e803f15c42c44019803200d44a340198032004432495910e0e56544b9848f003e12c449a401f875e48c419a80ba803317844a1801f003215b42cf84030b121fc43a9943b10f1167e2b88942803f17844a1801f0adb17844a184b10032123c4424403909652ac4c3886284bf425412f825704b6090c860425f9ad2091412f43f58b3e16c41fa873c844b14a42014019803217844a18225003f15c400f422580322ae4383896510a6087c2b68f7a843f03447bd401f806a50f443940198b3e004400f80a927720d8c33c828f0032508410f4019803e0d8c05485a7003246dc146401f8b3e17844a185a7095612c42b88619044a007c38385890fe220ac24788e712b247ac4b5401f9a7e12ac69e85ad0b4e167c1fb8019002216c400f80bb0cf61afc32892f101ea04940a18333836e144a112c4ab096208942478332844b169c2d886bd07621c1c97892ef044a35ca199c5ad0b3e19442d385b10d7a35d4199896290f314dc43c456d8ada212a6bec3c30cba03fc3e94d7592b2239c317896a9ae700642d391b7003e049469e83f720f2422c7e18de3208d35c684b90a1049a3c626b4d0b90492433a6b0c0d31aab0efc6a8c35919bd34f669e8d4b8bc2250a6a1c3ad25dd34f632986710cde15c42c487ef106e1bf4698c6cd2105349685490b5049e427a689d23529652d9679c8b651e7d2fae1d7916c975303e4702456b822a15aa5c9c7532b0d2d9621c8f4287170e2c4b549c987760f5a4c3d43d1afd26161d382a903a525de000839106fe0af2449c035112523ee1ce95a890e721cca1d88fa92e70edc37a86492a1253aa4b2c4ab0fca52aa442c5371109223e29b8529111d22b62b78573115925761fb85850326559a493c3b727b523b61ce81d10ea623a63d284ba874b0d3434d839f22c20e9441a83711c49231e2b288b98e0e1924a1548ab8c923782445c7070fb922268a5948690bf0efc42f486fa0be3c2c220906090d7) (ReplayFast.packedGroup 6 0xdfc33b83e680fb003c0fc801703f6007403e83b1072a0014ac880f480fb16842d9807d012a091c46d83df075a19b4357800f03ea00740588351001e005c6dc8d250fd218bc48e80b3095612cc492c53712f1247622c84ea8cdb025412383df075a0d4446d807d0b5216840fb85b303ea0d8c357866d1b4a34942759287240119b62d085b30d5e003c0fa801d016302c40a080ec87bf236c03e81f903f60e540fa8df9054e38021a8c00f004206e40bc424791b602541f083ad00fa07dc0fc85b303ea091c12f80bb27c619b417183df125224540ff82ed06a242821efc3df11fa0bb46c043df83ea07dc12f82410b52168430c800f003a0f7c05580ed0d3602c23f4c1f51af224a2123c07d0b4216cc0fa8397075a091c48e88bd0d5e36948b087e9016124762d994bb27c6185c8528967124a14cc48e4967801e07d400e83df1bae03b40588df301a2370a1efc00f004205e40fa8d791101091e46794bb0c2e42944b38533131d02c605882ab0552429a058cf83054e3e4a04ac07d016235c405d83ad012a0f7c1234d7982be35e2123c5a103ee16cc0fa86af048e22dc87582a7216d0f7e0fb81f51b7a36948bb82a71e3a093484f40958b42003c01085b303ea025491386af07be36f482d82a7206d0f7e0fa90eb216e0f7c8084d799fda0a9c7f44d7181620f9a1efc2a71b0902c603e81f903f602c41ca80b107c207d40fb88d50b42003c01085b31bf2380415388b7225a02549138dbd0d5e36147fd40b1875a0f7caa680b11b5e07dc0fa867904bd02c61ef80b103ea07dc3464d259b261a6c6c640b187be553446788b7108e18bc05847e98196447441942478fd237ac85e82471e5904ee08a82e080fb000c8b5807d027520260fb81f51a49171e859824f213904ee1d685c702751fb66b88f25048e42e22e3c1f703f207d490085c711ae1fb481890290cce0bb417188fc8fdb235c0fa81f72402003c0fc80211012090c15282ed20823da447e86670fd920260fa81f72402414c339905a8b8f07d40fb92010b4207e42d986af060e1a6c6de81ff206240a433382ed05c62452183c1f703ea411482b8243206504ee1d685a10b6607d4183813b117a233c45b86af0d36171a09dc3ad101207dc00781f90b6607d400e94bb0176381c9f1867301da04ec82990632062410484282e11f7a0c6c16688fc90130eb4007802107be489c404884f1252235c73081f51b2e12acaaa45c7a0ae171c81948098b4216cc35781f524a90c1e1d683cf0b4207dc00780210b6607d440488d7116e0a141448095244e1abc183887690130eb42d081f7001e00842d981f510120a141448095244e1abc6bc83cf1cc2224418389289af307d433a8d96860f07dc0fa925302be3fb47f58ff700ae199c1838ff890130eb442388bd119e20243ad883523f520266bf80b18956231203ec00322d60eb40078021003a049c0768809016237f40bc807d1c0a35e445e8db110e93816058800f003a049c07681f703ea0a1414486751c0901f6010800f02f207dc0fa82fb10ee361403e8eff04863c026fec1f703f207d404a8e0d05f60bd446982e30cde480204ac1f703ea0252058c809075a07dc0fa8dfd0162382412f8e0d9af222f4a6988ce9c13049c007801d01da381a058c127001e005c05883ad0b4216cc0fa83df03721abc6d782fb24aa235a6d7c00f003a049c0768d791b5d381e05d86731c0d37f6007801d024e03b41d68dfd1c0a52ec703c5b303ea3dd483190311b2e4f8c46b831b210938161d6800f004207d41b192271eea3fdc6cb8d849bfb003c00b95550cea128c059836329752026829880907be416a404c00f003a049c07688091ed636046bc4dfb801e005c00e80ed000937de0fc81fb075e54ac8ec83949be721c434d884e9bdf193c1db952a9bd709641218f209bc7059c43f4ddd82ce22f26ecc41f2a55375e054954c9ba716a400b91dc9b9f15dca0594e11075372e0c28a6a9b9311849a84dc7854e3daa6e1cf6706363db2480cf691e923dac42482cd120136f646b869b11f136e643f869b1121361646b815f10ed36066c08d849b63057c7ac4daf917a233c2d085b30d5e1a6c7bb4da981da3daa6d2c8bd0d36233a6d0d13907b1366e0fb81f92976199c1714809901252ea6cbcd9520620a948294d9585560aa48144d9392521a744c44d8d8d3224826c2c1f703ea40ac81d8243209536060fb81f52a3a40e26bcc0d1116d35d635593229ae7000c313946491b30b9c46c82e09adb569c3f84d6985ce39f408c4d65802600240774d5da8c2076a6acc0d319bd352e83386cd20c135261dd82ef29f9351e1de82f7241e4bca376c6ed0f6535162ba841d09412d3e5a787509a830ef41ce883b1082210c3a987630f56074c2a8812b07ad119614e84649a7b0f2c08a81e2905f18bc4174d3985de20822e7c5cf234534de0e691b307b534ce1df835927f244942d34d2d81a2482a417c39f105e0f5a694c39d27dd16561cf85949a4305643a989929a2f44d488c4cf7877e33ce1cc94c296e71d4c415914e969f44d48f74ab9ab1e47ba15bd42726dd0ad615a82b70729263605280990049260612687e681bb0aa406e497381820114008496b84d211149ad4823852a208c8c347398e72187c3508650810f172c26a80868a8f014c2a3496580e610b24b1cd5f2432)) (q (ReplayFast.packedGroup 6 0x23142bd86ec88330f2c6cd88c884af07dc0fc81f505fe21a41bf8871073e0efc12b884507960b8c43286530af61c0442187ab08320f52434c39d0276227c12bc1f703ea21a43e08377068e092c12b952b04be19cc84f47c18f82521a434c1f703f20b8c1708653175120762a882d1228112be0198e3723fd100e20184ae901301843f3925b20f91af60fb88090b27164c85f824921c9164e121825b2191106612b824b204d0f7e6fb807c85871924a9540f187be03c4093800f03ea0074161837f01da1af420c8d8d1ed607d4093800f003a03b46c68f670b260bf4153894b1b76253a2c9c8eb11be4e44254c571287910661ef82c303ea0dfc093800f003a03b416386e30b5207dc00b846b0c8e207420c824109523da47ba8d710b26202c2518123238e35bc7b8481d83ea0b0c1bf864701e20f7c35e881d1b2e237c424c39d2ae52076093800f003a07d4161837f1b511af6093800f003a03b44aa88f705fa4f621bfc3b711550b0e093800f003a0dfc161893901fe23fa161c2c3024e005c00e86bd1b1a047c7a446bd8586049c2d785a9002e07d400e8647023e3ef47d78f49055619944698e4911dd0b0e0fc81f5076e192416146ad878e37da257cfb11f7e0b3c7d944a981a2236a23ec3a30f651066aad82ff05f6237a1e8c33706d105561ac834d10fd03c61ef93fb07a2049c007802102aa11f420c817901e20da47b68fef01a2361223ec7050ac2049c1bb91a103ee003c00b81f5095a19d40599201051221d4461836d1c6105561ef870527f60f442b0815509521bcc323812703ee07e400b801d0cd60b8c08f847c8953049c1e883df02aa106438293fb0b4207dc00b85b3003a1accac484a7023a302423ecd8d120110669fd86dd001e07e400b801d076a37ec4a141558e0a158409386dd0b5e07dc00b801d06ee468437b818308d205541e5811d070b19ac1724155870a005c00e811f079a4a34a2385832b1205521efc3d103f207d41d882bb00f90f46093800f003a0dfe0768def01dd0cf6123898e8663348419e83ad11bd0ade3d188372ae9091e0bf8247128a0adc0fa8869065f0d6444042b7928a05fc35e85a1001e00842d986af02f244ec6928d1e848f0d1c0bf86bd0b42003c01085b3048e12cc35e817f11020d1c1df85a7056e1e943a9882b128a21dc1bf832f066244ec40e437f868e21dca1d83b3065e0cc489d88f2860f1a4c43e42478d5e05e489d824711d905fe35e85a90b6605fc183837f0aba12fc0ba84e70d7e374c4b0437f8d7a05fc183837f068e0e742d085b30d5a0f444c483d50f4a1d4c41581d102b225ec479846d1a5225bc254881c87a316842d986ad0d7a05fc183837f06c20d1c1ce83d50f4a1d4c0e8815912f60f4444488f91a5212a443843d18d7a05fc1a3915f06ff0ee4a2288d6860f0d1c2d085b30d5e0c1c692839d06fe26244bc83b9077a5114457437f873a0dfc494947127061d4c1b8936a86ff0e744bc94c507720ef4a22889c860f16042ae848f227606d46e993e882ff16842d988490d5e1af41df83d1111a24ec1bf92df231620cc0ac8759227635ec0658307298a05fc1ab83df1bba375c427417f82b244ec2d0800f03f207d415f82bb0c960ddc20c944502fe302447e8a2d11390c1e1a6892082ff375c183817f11950dfe35e884907a222342d085b30d5e160400781f5003a34942ae84bf091e44ec0ac89930eb620d49f086271b2636f415f952b06fa0dfc23e8415095e03ba6c9c2f905fa36946eb8df292770e740fa83d512f236fc66f87a5055253846de488d8b4216cc3578929069a0efc1ce893b07a90f461df85a10b661abc1ce888d12520d341e8893b8f4a1d4ca38898922760564ac6488d877e16842d986af073a0f5c9ea87a51a4a1d4c4464849928a212435e869f06ee511446b81f51275212635e869f06ee51141d984b3109124ee1ce83d712764f526c6c0d101a623aa6bcc1f903f6385470b8394917b53843af48b7917a22dc690c3b30679347e123918a92f707ec0fa92a492771a4c3d28d21068121266048848867b07ec0fa833d08620cea434c3bf073a21a243bc3bf10ed222647c88cf1a3e25ea43bc39d03f607d44bc8eef11d921a64bc91e511d91a7e0fd81f50d3d1af62d985a90d7a0efc0fa894512761aec9fc91211b9e20ec46d8753206a0a946bd481d90e24f2443447c18f4644d441b89668edb090c12d90c68d3f0cec0ba94928d030e7c1a6888922c10a8e0fd81f502b20d0c1da83971b1a0d841a38315048240a482b83d901361e8c3d2876d0ea620ac40e887720ae07d481485c90b5216cc0b088db05464f8434f867f0f810a8e2e4800f03ea007415582a31ae235ec076869f1af21a043ce487783ea21dc4488d7b1b2a4f826c6d05b0cf252ea6c0cd971eea35c66ca8d709af30eec46b813b11fd35c66e38f66975f0a946d94979a71e0f5215bc39d056d259e2a891c32281247e2b983d5123b2ebc3d448d7877a227a446c99310fb056489d413b83ee07e41e5813a8fd315c438047199b3221f2336c8871b32247a1efd4712876235a123c2471bc62232123c16102be2482078c91912560d2c44040b183ee07d485495a121a901f603e83c9113e01f41e388ff109624e204ac6530b3e0b441678fce80fb003c00e807d11b6009c04a8719094612c4078409580fa) (q (ReplayFast.packedGroup 6 0x40d427c8f1509de411c1268ffd035e00ac02b843f01161c9c09186e7109913e6027828108b616da244cffd074a411c82c9355267a115c7bc907908de3c5413d80430b6d11be12c81af087e02b441243a580664162180d06705931b54847425383663ff2019c2c91e2a00cc83c846f20e6127c84085bf04861a0439b908b210e0b3c153861b04a63f0c6af87750eee20348e687910c6617641018301006e0e92129c2c91e2a00cc83c8681211611bc8398737210e186c24f8043089e01b412181fd044216dc09f8345050e02cc93885a50b3206e40db8515082a406425f8809103e094c3ba446f85923c542378fc3027e11bc7e1803b05923c54019907904864cf43409081211612243f191cd1006110c95b4489853e0a9c15290871ef21224a96446f80760b2478a84f91ef20174019907904861a040a0908b0fce1dd48e685d908de421c14f848901e513e602e82c91e2a00cc83c824326621d9c09187e708471a0484542c98f7642041649073005a00cc83c842309f11eee16490730b96015c2f384470b86209c395d0870bc319ac84542c980ae00cc83c8243059242042f385e10fce357c8458fc308964e1a2f0c02d0eea048c8e687bb13c2176421a8f790916421a27cd33d1f85108e16682430846176484384f90cea420227cc2430bce111c39581230f75108e02b876702461f9c6af908b0cde4202164c03320f24cf47e18243093e4d54a898f79054a36744264033848601943fd803305923c5421d907326aa3de4152812f0cde4bac84542c980660b2421b907285931fec0328243084500ce3fd806504860b2478a803320e6108e39b9355210e3de4102884f0ecd00ce3fd82c91e2a1174019841b048613e42119067050606dc05c42c98ff601944238f79059204bc2e285e1210e199c8454847805a1fec121935520e6172c43287270ece1ebc2a391ff1aee3f0c14f846b108d2196032884f82461f9c426c66f21151fee840843d0be6019412193810f7716fc400860e8e6b048c9478d5f1f851c762ec8667210d00ce2f98243028204fc7bc8fc3054a00cc6c187350ff61dd42359073239a353c3f190808847108c38e8ffc88470a2c3dd8423244113e683c824309f20a0c27ec513035a2e5a27cd0190b96090c833927f23061dd47be919f239a13e427e8d770b764e546e445e18bc248643734847827a03ca422c6d520cd210e36c9066904706bc0d58ffd12e6406223cc62f08f11c6619a932a8e03010499a42b580020ad2376c05725691b9e02b89808d5b032c6b94211807e0842247c55d091d0b4e13b82d28d3f06d475842578706095a310c0731b0d11fe23f86208c831904713468188a64b4a2bacde5117d0ca60b88328880b552473c43918702267a19ec5750dcd0cb61d48dec859300cc6ea42c380020cb2142c3611551095e1c8892283f71c2ca5a4189876e0b0a0aac18922c104ee46d813b075e54ac3248154812b02547f182cd219505561d7952b0c4e07e40fa82bb019639844a2413b8276236c0fc81f502aa54ac15f9129076e032c48c81fb080a255a0fdc919019607ec1dd834d19bd07ee202891482ab04ec46d892b02aa0ddc1dc81f903ea0aec065862703ee003c00b864903f6095c48a884d073e1bac17f883511761eac1ea8347050a52ec30b834d01661a7c47e425783ee003c00b81f505ee0bcc4388847073e1bac19e88350f560f541a3828501660d3434f884e83f7337c7308347122a0bcc4678dd704ad0556313800303f207ec0fa83190d5a091c0aa8915122239849f080cb10660aec3ac83b312321c64340851f11365114486415583f607e43138003063207d41ce81f707760bcc0aa82c9119e0ecc48c94c3112202a433a82888d5b189c0fd81f900060c6432586ad05ee0b2443846ad83f607e400183190d5a242218cc6dd29d10b261dd839d0c4e07dc0fa93e11b7e20a441983470eb234844c98919062e0c643ce82c90596427c334909a8d5b2454426841f81a6398219ec2f705e621c4423839f0c2e1baca5d883502ff0d1c71241558c4e000c8b581f71bfe388c16786691af104ee46d815502fe04ec0fc81f510ae03c44ab833d057e44a4065891b080b51f46bd433d90ae07e40fa86270c96252c19e931305750cf60788957072e52fc375417f91b607dc2b686ad080a25da09dc13b11461bb44ab81f703ea538441d875f12cd055646d817f02a9095e1ac889082ab0cf412b800f03f207d400e81550766107c89446ed83ea0dfa19ec257001e07e40fa801d067a0ddc6ec433d84ae07dc0fc82e3067a07d432582bf0833032c557433d83ea4c4ca6c425783ee0e7419787c103f207ec0fa82570dba0edca9582bb0c4e032c001958519bd095e1ce81f5027622d4a7088e882ff236c0fb81f504ae05fc09d837f077e0cf41a38dd7119e225445b88bd297a259a19ec39d03ea0f543d294e1067a247c45a435187321f020bfc25703ee07e40fa837f02fe106432588232a5644a4329837718121bb41a8866f29751bb6a4a88cc86a324640bf83cf0b5216840fb80170b6607d438686af288a40dc8249255235606d41a8907b20363c5c016927a883307d41bf839d0b4207dc0fc85b326260afc15d862706ee0ecc17182e11812246432986690cce03e420c83470dda0a240dc86af24a91bb646783bf1b7d1066a5d8419108e) (ReplayFast.packedGroup 6 0x9a4130906723c240d2045c02d1e2a0044839893d006101861a290590a8e3f0a02fc0292102179c050404fa0b200a4840801120e600b478a82670a4d00c682c88030e520044839802d1e2a00bc014908104ce4adc2a3908b1f864e1c2939078805b00a4840802d208e00c413b884280634164027805f0052420401884fd263e210a02fc0292102017c81a825b20b1017e1208031005a411c01490810022010482c826520ce0fa498f82d3035a13ac0d4851319e1013e0149081002241cc01e803f00823de47fe903509aa2eba018c0a1005b00a4840802d049e4162016c01120e600a484085bd005a421c82c803120f22eac2f04031a0b2013c0188fc2809f00448398029210216f402e8827084500c603683a5206a416402080292102004483985bd270e422c41392b700c2200c80c919f027e362412980b2805b0e9481a81f5005242042f3801120e616f430788031002467c09181ef1ef200b483c871304fa41648338d5f257e3f0c80c89730f5a3ff2016c01120e600a484085e70b7a183c401919f03de3de4400873520b100ae037804f023500a633c90928023004478a802d210200a494b904680534164014802b005a42040088f1508b600c43ff81ad0a2600cc81a934f20ce092c5c24031805a42040088f1505020b72016c0111e2a116406e402980223c5424f844f01ba4202008c0312102017c80c801120f201dc8eb4011805600c4840802d206a4d3c8338e1d009a017c80c823f208e09440a781b103ea387c0458fc300de25cc0088f79018e00a43dc84f10342078426e845726bd022e016903500624204015805f203208fc823843f269e419c12881b120b207b4096938d0ef1017e0158031210200b481a934f20ce06c403d81850386017c83c8513035a206c823827514b2098c82c405f805600c4840802d206a4d3c833844d24f21b5c847402d806242040169079269602f2016c09b0062420421f8059005a017c80c81ab01161ca439391cd2406018c2f5908b0e3a416202fc3a5208e00ac018908123b6419c02f908f08ae49e204dc25920b1017e2e4802d060a0c6c12e937c806300ac01880dd086a00ac24284831ef2421c02f903504c202b40d181ab0592406202fc09b00be411a04dc0dd086a00ac2f38255013608943948727239a480c103840b0896121424190791ef2421c031820520321a7c81a42dd874a40d2164c04d081647ca112c0dd086a41643768f79090a081e01580318aaa00c204dd05901ba10d4833860b00f600ac16e8f79040e037421a822520f201646da809a840f411c1468207206a4dcc16442dda0ce00ac242855505910ae613885d2844b112c06ec02b24f200c205ec3a5208d00ae0159058814346ec823404f823e077cab74037817a210a015c0a1210200ac01b9035009e02f61f48030809f210c84040318da6423a015c037206a00c47e180a121023ff478a802b017a089483c8449208e3c5484080dd009e17fc84542259e2a02848408441017a411c02b82671ffa00ac01b903500623f0c027908b0cd6421c1128dc4809f179c02b804f059e209c27f85b91ef2421c24682b912b90896403872d257503762258344817b02848408037013740d402fc04f0da61b64847906704e21c6201bc0311f8602848408ffd006e096c02f8225210e026c40191cd13c21f8c7bc829f009212344ae409b9e2a420412d80bd013641e205ec033208e420412d8607017a037430382dd0c3e1992112cf150066411c840825b006e17648e68803013641e430380bd2712178c97c908a817b10d41a2409b888221b202fc033208e420412d805f239a200c04d822520f1026e038931680bf096c4f087e30bb23de414f9087091a4982018c05f0062116478a403180be10d401890350066411c050908104b63ff401b80530a8e36d405e87290e5a3de484391cd100e175c2468e550fc6026c14f908f0e72037684585e32711017e01890350066411c050908104b63ff401b805f210e17648e688030142420406e82258bca10f49c440bd81424204018903504b63ff401b85d90ede1cb4224854680bf00c481a8033208e02848408ffd006e017c168908b0c020b1c12d85bf0bae122c7bc812b017a0a94257846b082a00248db405f80be3c540968301210e122c1128f788603096c2ec82a71a4d017e112805f1ef103768dd907880bf010c019904704b6122c84385d9054e1dac3c88303024e1fdc31185db060100c67fe85df00be00c40158f791e2a11643fb405f814242042378f1501ba09cc035919d047a41e4300805f2116125c244843524362d543de8f79255a173432f90868913473c25587cc81bb11bc78a85df014242048238d5f0eea1ccc22c8737239e1fdc843846b1ef204ac05e80dc88df02848408ffd035e099c4b1904708de41e48ce8271108511be2378435025a1e4c99b872a88df099c4b19047025a473c8dd90790f26120c84340a19ffa12247e1905908de41e4226849f1e2a00ac096934b208e00cc1269035009e475c9af8077099640640d281471b9a0284833872904fe1d1c936948c88df41642448fc31ffa4d5422b8f79006213e46a791cf1e2a11bc81a44f9a6aa3de405e812b08d6120c84380dd0e622054337865f211512267fe848900de019c039807120323c5483c904720b200ac126927a8913475c83c90590912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x505c8f184132106010c2248f1687d316041d283df095a0fc44b4846d11ca12cc1d7870b10ba4f1c4ad8d7d12090f7e3858581095a0fb483a858f282e120420891e912e2176c7ff84d721210e962b087090b1d09d62538274860f20ac3a98993060e4b7a19ec58124d509d613a89368663009c2ad432f885610b42cc800908290cae20a848e863f143c18dc603068909d6259827510a10c162b087050b1d0c062cd846885bb15ec4bf42d38d820042164c00b08290b163d194c885731d4c73242a381a61c2ca59921085171c2ca59427587da0fc4284939084e70fcc1f786bb0a0109a69748d7e84bb0d642d34255a26a1d8c3d18841290e1b44a054253815606f2128c39f049339b43659486848f16149f4420d841a1854147423f8d4a015a119c09b03d5089629b8a9a840f081c87f843b220d081e223844121f507e689a8837103907de00f81f5a33611f20f7c3f107e61e7a0f6d05d20c210e482f41e1877e0e7c1ea86d10dae45d4aba419f878619748f341898c96464a0c3c0d505220bc4391832c82f70e6cab9414f85220bc4381413b85e20a4471687a10659046e7978251217d04660a0951081eb0a043df40f184e61c02007c00f12e503b6007898c81cf003c1fa40dd801e039a05ec00f12b102c60078946815b003c49a40a1801e0b1204dc00f0231023600785748117003c4734089801e2382043c00f116501f600788ac80cb003c4544063801e2282030c00f0d51017e007887280b3003c4184057801e16d2012c00f0049005e230833c801f005c33c800e80a7429c85e824921c5003e0fa800f03ee4802025c567295d00de12c8f228043093478e401d830e093412c8fc6802f005c03e829f0276416a00bc017001e04ec17c892a802f003c120801d06da005c00781f703ea06e48bb401d8162003a00bd003001e07dc0fa917701621af485f90a9048216a42d0801700421864943843508aa436c870808700ca17cc3d7920300c6108480e84f1036e067a007c8c103ee07d4007807d075e0a7ca95813b1c06416c1ef83dd0ce60a1a007c92b1182014c025801d006e0cbc1ce805907ae1e943a98189001e00840fa805f02f23fb46c294fd00ae19b202fc059073a0f5c3d2875320b6062402f86ef0546484a02fc189001e00840fa891302f63fb4a0f888102c2365c479405983ea04ec1978af700ae2494443405799be191c6cb403792562304029804b003a1c340fa905b206e04ec15282a71cc23544448401d80ae12cc42b80f112ae0eac253894b003a4c4c3d9917f006d012e02c804b00af091c382805e8097016402b88c103ea255c1d5804b019635ec3ad883522c24b7c9e589190d26254c1b094008097255c0fa804b06c20cc46eb8d711f92215a025c9570b4216cc0fa891b0d5e1a6c82b90331eee0a9409d403783f207d48ab82bf1236189c8fd401d8b5e1684007801d11be03d401b865100963dd202cc053118224ac02c818911b6017c1ce808b00c20f5c5c987a480c3017c045818900c20222045c1f50cee365a044c00f03ea00740448f6680c3017c0c4800f003a0a9415380611eea02260768dd700f30d1c66f40618ce6337c1a394ba80bf062400781f5003a416c81b813b054a0a9c7bd90890c8e03d202cc1f50e1a251482d903702760a941538e6080af062403e80f10966215a029c053077e01f4495405391820efc4958189053e0ee42d0800f004216cc1ef912d075e0f8491386af0276370473a8879063e2462027c4330f45012e4ab862f129500e62c99036806f237c06d894a80630d5c433402f8d760042016c34d0e8900a61068de08047356c02584ea802300a4840801120e6110c82c8031005a3c540089073005e00dc403872d0a8e3f0c01490811006467c119846b239a008c0f785bb1ef240d409e8033808e48ba011c033208e00c40168f15002241cc0178037100e1cb42a38fc300e200a48408803233e08cc7d38801240607dc01185bd210e12c4335908b0bc600e483c8d6b1b12423c7fe85d5009e04bc7bc922b12e601e2027c0371006467c0089073005242042de8d891ffa00c40168f15005e201c39685471f864734019904703ee02344b5882320ce3de415c8dd1206900e601780591b5a241c0448495092212e40979350806f00c40149081002241cc95b908b0066411c0168f150cd6421c01b805325f23f0a01bc02921021b4c84786d920ce00cc823802d1e2a00c400890730f623ff401b90350bba0ae201bc02f054e0cac2988db2806700448398031005242042f391f5005a3c54008907300524204019903503ea015c0188801100e048c3968d5f1bce1bb47e188231ef100b6014908120b200b48238033006e40d2016c0230052420401685e508a641e2016c02d006200448398029210216f4307801120e600a484085bd1006467c20384cb1002480c018802308a641e43698d8900c6423c7fe901903660a2c0a78771206900b60149081002241cc01c803b1ffa40d41399373211e00b442240318052420482c826704b6099478a903520ce00b61f4908f00521b4c840402380524204421804f20f2017c0089073005242040119087005a40d42e19058805b013c83c805f002241cc01490810b7a00b478a808b211e00c48cf8023210e07bc7bc809b0c1e201c3968fa7099600bc19a944900c1026e01490810482) (ReplayFast.packedGroup 6 0x53841048494858b073489a82c487e30fc465e44e38746074a207c40f09c61872300c043038917666b2922a89ff189c9ae43f189fe0fc42ec45f389f23dea2ecc4ff142a324c1df93e7094e329a23ac3ff08e9164e2c98cae88c71e943d4882b0f960f6c23144ff8bb24e1465d813b09fe28542bbc3c72256007c3f88753105650ec2bb44ff875e15c427f85888bdf0a5433886771d960af42cc821c8bd7133466b8c670cfa0f6a2f3c589233247aa2f2cbb928ce30422ebc573287d13f627e85d687d303ec1f48e8c8bc31d4c89745d98bb232ea2efcbb92882310a2ecc6c100221b140cf8cae89fb15cc27e45d78b1250fc3f78e7115d1124610484908bab20aca70916104122c221f4cd9f0ebe20ac1f445cda23e399215cc01f05721fc227cc0d301a22fca24fc5730e4a3a3209dc0cd094e04ea151c0fd093d04ee09d8abf142a0a8c6728d611a0d0a8e09d8d070b9a033450a84f9078e0a8a27cc4f91691173609d8d07019a28541e482a2827704ec54945c98af6459a09dc0cd094e04ea2e1c209225117060ab8024827704ec50a8d61194d07ae0f587488b7307ac38d400783d6001a2cbc1eb0b2d12de0f587d8895f07ac388404f87760bdc02783d682770334253813b095e2a7c0668a15155a0f1c1458ab325aa29a209dc4af153e03342538a1514f22ab425b8a4b07920a2c534813b156512de1d583c127be2aca257c4b7095e129c06644af819a1c2c25785b9274e506c63c45b9819a12bc50a8e650ea244d42dc85b78b6e2c522dcca151cca1d5c3e480d3078e1c2c2c194b3278e03cc1d685b902be3d642ddd3bb02f916e663e8e2d179512be2578ca68a7f44d48f78cfa895f28547328751226a1f3c2dc84af0a7d16e62c183c92b464bec72e45b7839a32ba29fcafb29da2cea25bc4b701990cb61788291065912de25384b6899b0f2c0e3864b07660a546f293250c7225dc075808925c635a225bca15199e335c732875b106a4b7c34980d30eae1f242bd84610a7e11d425b83fd099a567466e45a98aa24e74099449f8f0a1542066c0cd0b51126632c86fd0bde126224ad16118cd033624f80cd142a14dc54f849514f22acca2083db14d21fc4415917d22c20ecc54244959c661ea43e58494811b31f45cf83b3011a082431e8de08b6b0efc69445b3833e2fea24fc0cd093e339450a839d157e071c1df8d2919e6301c64383b30b5e313c1e582951bca18e4ab9808905fe461c5d382310412022c6f045af873a0bdcab940cd819a16a62d48d1485bb0b74a7645a9942a2af409893a7190916868be87f107b503360668cbd142a14dc559944107b635b45344593a8822f622b3c35d0f29033665e8a15019a159c53c4577a2c22f2a231d16118f903362bb8c1f053e15c42c487f110561d4c3f788370786067c8f386ff0cae39946bd89d113264b7c9f080cd02b6170433f86351016118c3cb87c28aef15c42bb943f177115de2b8819f287e2fea2b3c19f1565127e50a849f0ace2af46718b47026232141de873d0f4644d471f8d0c8acf32f42b385758ae20faa2b3c49f1925151e74691350fde0f6c66b452787b62cea28cc51b11f614560959530897312e457d450985fa545a25cc19f1675127e50a849f097234545a394891a2a1406602813128ce321225cc4b91899127e50a849f162a14dc55f8573291250fc53444ffa2fa1fc227ecafb15d2369c59d449f942a2c5429b849f14f113e6627884b1a1d12e65a3884b1a1912be7468c1e893f39c43f7849587b62aca248d161182112362468bb905f62db2246c2f105ea2d6a016c69b0059122e41b863689134eac23b44838cba4f5a240c57108f311848f781070cba4512237c65d22cd115e1df839b05260bbc89343eb87d6162222ac65d29290fae1f581e0889b1624219c7f90f565322211c7a310520f5436b8e6c88430ef4177913723dd101e0908fc4842f4cec8954023842e4ea401143f5811244ca0b2d13514d605942a843f38ea220a44c293e087e31c2c82d416583d61a6c02d93a722c2462c419814702ca1d640c58d7b24fa1d321f7c7ef0b110fb62ed841083d707ac1f983f10ae25154aa043e98d924b7a1efc56500b21bca0f7c647122507ae0f7894080fb161403e81ea874b03040de937f007a009216ec721107e0a4a13ad1eb05de540a139c81304d202840f142698222043401241ef895a24cc0f7851904d107be1f4827507be0fbc1f8827303de1f444bf849b093203e4329865d121e0f1c8df93c684e70f7c16e426984ea12b413482730aee0fcc1f8879f0a4620ec1f6427384d2568c0c2827284d30f7c13484a712e909a613a8269074a0fd420383df04ea0fd44c1855d0b061c2c2c7440787be0fcc1f783f1116215fc3cf897f0fa2126c24c80f9020e194c91c890e87eb09d425683f307e215dc139879f0a46061441d95a307db501c45343a587be12b447a852311c909a606d83df07da09a42c195a3074a06141398479131509ce1f983f10aee1f7c139426981b60fcc1f883f50aee09a21fac3df07da0fcc1f888b10afe1f5c3e4847487d31c2c13ac27512590f7e1ef827507d22294256894907e212cc4a888590a7235f4441859112050fa61ef827507d2129c4a643e987be15fc1f983f10f861f1413a83ed07e211d406984b310b10f7e1f684ad07be11ac1f4870b20ea)) (q (ReplayFast.packedGroup 6 0x14cc514402d8ed600b42b987770b121fbc3f891350ea63a343ba83a303a6032c69b83b70bd630a23bac02d0ed61dd23bbc5730b121fc4415877522c234dc66d47759a6e318a016c76b005a54a23b5c519005a18dc3b5877188660f6a3b5c533160118de2998b2a89af2c8469b8cd481ef03ec614402d805a12fc01385870e92135c18f925901ee1adc1e586368e9312fc2c281c70aca156c1db86490b0a12d423d805708ce0b041c18e5c89af1c343a44233991e067c60a4033876e0f2c02b837f0bd600cc07b402d8b0e00b411983b70c9212d48b294a52892064c92c851309860d1435980f70bba48d2119c02d0b0e1d2425a867906d21bbc8b294a51a9500b666284d70b0e12d4119802c8ecf1adc30f42338326192c2c283cb01ee0c7c38a876701d608ca3b3d367057d0c7e0c98585063e49623a7c533143500b629983bf005a14a4638402d8a5233d461b82f700591d360be808f06d21bbc7f7474986d21bbc834474788fa56340b38ccc89af1ac40be83690dde3fbc832853709ae2a0c34d8aba8c6f187c2b886368e8b333415c8ce08e374e4459b46378b1218dc3fa467f8ea620ac33f871b147a51c4504471d9442281c38e89ba8e7315cc2c487ef1a2e282a39ac27920911cce3998735087221aa39ad077088e3c3a399d06b20da11047864731839229ea396c86f008607b2319c63301c60092047c08f134a057c503472b86c237a2391c9ed23de287a38ec3bd29391c6e90a8e6c8e3319e462547118ae654ba37ec0c708d11bbe37e86ee8e130f6c2c485730e0714a459c470186d241a237ec359069a29fa377ca8906a6314a376d24f18d61a6463246e78a6e264236ac3130b4a08f2365c5291472212c4fa46bd8a52284a357d4c914091aa6a6489fc8d3f212c51d468b8ae22472340d161135d19fe512916113fd19f62a193288cdb14a44dd46658a5214dc4d2465f8a522882319c63300491946a46930f08bd19061df863787863052119c3cb046518d692882470d424e2a103c20716c918ce42992688c3f55d442087cb003d045e2c281170c3e026a311c01b0c3f13149d2461d877e527462c461b8ff21eaca4e44ef832a13ba30ac19f1671183e2948cd48bd719248b445e58a6e14a455845df8a5233e22eac06d29ad16de0cf8a468b6711a42d585a30d7d168630b8ea08b270e0c91688528aef16141e5913d03ce065c04d45478a522c8227cc8110c921c1c37a8383057a4ee405d8335268913be0c78024899f01cc0124495a75a49aa01bc037213d118e246808d009e0ec432486f508c612548b492e723c20dfa24aca15011a133c02788b90aca1252231c08d009e123432487e507622854a598383057a08242318ca6899f013c24694b4892b2d042b985890fde44d474685291891118e231801e891b0234383804e88c71fc43a9847d18b90c661188288809f013c253804f142a02349fd84f901e61c147bd42a381aa0a8a162c3712705013e18c8ce3011a28540988c8508c6343402782c5168d013e6868131190a013c6268057180a0d34752404f826232141cc804e88c70c646718a151a0a4e443a987a50262532464243f189de0b9218cc31907e2285442482fd17b10c66046849507e2285418c8057099d0c66323884905ee123462183db0fe21fe43a987ab283e5324065846280af45941bf85dd076e191c8b48047052a071c26683cb26560c6444c868b0112190402b449587e2285424a84f90a37007c284d4430fe112561f8808d142a0edc324801f0fe21d4c24a884905ee4e4461e44cf942a007c3f791350b6d1256aa9916888c7142415f43f1811a28541f88ccf08c6191c1db8cd7033e0f6c61687ef0fe245a489a8753019607340e98b230746133463343f1942a023466b83db0fde1fc43a987c70ade034c23e832508ee47c42308c670c4e1f0c48984cf19b9062e0c5831d8e9e001a09dc571287d023665e83f102762854046831d092a42941b18bd905f62e1228ac363214912565ec82fd19250c760468495063a14061e3828a863b02341f8813b092a1b0450a870b27720c7400844959926125450a83bf162a13f46578e3f0ebe44d441587a304a1125609d808d092a0f2ca6a8c930022129c1df8a150972329a27ecd4113ed12e69c88d590eb61b2c41a8e6c892b0fc450a86c11926004417b86c4891b12345c782f716d9123617f82f51859023650a84950a02285409d83f1011a12542bb848d180a0bc4626448d8bbe13f424683c9225a179417885b2892b32ec0468495075e16846574495811a0fc409d8a15092a124425c45098412304224acbeb063a0b4a248c5732afa35ec09592da863b1b1417a8b84811b0fc450a808d063a142417e8ae90922301218ec08d07e2285428d84950a2a2d1c6868131077a321471f875f226a1e8c1cf831d290d145617f85470a2a55f46bd454795a62cec1ed85d50fe112566718cd707b61fc4415917d0766125228dca150a36338c61685471645146e17b8c4d15f6124628a851a811b0fc450a8491011a142417e859318091426671846397ca510466b408d8a120bfc65d83cb038e023423181e0811b0c541d985a1011914266718cd707b61fc43a98e650bd6333a248c50909222ee417b8be48923183c17b82ff189a2db462183db0fe220ac24894e08c1f30b417a8b8f19c6335c1ed87f11056) (ReplayFast.packedGroup 6 0xaf4242959b067246b21c8c3eb045b0b6c01683250fba007c1c88325097e0b6c01683b3038e161411682951bca0f2c31c808907e20fec8c34391a0b62c3c2488c96864b0c9400f865e864b007c1c8832507d7007c01684cd04650c9600f83250723323c69b8546864b007c16d802d0766071c11682951bca0f2c31c808907e2189c32485710e8a16243f8882b0dca325a181c1070e210b7e09080791f890b6e016858708a2007c505801f05b6128c66242db845a0a5400f802d0766161c386837f0bd619241048d6525220b5c1dc83cb0ae216243f787f1226a1d4c3e38c8f09ae38fc1928b1c845b007c11940f78aca35d203cc07901ee2c7a03cc0fd01fe2bc200fc02d0766007c1f582950a3601e4325905b264a42242e182bd0b7a038c1fe84ef26420094a9d806700da03b43e68fc520f64124116949480f300b41f5851b058e007c82d82b700f20b6c1fe82df1aca16442ec82e5047a18143088d3100210b7e260802d003e0fac28d82c720b60ecc15b82db07fa05d403c83f10c92189c8ea8f7b042615dc16f830301160e44352833f068e1a2c2d34303a11a10d482d842520f62d54a9842df937a0efcaa542db862a0a7c12082090c2e0c0c81b90830f1e16fc72840798a360fac82d802d1bca388c71082c7003e0a7c3308663125e0b7c16d8fc5209201e433390831abe093c9554079803e0fac28d8e230cc200b47108de50cc624bc1dc808906220ecc14a93250b86032c1fe86bd02ea1a9403c833e87e30a541d99325057a4a4433d8d6507e116f61d991508b43164c16043eb803e0fac251876b08aa5462284c1751d790fae3b383ea880317dc94f43eb8a360fac00f802d080212fc0ba87dd24b20adc39585090cfa144c0de844f28a514262b881850a11100628d83eb003e2d8c20084728a3700b42c38451098114262c487390ff226f44d68ac92495130600f86bc88e71b2c3364451aad61c321f5c76707d50ff61b690692a3e266a1f5c3fd08a212fc00f84c1005a0fac2c281211f8a11be29b939a87fb00b4228956b07f9114600f86648867117c33b936d057e012491844058766382a200c19324b2144c2618451084a022ca4a86530cf500ce20885db0809007e01680330c96007c99280cb0a3507862848588803f007c01981e1094614cc1ce957305ee14645794077897e143403b926a83c3161c01686c30c96158c25f83b3038e1614266855b08ce39741c1847b058100ce016801f2ad6132c14f858700660784163870d056e416c21a82ff08023c5c229845908ba41ec83a90830b7a362c42d90370d9a41241048eb300211006096812f1f8a17647bd43fd8b0e1c320f0c767006604842c3802d003e55ac008870d0ae2525415b8fc50b121fbc3fc87ab07fa41ec370849703c22cfa1fec4511a6100ce016801f097e0ecc0e3858500660a546f283cb0c72022417382e325220fee04586050c0e1432019c02d003e0adc25f83fb02ea4964019876887f7161cab5870d0b0a12fc3b383eb802214348d3845308a21684841836d0d9e41a215bc587096900ce301929f089613aa00fc02d0766146401982b7052a007c325932507d60af200fc2b7005a0ecc0198519003e0dfc2f583eb8412032c1df8ac719bd007e28c801f0fe21d4c8be871a822f2ce43f58b3e806700b41d98587038e00cc1ed87f10ea6507c06582b7052a0f2c31c84cd1bca45a42f591d50c7a23642b480010426045a15bc39d00660f6c3fc87ab0c9e1fc43a9911b02b2507c0659391005a306432593ff056e0bfc5b042b78c9e0f641a38df107f608245b040338a5232b2016c02d080200cc4ff8a1f074614a451084bf07b61fbc3f891350ea61f1c415958d1b32074c0ac899d01963af450e846122c228941db856509d2514c1fe84730c4e0adc4d991690e450ade0c98634806700cc21983db056d0b162b78461093500ce15b8401073a00cc4d783db0fde1fc43fc91350ea61eac88c911b290e06140ac834706b21dda019c401056e15bc1628a090b1211543fc89e90f5600cc12e8998858b15bc1f542b7880228141cc90ab056e15c44dc891d290d0ade20082c5097e14dc4d192590d6e0adc35742c58802187423782c50fe21fe43a987ab28e21c72162c40107b60b12237c401058a187433f874d0ade14a41cc834d006611bc4fa467f8cfe1aa230ec4010a52281a162ca39140a51c43a987a521560b14a4e4401805a187420087470ef21e141ed87f10ea611f4ac681591d7a34dc58e4785963e15cca1e847d2b1a332c0ac8ebc8ef300b43a384bf080218743bc83db0fe21d4c415847d2b1a36640ac8ebd15321da492c860322c2334c2b284e90d421afa3bcc61d005a10040fb84a319951d1e200861d005a183c1ed87f10ea6128c3a344018c3a314a192c56f01a61184192840123e11d263a986a98f4a5322327c2f713911876016861d07b61fc43a99391223605643278ebd0d52315a327c6a90c3a0f6c3f88753283e032c9c887f90f561d2429483b718ee067c3279169181d1d2629481e119051aa62b8844c8c3b15c42c487f90f561872218c78b08623af2016c587005a1aa44ff8a1f074615bc2c487ef0fe244d43a9882b03a651c40658a2122c228941db8749136617ac3914749804e1d223bbc1bf13311dd629989b48d5300b43b5856f0b121fe43d586a88ed7))) (q (q (ReplayFast.packedGroup 6 0x27a20a8c01f075e05441f84473938219744e64151803e0f2433b815084c7007c131802b1a7e11ca131c02b0cc9093634089bc845b27044e6884b1351046e08d90d521860934799411b8236098c11641d981f206140ec449184c242a222cd3f10bc1101e1e189ea87eb473c52a82bc81c748547fd402b803e00ac9f580e284cf099c12690c88313099c12c90b481d7158c20684e681c703ac251840707ea03ac015801f0172192c0718188880f101c090802b29a1025604a859e886b0d74acc9156880f00ac1fd43e3875e19241f1914c81d7007c01583af07ce0f2405d80eb20b6423420393b902420adc7e28435025604b49a98f7b1e2e4124389849108ba41ec900870e880f00ac82d801f075e0f9c1e483f502423f14095812d1ef64d5c78b43f581d600ac846905b003e0ebc1f383c901760f3c14f840704820b440968f17050609dc84190490bc61dcc6c143e384fe0af21c8c4c30a250dae42982ba831302ec1d784911a2504a64bb83af1c760f8a075c01f0056194ca5983b923cd039e13e92330575025e7ea8f2b02523e42015c01f00560a541e380971a7e03ac0738188831f0d8c14640eb803e00ac09c8097284234fc1e38295075e50b4075950f24120e44899818f0626167410e8669057903ae1d7942d28420a541e382d7001217ba04bc097003e00ac325919301d60a541e3857701cf19c48994097803e00ac09c83c7052a0ebc970809701ce0b0c31c8de507ea4752073d2e1078e0ebc1b580e704e2114e338856c81cf0a548ea8de10cd244ca04bc02b003e0a542fa80970cee4a4204bc585078e079c0cb85f50e764b8414a83af06d6039c33480970ad90846006820b0da9063e1e38295075e0e5433489768273000c933862728ed025e13886771bc100b634e8b448057007c1d7802b031e00b469f87070cee19e49a980972402006403d845908a612441f0930b0772032c09c84bf2aee1adc28685130a820844a2941398e121fcc3a1813905ea2bbc243cd371835085607f8ace805b00ac00f83af0cee25dc016812129c604dc0e3858507920fc42c98e3b07c100b601593530056007c0c784a30bea00b433c86770032480422c845328f60104a868513090e085428d82270ba63594985455585860aea28dc5370a35092e1258a708a3714a4524849f14ed135e1c4815710a500b629b802c831f007c1d78587031e0484a7181370b0a0f2425a864b250216821f8c3c91a7e0dac1f0418f8056007c0c780b91a7e0fc2248c04106be0ccc243c21d039f16748c24097875e025c1af81ce87e3121c29983f0890f127c1fec19f0c6d063e015801f0b0e17d4a8984b5090a192c38386790ce2063c00c93390e660fc417a849f20aa3ecc827849716550fc661a8d3715e5063e2fa83af012e073c0c7835f093e109a0e7c571012e063c2c4849f0fe2178456b418f96d234dc56140e38e2654fc15f40978ae216243f8882b012e45845b8849f15ad025e5af849f158900ae00f83af00560f841c183c9012e185c33b84a30582170c15e80cb0416038c03d80af08b2114c1fe94b70922006c0bc40e3803e0ebc1f0828d2aba038c1f887fc81c7007c1d783e107920ff46b28324812f007c1d7802b07c20e0c0e7818f003e00ac1d783e107020e0c1e494150b0e121c03d851b0cee19e425a82c101c6121406584d7002a025c03681790923089c24844d7824202cc319942f00ca1ac43fe4487831e007c01583af07c20f2409085872a26083433c84b50fee0a34075832527e6135c00a817929e1063e00f802b075e0f841c1818f039f082433b9128831f007c01583af07c20e0c1e481210b0e073c28d806923fa063c31984b4839f007c01583af07c20f2409085872a26083433c84b50fee121c14680eb01c601d4277819b236a073c26284e68a37082c9ee44c389861afa266c4bf08a210cc05944c18c064a7a228c043007e139a219c06900da4fa2213c5370b6d0c9e449867c82a30ebc2c285f5245a079c0cb813701df214c07340a79f82415c0968f128057007c1ee83af0b0e109c33b86790056128c05380ef28a204dc26640ef92ee12fc1ae8363075e17d4a8994771aca0ff4192828904160acc077839500360c9ca8593770cfa13a2015c363075e05440908977038e161491681e7032e039c1c4802a82a325dc1d7835d06c612d4a5c815104fa02cc15f801500d201b42429227044d054625f9513090a566c8d681510d6a225c0bc8395002a0acc1928288884f007c1ae8363075e19dc33c84510946029c21991a7084e0a2410584d728a2538c2c284c089af17d40e740a7814e09f49184451803e0f7433b83af0b0e12d4a5c845102421336a718585245a13062c980e688a3007c1b185f50e121fbc89a845087fb49746b283fc892329242f280fd0b51073ea898a49019615cc24f85890fde1fc489a875303a6073c1b783a303b6069c5374451949207342f2407d80360034a71807c884b525c16043fda99a066a1fdd4b5003d0fc60e2855508bd0fae9a3850c87230a541d793f723250c968d3923b0a250b7e6b2948485b703fc59c424b81f603fc523422d84963c8a016ca51093e28fa00fc22d003e0b6c01683250fba28941d98a1f0ade16243f787f1106e1d4c41582931af64f848bd89ec845b0c9425f82db003e00b41d9822d0c960e4416f829522d2) (ReplayFast.packedGroup 6 0x4214ecba50a462e62058c6770ce202c414e85b08d53317c6bf8751106e051c4fb927301ee32dc29684b1193d1a465ed831529b61a42352c34d0d210dd61ba8c208d230efc57b4407869a2bda1bacbdb0d22317c1da80db05220bbc1ce83bb080e0d1c658829310761d4c3c092cf06e91a465ed834d080f101c344c7a3106e0a4c65845cd852a17322f3c0df00be13bc04881c28b6f017c0a1448b891616da0c5c39d0315173669e83cb022a06340c885e700be4eba2dcc091004914060b58171004912f60c2945e83e307c40f9879c88eb118423a4251a25a0e0c2e1421f8b7212f20a3ca9504a2051c2808a8d096607ec9fd821f078a2a5c1d585cd14ea4f7c4cb45cd8b9a1a2216ed28325e5087e5208a4705ba26420a3c251152a12cc079870b028e298c10f89a0828f09440a38a94897303cc25c41478e16051a25cc70b1ef5094654a825115122a34259869113360efc547857b272212e496487508d234fec54b468b87562dca344c84b1345199e1a38dbe8cb70efc3a8875303f24572081c3bf19be036406785a711da1e8c89a883728d6040a128ca9504a22a641df8a63096634a44d042518cce2984259865b04a11a06a87959e8ccf297c32d84b30cce0bf44cd4667877e29343d2882b23d62a5a32dc705028f12cc0a3442b8cce10aa0c5d47106921a220a3c65b2421040e5358551028e040c0c5467f80221b24366907e8c9b0edc37d8913268900a61db864d0051199e4b285fe8cc713547f645ff8bfe46ec172465b81a6036c4ca41eb828e07aa32cc1850679195650780d117a518e65fb943b146d18d63ee8677122518ce14d80248c5703e42de461d9afe27922f7c27127e917ae6bf89dc86df0dbc3d945e7822a196c69e45e38902335a2eec6c1005d174e3d183f3149912a61ed8bee82cb45840b2882887ef14dc0a48a8c84a32a6c4ce92d51545052629b8149003e297c128856f130d094625483f6841f083c147414984a216142b5814884a3094429b8a4284a3052429b85d304a217742f0c573130d177652f8463019615cc2c487f128862a22128c5d30a6e0f142b985890ff21eac3f8882b2aee2a241288a968ba7052429b8573130e297c1e38573052a46f41f745bd8cc62ff22dbc837226a29ac4b381852619155606d89aa88df043c0898024881f15cc2c443e3967e11b457243358e0e0ec437a8649118e0b0415e91e10bba0cd420783e2884f47ac31780db09110ac66bf80db05610ade1c1881084bb212c5184149829230640a483c323ce197465141878a6e14a45334149856e155400f8149030e15c4a1f8bac830f09744fd4149884e155400f82b7029217d407c84830a6e299455a81871345109e2aa8427093e11ba2aac4b10aa916863228e688aab15541e191e70cba14dc547459f8416490a2c9c5330a6e291215bc2b7029215541e191e70cba15c42c487ef0e0e528c31b81f920b5155629b853314e5146e030869087ef35fc53240078e2e001a15bc4b10b26007c0a485710b121fc43a987c70b3e146c2aa859508ee189ca158565056e50ec1fb8bb68b3f15c42c487f10ea61fbc41b801f01e60a4c2cb80d30b3e0bc47ca459f8a6e29922cbcd7f13c516560698daa8b271c1c0a445559afe2ed2108c0090421120e1e1848288c70edc2f5445d803e118a07ac45d01e904e609381388a1b0ef46ae44d18ae21b8224cc3a71a5911661db86490df5103e93786b287f7212c66543179afe2f820adc3bb02b50b2e1e0830284bb275c16589f08467036c4ee414984660c5c12e814904650b2e2b885e682b70bbc417414989e2052422c850d0aaa15bc2c487f110561d4c3f787cf106e11846bf911b26ea2ef4468815b292a187ca2a849929e61954341877d07f5052627882cb0a6e21ec53a8a7d0ade1184a4a861f0b12195432c87ef0fe21f0c3a9882b0d06446ca798e6d029218ac268840e859714dc1dd845505962ad42b886270b2915565da846d188d143652e846d14f9130e1dd84c284bb08cc12e8317983214dc22a8aaa84bb08cc18b84590a1a15bc2c487f10ff21d4c3d5825d0a3735fc52e445988aa14dc22c44c385de293218bc23309860efc28686490a6e0b2e1ce8571292a55cc2c482cb05e61fbc3f887f90f3a295c3a987ab2236507c1ea80cb062e4ffc540450d8a6e29d2261c2330ade16243fc87ab08aa097453844599a92299209ac2cd2185035606a82f10269103e3be859682d34b7c06c814902d21a543a584bc880f0e6c69c4275873e09d21fdc62b0b2d0ade6bf89d684c728c431789e2849b0a4c67f422d8d9a414210bc3a324ad01f66a6845e80570a1c14680410165007e00f807d00564faa0c7c677057900ae00f802b00fa1c1c1d785710b121fc48be8a1880fb007c03e818f06be02ec00f807d04c6063c0ba8217049a4d4c0158d3f06be08b42b884bf0b121c643f79135080e55dc35b82b70cfa144c22784e6856f061453589b0849b007c03e8263031e0d7c0ba8217097e0adc40f840f2359085e1af83af0412085a0c7c02b003e098c463807d1a7e15c4126858882a302bc30b818e80fb130c1fd802b08de054403e801e87e320ac22c407d879201f42c281c7075e17d491683e1250204dc4298554849b1fc4415824d07e2212c51d9161140905460a884c3805611be37383c508de1c421f8c9fb22c2)) (q (ReplayFast.packedGroup 6 0x15cc371846d0a3e14cc046943f13e214244f7445988b214a45db44598a5211644fa4487862615d460a41eb80b607ac0e84313853a0c4c1908c2286270a7406683130ae6121c61885890ff2187c3d586d12aad121e243851f183d121e29480f718390dd63a886d125790c4e57f851f0a522bec07b8af8853b033414e8313090e27aa189c53714810a762558374819b033414e831309ae303469f84c089af42ec60a4459a8823102189c0cd0a6e29c2158c5a528b1067e1d8916c819b067c22c80cd053a12ac1588d3f0a3e3172158cc610562147c63342b1a88e0ac463142b586260ad20cfc4d7003e033414e819f296a14762ee848c833f067c63144d789ae1164066829d13fe34fc280c51f1429135e26b83c91022116426b8d3f09ff147c04644f981a603445e244d7819a0a745e08da718c51166066853708b112be09b959e893312c418742ad9af64f8406584fe82af4c6c34640cd853a033415690bb02ad0c3e28f830e82af055c16982d98d76324a156c0cd053a42ec156801f066d0ab6156833713ba0a441e18a1f0cba0a4c41f87890a66286ca2380f9249a0b645a9822106c23142156c3790ae2067c0f9d43f17c1033606684ab07ee12c455340cd833e033429b83f70a3e2aca066c29d019a191cac8891315390336235858709f2117406684d703e6268c51d852b0a6a28e42188a2883e70a441d383c30ae250ec06882f118021d443ab849903e620dc3c186ff0fd20ab42f486850cae1714257880b0c621b2496244d794ca2ffc295853509ae2fe227cc5210a3a128c55244d788622fb214ec29d18160a7422a8c58856303e4241429d853a0ac425584d706eb0fdc1ba44d782ae130636086c500210dd629b851f14f10ac614e82b102ae1b0400886bb08aa32ba158c2b106ea12acab583f7156d0dd61ba853707ee147ca908d4915590dd615886470562244c29b852915210ac6255853707ee15d428f8abe82af055c0b88157032602740de429d853a27ac14e83750b6a2eb214ec2b1053a281422b851f08ba276214ec2b1053911660cf8a80853b0a741bcc51f08b90ac62d782b106ea0de420cc3cf0a3e14a402780f71472115c4f243798cca269c0f783f686eb007c1b8c3cf066f147c02742b1856215d450c4335a8762ffa158c3cf0b0e1c34a63429d873a448c32787a90f960f6c5e34299813a06e42e04273a8324e8433d42619c1e348c1308df883ab3f9c0d58efc82c7013420a410381ca38f2050c5fb027a0b9201ac0a1056255ac01a81a30962058a050c0a125e2028462f8c21006a528c58b81d51b31028664a82b1014200d40d1846329521062050cc950142317a056c1a322b1028601a8ead01421a2439e40a199e6304a01ac4ab05620edc0a384f9192a0ac40818035028e09cc90e841908c500d664a82b1028e040c139956b0c920edc14c921d073a0cd41b880df01ca02b4050815708b249cca65940b107a1c7c34986db006a070c19b81bc806b02ac14e860d00690dc615f82c104260e0c14b80a103ce078c2a481110a02135a19ac2b104e6487435442738c92170c054836104e60de2081c2b10206118c06594db155e3252081c1030196536c3208cdf1929040e1588649076e0b041c181470b620a64a228b25166a040c58542b78aca19320f2c70701760adc19a4157a88e4c8413440ad8142150c2a081e703ca0e040888269015a055a158c4ab05622f6a190c70728210ac61588321111632dc15883210e0e504429881468643325419081a3243e0efc34843218642051c1ba8cfd08ae1abc61f4321864232521a9c0a910710c861a9921f0d450ac65ed832106e21594260862b0e0e0ec4ac893c728564ee463d8c130c4e0ac45bc462b898212ac634832103460dd463d44c186e20c84315870707624f1c9dc87070aca50ac31394a307422c5c6108b87052207fc17682af0efe1e1c2608cb08d8712fc25182468c5718ac190435383460d4a35ac5ff238d0e66087944e86e30c841b887072b224ee41cc8c5e85630bb414883a705610e666548cb7170e4efc34e816707310dc61b88c5e8d674bdc2d3462b834612ac1a94371992a0c840d184ab06ea340c3a4947086a732541ba8ca886432f6c3598c5f0742564465494a3162e051c1d8870706a6057c6bf87510eaa44d43cd86b50aca50ac37b863b0d260164190942506e22e1c658857f23de07743158c208d6b14c465b46b397b6317c64a8a9506960efc34884a30a72327a351cec10d232bdc654459f85f20bbc5b744798afe11e22bccc2f164a212c66c44c1878650da1ccd19128490d4e1a98c5e863f15e42be8d0c853330844258cb084e71e5414c86a310c5091e18f94468207051c1ba83b70c92040c49385650982249c2b28c21196e51c40eacb4f1961040e18a94db028e0dd41db8649020613042b28459062a0e641db8649162e07541b3864d07120e0c14b82730012027411b8719170d0756054859f0196039406f80a1048e49cca65940b10761d4c0ea44c1862a536c58b84c1288e51141c1813d058113061cc92732996502c41d87530f321a4465b4247848e130492841d583aa05640de459f8582167c1c48383052e09ca081c93f02063082354cafd15aa0bcc41087a3106e0a4c59e469182ce1a749de93cd06450dd65ed814706ea1a443548b170d5f16442d8c6c124e6) (q (ReplayFast.packedGroup 6 0x151c25e8ea50cd908d6070807506be0cda0b8c2ff05f2122ca8d842313cd05ae2948c9080eb018407081c3038a05ac0b882dd00ea065411a823d0b3217ec88b902e85bb15c44e2943f16a10a6e2948ad084631c1c97341a1a33a08c411e41578ff21eac3f791352abd01d60d0829b00ea055a14dd02f189601d40d0823d001a4c9a030c0e106860184058cd3d0322063408a83cb013a02a411f40618686038403083470796511408a829b0286032c557849880c30d0c2b58541022a0eb41da83bb0b7a0b7405880610c7646821ddc0e1068634f40c8818d022a0f2c0e28171047d0eb6070829b0b0e1c3483483cb288a1b04368801087231874519434385360f2c07094450677177402743358bd6287216ec6f70cee1bea15cc529139d0a6e1e5912b01c1095e069865481c3095c29b83f701c1095e29b853309462a2a070c24b152500be017808c81930a6c087846701c20322118c6050a25083e146828f045e0144107828d004a1a5c4a18231101e095c263851a84cf092c046423582ae312a0c4c267031208d2133d0e509223cba12ec0412a850936920826729fe4392107c09f041d086e10d8342849713c42ee423f8c660b5a112c3a703a107e61c8850e82ef0a6c934415b897e05da0a4c24b2735040e28f801f803e040c1d6815b02920d7c2b883e1197a0e044f995408293007c0a4415b8642052629b8a92803f040c0ad829d019a007c235814906be15cc1f7883703f227dc368904a82ff14a465c416988da14a451e401f88d605241af83ad02d2007c8958381163205fcab4872f07b605d4381401f82d2007c2b881ef13560ae457641ef88da50fc4de416988d60c840a4415b820605a41af829d02b60f042b983ad03de0c84895838109560cec0ba81bf030a076c3af876313e6210412641ef82d20a740ad8103003e07bc112825d0ae64bcc3af875307d218e2112c88b067507be00f959103de12fc2b1850910960894345875f1d1a1daa112c5730d3e0b7419a41efab2207bc294884b07d228e20f7c529044905a614e810302b60fdcac881690a6e07bc42584310a662a920b4c84b0bc9056e081829d019a05a40ad41d3813a16e20b4c16916260d7c1d6832107c20e042528b1902ff18dca2d8292801f003c0e14169803e05a44db813b15c505a629486150a120ff208bc9bd022e2bb20adc103019a0fdcac8815b149210c42c9415b8a6e293a08bd441167d040e081829d019a045c0b481d302b605fc1658573077655e429982f319da1cac5cf417f859635245fd415b877608fc5a4815b15d205fc293423f9a922ba4ab58b4083a714dc52582cb156505a6081829d022e03342f18b22822f040c08b829d019a2ccc66783c1073a05a4683853f084505a60b48bf32ad614a46804169884233ea081c16903a60a7408b83f7047e040c1f882cb078215cc1fd852102fe16221fdc39d0e56247c1ab8b8287e30b2c6a4857517fd040e1f8845d0c92040c1da83c126420e7432d941f2236032c0ac82c1052e214c27780912ac2247a1f8c0f7059635242948bf8847f05a40e9829d022e0fc41fd841908ba0fdc1e0839d047e44d4243423f82ea1e8c1eb83d505e60d1c22c8209080a02a43ca820d280218f4309823e890f47bc258853319d111662118b9c88330fdc1fd84cb073a0a741e085730346106489a81dd223247bc1ce8cff12da2fbc0f5915b098510663d184c308462fda1fdc33b05390fc61fb80f70677212c2ef430d8a5228ca0e9c11707ee074c0b4829d07f60a7416580f7093e0c0c29984b119850c0e00f8a2508da27720e9c29d08b205a20bfc3b3073e1fc43fc817f07e105a608b80cd053a05a42ba81d308aa2cfa0e9c3f701ee11543814169819a045c58e83f70606151c2658b2703460eac58f857108c20f6c1f787c30fe21d4c41581d302d20742181c3f701ee151a08bc1170675052e25b814b061908964258d0a83df212c55a41879096330a08bc225022e0a740f784870832061c25f8563060647bc29b8575156910660d183c1083212fc2b181750a1213a434984d70a424f54177853317d914862998cee89af041ca984419873a0f042b984d703ba47bc88c84190f4a14a43a9897d03d6342a26bc39d078244d43d184c3084614a460143138a522792181c75f226a1e8c26185370d1629b20f7c1ef0606121c25583128833130c5ea4313909615cc294841906262fe2181c1ef0956007c0c3c18708421792112c117053a135c22c82250a1212ac3a783e906050896112829c89af07bc22cc52910963352181c533199108961e083030449045e14e80cd022e0cee255804e822f045c22c833b0a12121c1dd839d0c6e135c177853315c1135e2b786f88677128c2c94117867611642558116897b14a45734117803e2b648ef87a50f5220ac3e583db022d121e255845c88b30cec5938547086254a219dc4590c8e244c255801f0cda14a419d44598c8e244c2a34353905220cc89a875903b612f44c9433ba2462b9a189c39b1a8d0a76605829d090e0d7c1d68313019a2bbc2b9845909ae05d41a9912b07020ee419d833f0982084c34993210bce06fc98581850c4e1d740ed435386be05d41d6912b07020d4c8a444d78a52307222cc379019a0a741898aef0ae61b8c22c84d713ae0eac28f8533011a2ec42848bb3287a1eca26bcaef08b2) (ReplayFast.packedGroup 6 0x2efa0bdc17b02ff0ef42b9891d293905ee01c852918b505ae255816b016214a457386a5166105ae05880390a522c1a0b3cd7f044a33340b38c60822306040e484e081ef0c5c66540b18222092c0bd80b11a7e03cc50a848d0be502c6058824b0222013c2c2819324d605ec0b580f70d6e15c42c4861f0fe21d4ca1f82dc81ef05ec058824b0222013c0b58039042e16140c9926b0d6e12fc287841b0ae2511c07c94450b220ee407b86ff107620fc41587210dd6098c250865d058a27c20b5c0b104960444027816b02f705ec08883c9049634fc24691a5011905ee058811104961b0c027416b8b0a064c93581c7097e143c2b286dd0a06180c35f85ab08d2031ca23415b83ea162208bd43f140627fc06d81e0822b0e841df817b054212ea088c51f022212ac058810d194e11b45ec41118162043428f8111197a528c6494111895602c4086851f0072329c62e86a517b10436a238111021a01940c98253020712fc12340f7947627ec2418a36816303dc69f85290162040c2da8bd6816314a40588a1281ef14a407b81150a3e342208ad44117ad040e5f1944119a903de28080b1816214a407b8d3f0a3e32d2030d4450702064ca2388ed02b250bc03081bc81ef32445eb8c1d08ae32b2058c529007202c408a857118b6050c06585892336138a030c09d04d100e618a81030072045c0b58061057100e6030816b01c200e407b851f1629045e0b580e10072018408b942115be056c593846d0535056e070942101ee147c5914117822e13fc08b82310071045e070803901ee12fc0b5817500c2056c0bf881f0d26045c4d8417f82b6038401c80f702d601842b880e103de09520adc15b02d707740bf839d02d60c5407080390996068c0c281c1007205ac0bf8185073a0ef410780e083bb0c0c0bf839d077a0c5407080390ae6132c0d181eb06660c4c5ee83472aae0eb43d1823503b90cce0bf839d077a038401c820f82ea1aac9068347123d07ae181817f073a0ef40b585730072132c18a80e10346083c48f8bdd03d6523a181c17f073a05ac18a80e10072132c0d180f7060606140e0c333077a15cc48e8a4d05f22e220c2c0e10ae607040c2872522310c0e18a80e1007203dc0bf839d077a05ac26581a3060644640c281c1066e038401c80f717b90706054945c82ff0384a108039038205fc31a8c9708da05ac1a180e0838307041a941eb905220cc89a875903d50d4e2b9858909161fba0e0c03901c205aca108bcf0382083c64b846d068750842558c8c841f02a41b086dd076a1f7448988f10cd219cc32186c107020e6410741c1807203840b5942106c202a45e7857302ea12fc07b81c1030a325c1e2853308da0e9c0ed83530ebe44d4374868b07e61b5c3698563219e185c6604313873a0ef42b9831501c205d426581a3241a1a4c1a186e9046a0c4c41443438a3e301a19bc235077a15cc0ee8422866708d41de85730ba60c4e0ee8d16846b03840ba87530eb61e9441a95571cda0d1c11a430d8f461e943a981dc83d7076c0eed13503ba07c40f54303a26a0e742118bdc82d7103c3f7913502d6038401c836102ea372c0df42dd97d227747328bde857315d458c4039807205a20bfc51f17c900e60bf803900c20ae41df8d290cda12aca918d7f15ee1d4441b86d12ae90ae607083e50a8d0a6e2558b1c84ab508458e417f8a5205fc28c86bd0956329411ec3bd1afe0dd457b417f807214a407083e5192100e60bf80390aea0384a10852917c505fe5ee803980720184a99803900c2038429494210aea2c82075d1bb09a100e60bf83a708da14a407580390aea33342528cc4807315cc11e865f04aa372c11e80e116c600e41b080af038508f60b494411966518c656416b81c200e40b580f7046314743ee416b8d7a038401c83b5046208f428c816a847b00e41da806101c208f42a3823186be08c20adc06115b900e6070829b02ea00e40ad851f011a03ac3a783031d7a287214dc15b007203ac32f415b8536175c14d80e102b605d401c806105720d7c9068693022f4b1408b42b9a8822c7a14dc03901d62f3a0bbc7f102e30f6c572415b81d6056a0b4c52917ad056e0ad80391a6e183a0adc03900c20384a10854681d75084070407585fe0bf45ac4039879e01d4070858705ba0a6c1b8932102d205d425f817102b6158c28480eb2aa202d40ca806d00d606fc199870d138a4ae401c4171873a56a41de817113aa26fc23689ca82d30ef42b9839d06262d8c0b480ed061a0ae417c83d70f461e9489a875303ba507c07c80cb02ed0b7628c829b879e01840708ac1066e08f40ba84bf158e0f643d287a910561f2c16e423d879e0a6c1ab823c846b1a4c906415781a60344571407581c201d41af823502ae03dc0b5838b0ae6038411a815701ee01d41a383bd07760c4c1cd834307a90eee28c838b81c208d40ab80f700ea0d7c1a380610479055e11a80e100ea0d7c1a381570ae60e2c0ba81bd030a0eb41dd83030e9e142450e43bb979e510464743ad873a14321c5c15701c201d41af834702d615cc1ce9557068714343d281850ea60e2c0de4157846a038403a835f068e0184299823d02ae2c9c56f8b1b08da142458e415781c2018403a834706be08f40ba81bd030a08d425f8ac107b2055c3d2882b05bb045c7368693103e0f6c1f18b2e847b))))) (q (q (q (ReplayFast.packedGroup 6 0x5960038c9e82bb001c767415b800e32520acc00717ce3a645114151800e4e620a6c14d17461a6c5bb414d8d321a745bd413b800e2e1a08bc00706a2317a08ac0070af104360038c2081c30bc45ef40d9800e03f407d8c44819f001c9394063800e336200fc7070642018a003c01f000e0382043c19b03f1001e1bc800680b7016c4dd4063a9664ee41c1806280c3159437984b50d4e1a8430b808680b70b6c57c4023885a4e7c03981e2803f038425880070a66007c2e6802325e22c44a448ca0804714cc0118ca10aea322a011c533000e007c23180cb0ae20784645401f8a66001c01181e500b6147c00f806116020a744258c6e80c3147c588806112620592030cc3b109633ba02dc007004614cc08a84ab01f2305c64c84831935008e299802309564624030816b03ba147c00f805b053a1204637405b8a3e0e742b8834d2992337c476850d2a4e1e8c06780d902ba016c95481f10639018658d8b2b08aa2bca011c533021a15c4003802307460d3442f80610f1a459a086c30f021a331208ac3af07920f8494d8191031a06dc2db40f7aa7644a206bc12704ad03362be8ab88163084c108407d8ae60c7a00fc315003d018e1db94dc8073072431140238b9a0332003c039004602c4003807d00c6035c07b8573022a04ec4ec4115a87a399207bc03915b626ac23e875302ed035e01c8aed13ce035c5e640638046001c031803917ee2f148b088330f9612a203ec4b1004602c40318007030a00e403e85331786238c075c80502c901f60118bdd000f001c03e83b101d61594011803925e2204438383b923424ee482d8711022a19ac33a908d21060b4412d8b4c80fb018c058802300722b6c5718ae507460f6c3f887530f66331c29984b115c1018e0a680630a6612ac075802302a2045c20585730b12158c3f787f1226a1d4c41580f700f9054629984ab0046128c4ef414d8a6602c401184a315c1045e69b8bec80fb279c0e68bfe80c75644003402380fa15cca1f807d022e053401180390a3e1784501886102ca28da011c0eb0aca001c1d88117029a03cc03e80230e0e1bdca1586a100c618440a880d102b250ea0a8c0eb00fa045c0a680070aca1c1ca15862700460ec437b86a100c6184407981511462165c06d81598ea23e9441b86cd13ed05466dd8a0e829b128c01141178962008a07bc2ad0d15008e07580230a6601f42b98039000e50fc2b98a01022e03dc09dd1a922c1045e38395910aca50ac51386271b7628a207bca2f288233ba011c07d000e008c1b180a901ed008e03e857301d600e408b80230276550208bc533000e00e408b814d02a240dc0ff8b7e82a31c1c650414d81d600e4011411798e6045c5ba413b874e1d4c41595871b2a1baa08bc70725e2416c176829c822b0ec438394f881ef15cc2c487f10ea60894ac38159019606ec0ec814280fb045c08a80b100fa128c09d85712a7a50fc4dc8171136d01f60758117000e00e41d887070aca1bdca1586a100c6184407b836302a202bc303807d051d03de08a800701d602c4ac8953d01e61c1c07b8565076200e4a098f8503fe26a40fb8acc822f04540588533022d04ee09d89bc822f26d4a208b2a822b12c40588533162103ae0b4852901d602c408a85d7007202c400380eb0a520454503814d2b2228f408b9160829b15cca1e8390822b04544dd41178ae646a208ad441167103de01c814d135d03ae2588529007203ac05880f70a3e14cc596895f02ca33d2007c00f038903ae003803907621c1c9dc94f7096214a407b94fb01d503de2998c7081d714cc5ca401781fa005a06bc57302b5001e07580b1000e04542b880d70b121fc43a983351a6e03da08ac0b1000e03ac08a85730a32113408b416781b6276a08bc039022e276208ac571022a055c0f041158ae200e44d781151355053601c8adb28822c12075c0b1000e03ac2b880d7029a34dc0f9414d8ae200e44ff89dd074250f4a3881d11442056428f804f1d7a1d3a075c0b1000e03ac56e8519094614cc4ef40eb81d615cc0038039022a14644fe40eb8b6a02c400384a30ee9035e56f8b1f288226ca003c17b095603ac2b88167099600e41e280d7000e23745ef8bc107b611841d1851f0fde1fc438895770f8644d43a9810502021ae453581d1029a087a06bc0eb095615c4665943d062d001e1d383c50b121c44abb91e70fde1fc40828101092644d40f8875328aa29acac3868309f6053406b800682f712ac05880eb15be2c746bf87530fe20f6c58f41718c5e12248f5416b830e3092075c0eb095602c41df816b073a05c40e08039053a0b2c6a48bc682e305fc01c829d178a115c63a416b877e00e40b581eb02f6186c06d817083d72bd4597845715c50776619884b19d1061601c81dd030a0f8c1ed87f10ea620ac6bf916115d906162998b2881d712c4075417ba83e1d4c3d287f129920f6c58240eb895605ec0c280eb0a661dc45f640eb873a0ef429984070a3e0d34a6480eb19d5061601c81850a6608f4636417b816205ea08ac5890fe21fe43d5811483bb2b6c581846d161905ee2b880390b121fc43fc87530f5653240bd41158ea6507c08a911a82f72b6c6bf8b0282d700e456d829d08ae2c12075c7a301d61f020b3c03902d614a45f184ab02ce1d4c3f883db19a905ae0bd816a83830d3448f41858072) (ReplayFast.packedGroup 6 0x49c25f80d506fe04840448fb481ab4c3c9b991ac80b302b41518029024e5644098815106ce056482540578262564402c804b077e036402b8311031604ea02cc04b2b2204c40a881270c8e1b0c1b380cf0d82421c02c84a309da42b4112816505563e5ca36813b01023cc202cd59102a2015c188805907b1012eac8815a80530a8c05680290096564406a805702b603662da822481ab56440ad80d5073a0724093834307a601663d18837042d012e0568127054600a4ac881310c8e036402580f92a1e016408b87e501fd045e093950f24120d0c09886f102b603fc077822f022e0d440c34117822e0a1207fd24905d23604112405982625644185839702b60cd43d1913502e2061a025c0590616012c1bb837b110901662de9591024e0d0c0ae8679094619c40b282e508ca46ec02c80ff04ee544c242873282bb16f4ac881270686191c0c1837706f60b9c33083df0cde0b8411784a30596059407f82772a2605a439940ff83da1cb48a340d9815a049c15180292b2204840448fb302b6035617b810c8113036416e80ff03b900a605682a3033e049ca7780290112118c0ae817c805302b4151819f29de00a4044c293022900a6056812701e60a8c32483b71aca067c91580d51bc200a4138827d04fe0b9433880890dea1a1c008816b04590356a77812701aa359491583431f6a412c09693d31e15035609380d508c604849e9951281ab53bc0938343024e03cc06a8f6c833f0a8c056819f02b60a4e1df8127068635641564261830a0b82056c34905450186151834904c201840ad8131057204c41a580ac84c30a8c030832b02ba056c17f82f7030e043409d837f041615dc0c64217852607ba0aec15b05fa08920acc15d02b105f60798f6b01ab034c130821680c30abc1518035066e00d403083b1034602ec1a388c702fa1bd4349959125e219241a482ad0572043423e815f07461d543cd832303fa0afc6b281ef246e03fc7d64061806a5644079834903460ab415c822501ae11f40af83a30eae1d543a187c90f3607bc23b8ddf01aa189c09d810d2b2a02ec0308693068e05f419182a71eb90d2601a830286570cac1a482a306064bc4ac882ad021a3a343b0872129da07ba195c32b069300d4151432b8656056c0d1830302620ae41a587008657075c157832b02b60c0c187813105721cf43d1913526d207ba195c0350e1a0abe38382a284030ea4100862d055d0bc68f7815f27a10a4e149810c85b717fc217429981220a62165d1c5238d00de2ce8f5a804309349d0803722ee090c01042c58562497a130c0d101b60b2a0f9c1f30655092e2f692c083e7123c026913a83e3036c4f241d5a90a4c420e5d2cb0b1d0706358817d038107261df83c303c100de01b90be834f135416241a586220b6c17882f303e5062e15c818b053903b61258349042502fe1ac8b7c812713cc27a902280e307540d781a71e05014618781e10782098a024cd33028d011628385b30ab500161e381cb03920e3c0018625004a01c41b782e28007000c0e481c708de044c0498005008a03748e981471b6e348c0d28dda80070d4c076836300060e3c1e3836f05c63b2c038919d017e17ec0288005290601248fb826103e10dbe1e3837d1d010d4e1be824f8e164f1a076c3c706fa0f82001c37d078e0f840018113027a0012001c36306be000c31381c9039603b41c7837d0c4a00940388073049e0d4c15e924924ce26fc48b86ad1ac50d4e1b1835f0392072c0768650849f2354a4693611a7634ac1278d2e820f061c083810c869b12ac0a34343863a0cde0988302866b0c3c18e83d486671ccc00c81f0853306dc14c432988b6010c20b42c588861eb43f082c4864313d483b4007800e167a01ac0070069051e0038146863f001c644431d800e536a18bc007243d0c4e00392fe8623001c726430f800e3b02186c00724390c1e003893e8607001c50b42f1800e27e2176c00717750b760038afc85b7001c51142cb800e28d2162c0070a750ae60038c5e855b001c65442a3800e32fa150c00716850a760038cb68537001c59a4285800e2c2a131c0071649095e0038aa084ab001c6734253800e3342125c007150d08f60038c80846b001c6344231800e2a52112c00717b5087e0038aea842f001c5fa4213800e296a108c00716f1083e0038b6e83ff001c5ae41f7800e2b520fac007172107ce00389d283e3001c5cc41ef800e32c20f5c007174107960038c4483c3001c61741dd800e2cf20edc00718fd07660038b4a83a30f142bf830710761d7c4fb81db0d6e19620e0d215011e40420ddc64529c9005e66d800703b233240e08ce5164e339c00b84a719a5005e0dd8a2503a2005a0ecc007095a339a0e8c1bb144a1f443ea87530eca07361b78e3e8383001c67381c1095a33220e2cd6528dd07060038b27078a339c66d857d0376289407e84a719a6118471f875f0ec21f1c390849b0836367c35b896119c2034c23a41bb800e12cc673419181a2034c5ab418586ee4c22098c0070261022e0458185052a0a5ca718e950049022e1d9836129820ca414286130622022a0c6c0070b61061e0038b16830b170c997915682ff001c25985b082f70ef41ce85a7061a14320bbc2fd054505c62bf8818805b00b45838699161900b634d802c82d7004474286cd025a3c420b4c48526e1)) (q (ReplayFast.packedGroup 6 0x405c953906c839b010c02b41458192075c0a2813f22c50686124829320d505160648145031b49c43608007036e06b40bdc4b3009d05160648007036e129c25981c502de4f0c33c8677028a144c008806d2a7e1ad411682bf16a505161a3814482e34f0c0b7c5430cfa4eb4304414b9f7208747db41458d6e1aca067c0d301fa04cc39f8741226a1d4c0e640c9895a001a055c043082602462ae814480fb13d4279902480c330ac51082f51719017e0db800700a6160c0f383cb026e4a32029c13f251900c61909016800f06340b08303000e0d7c0009301006a0244055813b036e06e40d0805f00a600c41588061238e089a030c2b1248a156428940538d620c7c029876d0b8d017e9808035058a01f418f821500c2017a03ec4eb097e207c6a74061806a1ac418f821d0cf2472c886405fa15e436412190c4806312fc2748541064d001e1b381610606001c01a8091013a02ac0db81b9076600c40b8816f26425514938914700bd00c60db8161060602ac01a803102de4c849af927100bf1c3436080cf221e0874881403182c20c0c04e8091000e0ecc429805f0582056c1df86270cce007a003c1610606001c0a78035027606dc1a3836702b60efc030821f03b20e6c17c803107a60a843d2816f1056074c8f580c9053501860b08303015604ec003836702b60184048809d036e06e41a3801f05b60a1403e93210342144c11f82e50bfa0e041bb929f039e086a03ec315034601f40bd4061829e024404e834701f2043c34b8061030e01f46d082f90449001e003815a81bb1c3404a4007836e04ec0b08303015602441b3834700f60efc0038315006a0c1c1518225021a0e7c0188291034a0f4c13a829d0f461e943d382ad02de1e04415877b01ba080496f93e104de09b434a82ab0c52088c3ce814b1ec5011e22280468533111c02342938886011a040c081008d0a16296804684ff149402342718a46011a12bc441008d092e21f8046849310f402342318876011a117c439008d087621b8046842f112402341a58c1a011a049c0930349017602e824a842b174419442078ba2058a0ffc4a10a7a1272003c00705da0bcc0ff41eda4d612fc1f541dd8a5e011a0e5c48d009e50ac04641c9830e0c1c07582b880ab442c810851309ee013c02a808c834b407c27b9104833f067c10a8ac2833f03ec07e8b68831f16040e5407f80fe011a0c5cd45008d062606880d31765060e17e956282fb0bec17f8bde80e306f4038417788fe11a40638142802b003400a80b682e3017c1b5416b8cc64132092c4df008d006e00d80150249059620e804682c3049c025415f87964714165842b068a46e20aec15f02c22f220acc6bb1429055e2f881571efe0a9c7d04157854a0aa485840bf817e0d6c1ab8a88817f02fc5294155808e081c8e7818881db2abc0fa40838106011a045c08b01da095a0a7c5ad02fd04c6399804682530ffc0234117818e133a083c539008d01662c0917900b10366a9a80d881ff0d9478540e9826e4c1206cc0d922221b3488a40d98da61b2488940d58e16505a066c4f928fd02c60ab8555136d02b606980d117e101c603881468117022c1aa834f0469022e0fa834b042101664b0807725a1011e02384b302c9011e0b2805919424fec0238c8b00b232845068bd125e2564460b8c99029e326a044c461019901661d58047191628340b2805919321ecc3a887570eb644d43c188350e16022460b83c7027245848f5841f18aa2f443138295025102260238c8b141a05941968bd103f62c448f78c9a808f011c02cc4a702c9011e0448ca1079e283464c837317a20efc02c8b111ab23d94a1c835716fe022ca2380468113059404493fb17a1022650682fd20b61c140b2405982ca0efc64d84b300b228346508e3f01fa0e7c3af91351b3e20ac3d1824880b3059425384b327f6326464d8a0d02ee2f4202bc4151456104a023cc9d05a5000e01a870c8003012c0009421217644ac1dc8383075e03a408681ef055a197408393d680030ebc0009225003e015c0864001808e0ebc02c8295031e01641b1804707ba02243388001052a0ebc9e28ecb000616641ca80b10439022602c8453008d01661b1805901ca02240a0948d26f2006409d4089808e0d8c33c8089240204ea044d3530319016602383af00b219dc1604059852e0e241b18047031a34fc9a98061096219dc33c82bf261e0162030c1d3098a0a6202cc143066604942148344808f011c18183af278e043405d835f006a0a8c02bc2b902aa07ba023c127296a011a025c047060604c415c805900ae012c118405982620ae40ad83bf2942007a02bcd3f0319012e9d3801e808f061c1818131078a0ae40f78e3f0ebe20ac8b0801e8053068c7da8fb71f7606e40d38faa803f018411882a3015a00a40258057003e02b409382a30052012c098805702a201640d2846306fe032c6b294cf008e48bc11f83b919be056a02cc029027600a405682a3009604c40a8812700ae192404482bf00b24c3c1b390d1219a11c4156408982a219241db8d65299e02241bf82bd046e0a5ca5b83670fd902260a88649261e011c159932b056e06041b39001219a434c26c829c80b30d9c7c64057844a049c09d82fb02f9012e01482a32b2202b402b813102a201641b3818d00960c3c044813b05fe062a044d1650262) (q (ReplayFast.packedGroup 6 0x391403c825f023e029a063c675024e458ca9f87cd070a01e40744081824e00948b182bf2a7e1f3403a80790295014e093805322c603da029c127094e0204560805300dd020604084a7024e0afc0639154822347541bb91ae81ef049c39b930700d6016415f8081894e473a02cc12716a62b0417284a700a60644264401d8102003c00e80f700b204b408840f781ee0074091c5170061047e5be82f701a62d9a088c059049604bc7a840f7803a02040078161005e00940a5812b00f20b942648075870a0a54130405980fa04ac77b821d1de900760408161005e00948ce805900f2129c00e84bf24e218fc1148074803b0584017800f010201640938b53094e009403c919d0aba139c2729373057e19dca0b9271003a01d202cd19d0d6a10ac1728581091e01dc3438058810305842ae800f24ce00940938081233a4e1c0398121085a04748cb8581097e03142ad838705c5020607c800f02c200bc0128127094e458c03a82ff010201f40698c8c80fb3b9410e8ee680eb2df45c0939101a61d443ab91350f9e1d0c3e481330aa22b3c23091f10af608c424d406f824e2b045be82fd077e01d41ce93df16ad014e17f82fb02fa02040678be0801f009409380530bb2049c02980252a1e014c093807d001e014c012812700fa48ac090802f24920a5403783670c9603da03ec03d2609014e0b0812700a601f2074c0e91fba0a4c7f040e9843a09247ef40d59e86092479f406180c204a461382ff16cd01f60748161005e0094093807d00f204b435a8127094e03cc06a8f0f043a3c3203cc19f05fe01e2074c161024e3bb42538d6501d2011c12582171fba47247ef40e9a6aa1fdc2cc91c701d1035614a848507ea35941bb82d6814f3d3c1498f52805f058428a8161023e004406a8025024e4294385835f002e048408893fb014e505c01740a78d621b24053411f81aa058401281272586429438584ad06be005c090811127f61b040e794172572491c00c814d014d03560b080d52149045e00886d11a9503560b083c7051605841e3811701aa0584a14811e822f048c1b1801702c20f1ca14912b0d62045c01281271e26029c097937f24563dda091c363002e05841e394292256049c0da812302da1ac478980a7025e526c7bb416d836a0d8c00b8161078e50a4895816d02e6047c2c0833d039e223c9238e190182029a091c363002e05841e394290d26045c08f8581067a123c9f4844b039e180c9ac83452a25047e0938266822f0d8c00b8161285244ac0a6870b095a020478b40c3a9660ebc1c18424810b030c0424111824e129c07981212a2503a67dc82571f75031ea87951280fb129c6b24053894e0712012c05302c2048c09380250fb612b428a80e880cf092410e90fc804b047c0b080530246049ca23813700ce009425680b480c3049c03082f705fe2daa012c16100a60094014941d0326048ca238067064a02bc0b88679050e0ce43fe402986c2005a012c1c702c2160c0c994470246049ca719445070e04dc0608053094e0464278830503460604a0e8017050601f401284130d6206a4056802880a705842c18123038e049c08b805306c2031ca228193288e0e1c0de813729c603040c040c780a6058428a811080a7045c0b08123024e129c029870b16a60d9c06383b3288a064ca2383832a7604dca25405382c2160c1828127095a30e42a1824700a5045e0b090a5231e044609180c78d82130400882f705b100962c181c7288a064ca23813729c60ddc1c18387004a0d840608181037a0e9490b40c18aba12fc9f481170ab50096a2283870706511c0c985832a0250740e18025018202bc063915702de040c088417b8062013430041238796049ca22812325e2099a091c3cb288a047e093833a810b11ec234405d80ba047c1418084823f041c0428017069a02e2042c085049619e4870405d8bf20174944842f010a011c33c90da80bb017414180858cf23cba02ec24104f219e402381072052436c85f9355267a19bc33a8f951fb202143948727239a048c102805d21cd0306060922b0aee047a0b5c599085d01f6057801680ab01f402a4145810201fc1094105895a0202075c1a3017201fc77140c9861a056a02fc185235d005e00384ad002d016e1c1948b0309005e00b81b9000e06dc38584b3094e05c4938805b0b1e152405580531aae19d4018405b802e001c0db870b02e212cc2b0805384e2023200bc0070372032400b8053094e0732029c0c90319005e00384b30372001c06480eb00a6005c02f805a81d715745658549097e163c93886790061017e18293fb0a9651b45608da301623daa02dc0c900a6005c00381b70372068c02f8145020a13c49e1805b094e071433c8677264a03aa0a2c0c9000e06dc0b78105809e49c436081ac80bf1ac40d48b2115a226ec5a28b0705fe539a029c007036e4a34029805f095a4c12080c67d2785016e0908ac91f6605ac02d40eb816203cc0144031834241dc10e906c80533d647b981a71edd005e01880c9002e06dc0149271253206b2018c0c9002e49c400381b7005200c40d681a10086129c01b84148053005c0bd8006802f051406481d7000e06dc0dc834709e216040b784a7060a12cc0e293c322c619e400b81cd005203ac5c58ccb143e06940698f7281d703f40808105138e21540d280eb1fea) (ReplayFast.packedGroup 6 0x1ac3db9013027e12cc0298019237601442a780f1003640b410c808080a312cc02984ab0006005400c801d0476166403587b7202604fc8dd8007013a105400d808120be413c1329076803b12cc2558003002a000400c801d2b16050c0658063028e01440408355155d007625980530956000c00c801d239e018c0a38081006b020c7828f1104b63c2200ec053002a46ec098401980a600548dd80030956053c9d98237047239140048599082a04c2000c4ab096600040a38053020d0056259801900e604fc0a08015006a007426981850cd6019200ec4b300e604fc00c801c806b00541d784b300e6050409f80190006016c1f3801d8ce2100c0864015896601cc09f8019000600d400a801d000e0544386810d21aa04d47ed401d80e6000c00a84b3011604fc00c8365209640ec7da82cd02190056039813f0006014c00e8075002a01e49518383227a078c2c293ec80f301d4259801d00e605042d0813f0032000c2558053082a498c05b81e300da061433586750cee006c83d4075896601cc0018035000e03245cd401d803212cc00e818680e712ac039806300ea051c03c8053010612ac25982ad03de118478483c3059e0b343e9407980a612ac0398063028e020c7918679034a3c7a03ac4b300320432031c4b3000200d4386806280e712cc001813a8033000c2598073003204ea039c13f028201d200cc0190cea19bc8c382e5027a0612037c15523760932031c4b30002000c031813b096607bc2598003019212ac156846100de1e942d3815a80df000c2598053095601e400f82ad0f8e20ac9f086270cf64f3c0378367023646ec039406f8006014c6f2932501421862031c4b3000200d4255800300a604ec03c810d00a6018c8dd824d267a0372031c05302aa19d43378063239e4d5415f406380de04bc179806280e70324039401d821a212c0f74003800619c433584b300fa0ebc12892ef003901f625980030cd601f418b84ab028e19bc3388653013e00d412a8241053e049c82d9083274e0c2411a878f041247340a49036813f33dc1ce8d550b92032c9ff81da80fb02a4001866f00fa014c2558289239e19c406c407d80a646ec05480030cde19ac255817f0262473c15f80e501be1fdc27781cf0a25006e03e822f209a41bc00d8fb680fb41f47dd905100370b4424b81e4800701f400d8003053e014c259809f00fa006c25980350e1a000c2558053068e04741068053239e1fdc175828e813f00d43868241024e2e6c82d908d20f63c5c12b890b0e6a420a031c0630cba078203ec4b3003600d438684ab0006014c0548141013e0c5c0dd841520ea1c345cd907b05060312039d0f500fa43c200dc4b3095600040a3800300360d7400e805300e617d40854073875e4bbc33c86770956014c09f813d057e008e8e781308037006c05d86770cf24ffc0a08566803712cc8b783c90039000e25980532376000c011801b051a4cf41728065812a0432028c1e100c6094c23c8262803701cc1a3802300a646ec259801b07663a841048675267a18fc9a382bf1bc220b468880cb00a2337c08a401b80e6014c25984ab06d2019400d810c80cb007c8dd8035052a053c8c382e5021e044c0a28377068a01941fa82b109d5006e2598053004e008c00191bb006a12ac16380dd267a0d144b286210cf60a242d285a302ee082c00d81030b0a09a42b4873080370f3400d82b480e7000c25983af25de0d7400e40238006014c259813f0282008c1d780e70175008e16d91bb006a03740864003896600d433b800302820afc0c2827d22de1c32001c053237619e4750828d0512082c0018053237612cc2b6801f021a01cc04a83dd0286037c0e480bd004501ce259801f075e014c09e807312ca03bc33b92ef039103be1d782c101de0a5c05e801a800712cc00141498b7e080a0a2c14502b60c3ca504145863a08d411e830f22bd03860c180e0826709ec171412fa20244241188f44825b11c41558bd28257041c0a441299de63f441188fd2807700ec204411f8b1a0cc207fc16309ba166407f8013238d047678b9075046241ea07fc59b081a11a207bc2491e1d031e0638f1081b341d40238f16818b08bc84140bfa39203648e3408183ee07ac425820e80fb08c479940798ce219bc126919d02a901be86d90e104623cba002c3c7052a0ebc91c856d22660014a87916905760b0c2f740618496055a02cc0f31ed5014e25884ad009500760e4801e801f0584256800f06da0072012d33d0cde0b9200ec01d004a003c029814700fe3c2a029c025003a003c09384a7028a0cdc07f4025801e02fa00ec1270172003e040802502c200bc0078053003a129c02c866f0cf201bc03c812b00c23c3410e8f3e80c3467499e82e51df63bd477882cf00c101e6037807d233a4cf417280791dbd01be097812d008e047c99e8f4e80b3014c02c812f008e085c7cd405980a6049c07b8059024201e40534059a33a129c0938059270e01cc08e80c502460b8c33b8019030a01ba091cf4305263ce202cc07500b103de07b811f024503de124821d01ed048e79a82931e75047e097804704963e6207bcf37025e3e6a063c2931e19029e77a82931df10206093802522c60584017800f00a602045a9805905b6048a040c161094e049c0129163002e00bc0078053010219ac33a80c70222)))) (q (q (ReplayFast.packedGroup 6 0x407a028c09104960142048cf2904923caa036c08100fa12fc19840238046048a02fc05f21ae011c795404b833a01c201fc0c7042e011c836403d842e03da014c08100fa133200bc017083600c200bc06f0052005c05780a3082a104c0b5809080773edc1498fba805300ec00b80af007a4eb401f80af085e045c33f8029289100fe0578081097e035c0d98494807b00ec00b80af006100ee33c929d20f5005e00b80ef00d201b404c80ed0061005e0778017034602d4052803f037e00ec01e9007200a4a741499008807b13c401e860b01e2142c0d386cd21dd00f601e850b20bd00f6830929d0cf2035201dc017016a00fc0df803b0a164a7408b403b808240b401f8ff3000203bc025803d01f2145c83585cb207a3dc412284d50212273c3b780d30f6a00ea07cc017014a05ea078d0ed21e6069c80340b58002014c05a404b8102000403e84bf0866114406b804b016903be040800101de10cc98340ef81e20004077801720bd03c610a800101de1b6483b40ef808601b422780b481db144c2fb808103f1039e073821d0526403a073d00d0492402a072c4bf01ad024606e84bf0366024200dc11f0035037e0b8801a81bb560400d40db8202006a02ac05500350366304801a8123024400d40ab8156006a06bcacb00350306060801a81ab063c00d405780ae006a068c1f30035033e2dd801a819b074400d40c983f6006a062c3050035030e4b0801a817b123c00d40b78992006a054d5a3003502863ed801a813f4fec00d409da132006a04bd41700350256946801a8117429400d408983d2006a040c581003501f62ae801a80f31c1400d40758b06006a039c70b003501be253801a80d7163c00d40658ac2006a031c55f0035017e10b82931e4d00862fc91bb068a0b92007c00f0041016e00d854d0726155c2a985450b1e014c08f405988be04c2028c21721b9012e0d99314805b00b437684fd2429008e10b804721fd007e002801f060612b401182711429008e69f89b0803f001400f83030e1626c41e4941709a6070200fc3030e16283c0ac86c1136207ec07981671f51007606980d117dd001600080530036129c385801d0032001407c8023003e012c05c805101ae1322028d3c505ca0dec13b92e68097000400d84a7003e03cc00c800501f2544a00fc01b0032007c002402381fa03ec60d400580a6006c253801d028e006403f85a90046006c25380190196001406b402380a6006c253801d028e006403f85a901ae4fec01180d31945008e2a887610e421d7c3a9807f019e3064655865d05aa27440ff818b0d6e329420d8961194d006601180190036000425384b88033006c38593eb00a6006c253801d028e000400c805b0106014402c804a8033006c1d790a5049e0d7400c4059894e000402982de80a30ebc00e801b0e160004029800500a2018c05c4023803a006c00080530196016405c805f0045018e21a801880bf0ebc38580e721490166065802300a3001400d84a70002014402d801927fe19d42b34005875e006c38581d700024b9c8b4866b0009006600d93fb094e00740a3800100b2006202dc9cb139a2704239808880b3284423c89ea80a3014c00d84a7003a051c041804b8e163c5a011c01b094e0004010c167141d007600d84a70002429428a8017003a008c010804b1d72016400d90a50a2a005c00e80210096129c000870b00460d7c06680530cea4e846ab82c5138a014434d8f4721d6096485b404b81f2032ca8940218036129c00e80010e16008c8528515002e0d7c029804b0cea355c16280d7019a2714028869b00423aa47f2404b8002006c253801d00461454029804b1d720166029801b094e1c2c8528515002e01ba028ca3701b6279a025d0a50a2a005c0178191020a06947954023803a032c00d90a50a2a005c1af80010e16129c0eb805305160ebc9f5804b07060fd409082bb26f2008c11489c5005e025c77982991fa1008e00d8515214a1c2c9f5835f003a032c1d7828b07060aec9bc81850cd6075c00081210096005c2538053003e01bc04a89c0803b006c8528515002e0d7c000870b094e014c00e8023009601bc4e2404b8cea030a011c01b0e16429428a8001094e03cc00b8eeb0036429428a80010e16129c079835f099209cc7b5801d1ece09644e2401d80360004253802f003a016400fc0fd01f61c2c9f58c1a803b006c852802f0a2a005c000870b094e075c029801d05160ebc9f5838307ea04847e881291de63d3414c8d6523963f5200ec01b005e000438584a701e63e5200dc001009500665188a0313e20bc451b4001803212cc000801f03de109c1124019896612ac1564015a376008a003c0d50007478c08e40018002018c00d4001803600640008053002a46ec00184b3095604fc0a08007003a473c98e8051264a017c338815100b643da028c141002a006409f801d263a006c25980030cee014202dd0f1045e43d2028c007027641a482d82652105006e00c801500a6006c09f814101e20076a6c81108037000425984ab028e014c00a91bb0006006c1d9801d0262473c01a81f519ee084200ec00300360ddc00c8295002a19bc2fd8eca8037000425984ab028e006414a8053002a46ec110800307ea04c4305867522d2526489480cb03fa007c1898d7b01da1d5c041877b04d5006600a8003003a) (ReplayFast.packedGroup 6 0x1e029801300de051c000800d005a001403a80c5038e01bc0298011001e14140cc92af000e471c04485a30011003e02d800500ea071c03780530026000404a83f90e2a0c6c2578137018214440a98070800f00440298005038e01bc03a80c50a0a066495791c70b46001c004c6fd003601b405f40078022014c0028199238e168c28281c700de016c005800700ea03140068013000202741c1801d00fa00a4072809700da02f402f8677010a0ac41e880090582553c147800e803b001404e838100a6471c0e3806f00b6002c8dd800700ea03140068013000254d401f80b90baa00ac12e83688023001c03780530022007400bc00500ea071c037805300fa01b406193e90aae005a00ec3ed082216742cc86bf0cfd00460298030800f001403a80c5001a004c037814700a6000433786750cf201ac2a1807d0022006406c80d50332065c2fb85cf039e1afc30c868f003e077c010809b000e046407a8283254207540999539003900862578006803f01d4035807d028e022400382df0166010414192a103aa097400ecd810dde05747f74019800a014c9a3933d01290046029801300de051c000802d001b001403780530002003450783c900e60f9c1bd84d3019203cc05080bb00ea004c0a3806b0a8601f4067808f003204dc0af8011017202ac14180e68033283c0a3959f00233b840ee81f0801b00141e4807307ce0dec0378001014202a405d801300a60034337934723b650c42578137259a0492006c005079201cc1f3837b09a601bc00080c90142014c00980f300ea071c0a3806b0a8601f4067800d00120774056400d895e02ac0af803080133ba468c824905263b9c0058ee4800b006400483c7000a01cc009806f028e014c00093eb25e24f1c07980b1016a007c1bd807f05ce1a0477540098012004400680590cf2014c0048011023a003600480110032014c01f805323760092004c01100de014c006800922a90036000801300a601bc8e780110032051c00e8021001a104c20a807d0b3600b40408057004e00d401c81791bea03cc05b8d8101d626fa016c27f009d00360088009809a0024006801300de066c038402180de014c009867923c6081c966809700950076000805300de473c008801d26aa4b3415f8d812a1e544c4ed401d8032014c008801300de473c0a383190512028c01e80911e21004600880130002014c05c80190cde02ba008c01900260004029868105b601bc0108043003a1054059804f0bb600dc034805500221b1c04940218032004c00080530d020b6c010804f0d821aec01640218032004c000805301721a0416d85bd005e02cc0068020805f014c0008013010202e416d85bd00d207e200cc05300320004009812a80330004090801300de051c0298019005e01fc6c88d8f1dda002c94e803a805f0064000812100de014c0098d911b1e002c7db80451e92359416f91cb005e0a647dd404580a6363c0378d9100163edc0008a0f08e23ef433b8fc48033014400c804500de000400280b1013e007a022c019008e0004090801300de014c7dc8045142a059450f806f00260122022cfb9003a092c776401d80520e3200cc0510196011c009806f028e014c000807f008a02e40218415037602c400e8019078a205a028c04700020484028801300de051c02980011e9205a4a3c957b0b360214036827f142901460008121002601bc0a3805300fe3d2416f8eec808f011c000812100de014c0098f491f723edc16f82311dd9011e000812100de0144000812100a6011402380e880a3283c0298fb708e2026433a8fbc803301bc00080510162283c00c82330b2a0bbc23c89e2808f004c0008053017201bc16f81210cea19e414082bf008e3d5c028c06f000202c40698189000a0382023c2bf00de3d347e88fd7025a40a2022c053002601bc0a3807f00020484776402f9a36347403780530016472c05340218102021a009c0530002004c010867504e20192010c27100de004c010832f24e200040278a15005e017a010c03100de004c0108043082a176c01b867e805b019c87c8293220900860008013005a0084027802f00a100b60098001142a008601086bb01490086360801380de014c00980210822073c009805300420fb48f1867e8043025c029800100f2008408189b10002033450c402180a6009c009808100fa04e400580dd0186005e0e782c90089004e00b8053002600fa00bc01300a6005a009c01300a619e4010929d01be03540c981b3036e17dc35f808b0102031494e80d50b9e1adc000868f011a00b2010c0530cf2047402980010cf219bc33a806f0026472c9a380211aca036c0de81c3045654541af8361057e2d4c02e401380fa12fc27280530102004c20081ec8027014c0408047018a004a023c0e5000203742c58058802703940ba807d097e13941588053010210bc8e380470026065403b806f111e491c1808502816f064475c402d805a424205ac06f016202da057c27b0d020b92023c0af042e011c74840af9a760a4c69a408d867e0d041d98d5280c301844ed400b865e02040468057001600248e386df0b32104426d80d0811b03fc8f44065811a01940e540a5814a3cf41248f40814b092c10b910480c701f40319370814746ec217828881333ee41178fba812306c412581af0356085c879900f1ace)) (q (ReplayFast.packedGroup 2 0x1ac011807d0026051c03f81c7239e002c03180332a920182001c05300de0014003807500f619e400c806b00fa000a004c00500ea0314029801300de051c003807f0002002403580cf00fa1ac404780e28013014c009806f028e001c03f808300f60004039867906d200244e38cf71385002614780150519) (q (ReplayFast.packedGroup 1 0x4c0a3807f00f6000c0068677001601648e7800f002e05a40198060801f000419d400b80a601bc002800700b6000c03d81c7001600fa006c07500f6) (ReplayFast.packedGroup 0 0xa002400080731a850006000805300de0014003800900b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32812 : (runProg 6 (evenMask 217) (s32812,get4 s32812 0) p32812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h44 h46 h60 h63 h64 h78 h80 h88 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R Z7227 u88 88),(R u1 Z3 1)⟩,⟨Z896,Z4828,Z896,Z896⟩,⟨Z1733,Z5489,Z1733,Z1733⟩,⟨(R u113 Z2614 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z160,(R (R Z4074 u27 27) u91 91),(R (R Z7477 u16 16) u80 80),Z160⟩,⟨Z1031,(R Z4983 u103 103),Z1031,Z1031⟩,⟨(R u104 Z1961 104),Z5633,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u49 Z2902 49),Z6510,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z315,Z4378,(R Z7765 u64 64),Z315⟩,⟨(R Z1223 u56 56),Z5237,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2215,Z5796,Z2215,Z2215⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6751,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4628 u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5354 u27 27) u91 91),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2409 109),Z6092,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,Z6954,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7367,(R u65 Z31 65)⟩,⟨Z936,Z4852,Z936,Z936⟩,⟨Z1789,(R (R Z5527 u27 27) u91 91),Z1789,Z1789⟩,⟨(R u113 Z2713 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z180,(R (R Z4208 u27 27) u91 91),(R Z7501 u88 88),Z180⟩,⟨Z1098,Z5007,Z1098,Z1098⟩,⟨(R Z2002 u40 40),(R (R Z5670 u27 27) u91 91),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,(R Z6566 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z350 u103 103),Z4442,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1330,Z5261,Z1330,Z1330⟩,⟨(R u44 Z2249 44),Z5964,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3335,Z6815,Z3335,Z3335⟩⟩,⟨⟨(R Z564 u91 91),Z4742,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u29 Z1505 29),(R Z5392 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),Z6132,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,Z7004,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R (R Z7418 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z989,Z4923,Z989,Z989⟩,⟨Z1828,(R Z5559 u103 103),Z1828,Z1828⟩,⟨Z2770,(R Z6404 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4266 u27 27) u91 91),Z7582,(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),Z5193,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2116 109),Z5708,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6662,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4495 u27 27) u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1357,Z5292,Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,Z6872,Z3393,Z3393⟩⟩,⟨⟨(R Z615 u108 108),Z4785,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2527 49),(R Z6188 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3651,(R (R Z7079 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4013,(R (R Z7438 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1005,Z4955,Z1005,Z1005⟩,⟨(R u45 Z1873 45),Z5599,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2817 120),(R Z6454 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z277,Z4328,(R (R Z7659 u64 64) u88 88),Z277⟩,⟨(R Z1195 u88 88),Z5212,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6714,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u14 Z472 14),Z4564,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1453,(R (R Z5328 u27 27) u91 91),Z1453,Z1453⟩,⟨(R u109 Z2358 109),Z6052,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3464,(R Z6916 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z768,Z4804,Z768,Z768⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5456 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2575,(R Z6246 u88 88),Z2575,Z2575⟩,⟨Z3726,Z7139,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3800,Z7242,(R u65 Z19 65)⟩,⟨Z920,Z4836,Z920,Z920⟩,⟨Z1737,Z5501,Z1737,Z1737⟩,⟨Z2626,(R (R Z6312 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z164,Z4088,(R (R (R Z7482 u16 16) u64 64) u80 80),Z164⟩,⟨(R Z1038 u88 88),(R (R Z4991 u27 27) u91 91),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1966 104),Z5645,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2927 113),Z6524,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z321,Z4386,(R Z7793 u64 64),Z321⟩,⟨(R Z1227 u56 56),Z5241,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2232,(R Z5817 u103 103),Z2232,Z2232⟩,⟨Z3306,(R (R (R Z6781 u16 16) u80 80) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z525,Z4666,Z525,Z525⟩,⟨(R u93 Z1493 93),(R (R Z5361 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z6102,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3540,Z6966,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨Z959,(R Z4860 u103 103),Z959,Z959⟩,⟨Z1811,(R Z5534 u103 103),Z1811,Z1811⟩,⟨Z2743,(R Z6356 u88 88),Z2743,Z2743⟩⟩,⟨⟨Z184,Z4216,(R (R Z7511 u64 64) u88 88),Z184⟩,⟨Z1111,Z5016,Z1111,Z1111⟩,⟨(R u104 Z2071 104),(R (R Z5675 u27 27) u91 91),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2990,Z6582,Z2990,Z2990⟩⟩,⟨⟨Z354,Z4462,Z354,Z354⟩,⟨Z1342,Z5268,Z1342,Z1342⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5976,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3352,(R Z6820 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z573,Z4768,Z573,Z573⟩,⟨(R u29 Z1509 29),Z5410,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2514 113),Z6148,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3618,(R Z7036 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z993,Z4930,Z993,Z993⟩,⟨(R u44 Z1838 44),Z5566,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2775 120),Z6414,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z244,(R Z4282 u103 103),(R Z7622 u64 64),Z244⟩,⟨Z1149,Z5197,Z1149,Z1149⟩,⟨Z2133,Z5715,Z2133,Z2133⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6672 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4515,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1424,Z5301,Z1424,Z1424⟩,⟨(R u109 Z2318 109),Z6024,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3417,(R (R Z6886 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4789,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),Z5436,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2531 49),Z6198,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3675,(R Z7083 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4022,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z1009,Z4960,Z1009,Z1009⟩,⟨(R Z1920 u103 103),Z5603,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2868 120),(R Z6470 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z289,Z4333,(R (R Z7684 u64 64) u88 88),Z289⟩,⟨(R Z1199 u88 88),Z5216,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2185 u108 108),(R Z5753 u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z6725,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z483,Z4583,Z483,Z483⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5332 u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R Z2381 u78 78),Z6060,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3489,(R (R Z6933 u16 16) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z774 u80 80),Z4813,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5462,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2586 49),Z6270,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3738,(R (R Z7188 u16 16) u80 80),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R Z7291 u64 64),(R u65 Z23 65)⟩,⟨Z924,(R (R (R Z4841 u27 27) u91 91) u103 103),Z924,Z924⟩,⟨Z1759,Z5515,Z1759,Z1759⟩,⟨(R u120 Z2660 120),(R (R Z6328 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z172,Z4114,(R (R (R Z7487 u16 16) u64 64) u80 80),Z172⟩,⟨(R u29 Z1044 29),(R (R Z4995 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1989,(R (R Z5656 u27 27) u91 91),Z1989,Z1989⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨Z331,Z4402,(R Z7841 u64 64),Z331⟩,⟨(R u93 Z1287 93),(R (R Z5248 u27 27) u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),(R Z5830 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R (R Z6787 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z543,Z4734,Z543,Z543⟩,⟨(R u93 Z1497 93),Z5368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R (R Z6112 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,(R Z6976 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R (R Z7406 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z969,(R Z4868 u103 103),Z969,Z969⟩,⟨Z1815,Z5540,Z1815,Z1815⟩,⟨(R Z2755 u56 56),Z6366,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z188,Z4231,Z7534,Z188⟩,⟨Z1119,(R Z5029 u103 103),Z1119,Z1119⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R (R Z5682 u27 27) u91 91) u103 103),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R Z2995 u124 124),Z6592,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4473 u27 27) u91 91),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1346,Z5278,Z1346,Z1346⟩,⟨(R u60 (R u44 Z2258 44) 60),(R Z5984 u88 88),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3372,Z6837,Z3372,Z3372⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4772 u27 27) u91 91),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1530 93),Z5421,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2518 113),Z6164,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,(R (R Z7069 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4003 u27 27) u91 91),(R (R (R Z7428 u16 16) u80 80) u88 88),Z88⟩,⟨Z997,Z4938,Z997,Z997⟩,⟨(R u104 Z1850 104),Z5579,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2785,Z6430,Z2785,Z2785⟩⟩,⟨⟨(R u14 Z261 14),Z4313,(R Z7638 u88 88),(R u14 Z261 14)⟩,⟨Z1158,Z5201,Z1158,Z1158⟩,⟨Z2146,Z5720,Z2146,Z2146⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6680,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4523 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1428 60),(R (R Z5315 u27 27) u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2322 109),Z6036,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,Z6892,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4793,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1627 u16 16),(R (R Z5444 u27 27) u91 91),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),Z6214,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3682,(R Z7108 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R (R Z7450 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1017,(R (R Z4967 u27 27) u91 91),Z1017,Z1017⟩,⟨Z1943,Z5610,Z1943,Z1943⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6478 u88 88),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z296,(R Z4340 u103 103),(R Z7696 u64 64),Z296⟩,⟨Z1204,Z5224,Z1204,Z1204⟩,⟨Z2189,Z5768,Z2189,Z2189⟩,⟨Z3197,Z6735,Z3197,Z3197⟩⟩,⟨⟨Z499,Z4595,Z499,Z499⟩,⟨(R u29 Z1473 29),Z5338,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6068,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3496,(R (R Z6937 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4817,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5474,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2590 49),Z6282,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3759,(R (R Z7192 u16 16) u80 80),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R (R Z7305 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z931,(R (R Z4847 u27 27) u91 91),Z931,Z931⟩,⟨Z1763,(R (R Z5523 u27 27) u91 91),Z1763,Z1763⟩,⟨(R Z2678 u124 124),(R (R Z6338 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z176,Z4196,Z7495,Z176⟩,⟨(R u93 Z1077 93),Z5003,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1998 u40 40),(R (R Z5663 u27 27) u91 91),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z2958 60),Z6554,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z343,(R (R Z4422 u27 27) u91 91),Z343,Z343⟩,⟨Z1321,(R (R Z5256 u27 27) u91 91),Z1321,Z1321⟩,⟨(R u44 Z2244 44),Z5956,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3325,Z6795,Z3325,Z3325⟩⟩,⟨⟨Z556,Z4738,Z556,Z556⟩,⟨(R u29 Z1501 29),Z5377,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R Z6122 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3564,Z6992,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨(R Z984 u91 91),(R Z4876 u103 103),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1821,Z5545,Z1821,Z1821⟩,⟨(R Z2760 u56 56),Z6384,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z192,Z4256,(R Z7567 u88 88),Z192⟩,⟨Z1140,Z5037,Z1140,Z1140⟩,⟨(R u45 Z2084 45),(R (R Z5691 u27 27) u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6654,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R (R Z4482 u27 27) u91 91) u103 103),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1353,(R Z5285 u103 103),Z1353,Z1353⟩,⟨(R u60 (R u44 Z2262 44) 60),Z5996,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3382,(R Z6847 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z605,(R Z4776 u103 103),Z605,Z605⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u49 Z2523 49),Z6178,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3642,(R (R Z7073 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z92 1)⟩,⟨Z1001,Z4946,Z1001,Z1001⟩,⟨(R u104 Z1857 104),(R (R (R Z5590 u27 27) u91 91) u103 103),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2804 63),Z6444,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u14 Z265 14),Z4319,(R Z7649 u88 88),(R u14 Z265 14)⟩,⟨Z1174,Z5208,Z1174,Z1174⟩,⟨Z2156,(R Z5727 u103 103),Z2156,Z2156⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6700 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨(R u60 Z1432 60),(R Z5319 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2326 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3456,(R (R Z6902 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4800,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5448 u27 27) u91 91),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2555 113),Z6224,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3703,(R (R Z7117 u64 64) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R (R Z7459 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1024,Z4973,Z1024,Z1024⟩,⟨(R (R Z1950 u40 40) u46 46),Z5619,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u120 (R u104 Z2883 104) 120),Z6494,(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨Z300,Z4362,Z7739,Z300⟩,⟨Z1212,Z5228,Z1212,Z1212⟩,⟨Z2204,(R Z5789 u103 103),Z2204,Z2204⟩,⟨Z3208,Z6742,Z3208,Z3208⟩⟩,⟨⟨(R Z506 u78 78),Z4602,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1485 93),Z5347,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z6084,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,(R (R Z6944 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4821,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3764,(R (R Z7198 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R (R Z7237 u64 64) u88 88),(R u1 Z4 1)⟩,⟨Z905,Z4829,Z905,Z905⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨(R u113 Z2615 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z161,Z4079,(R (R (R Z7478 u16 16) u64 64) u80 80),Z161⟩,⟨Z1035,Z4984,Z1035,Z1035⟩,⟨(R u104 Z1962 104),Z5636,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u49 Z2907 49),Z6512,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z317,Z4379,(R Z7768 u64 64),Z317⟩,⟨(R Z1224 u56 56),Z5238,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2229,Z5797,Z2229,Z2229⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6764 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z511 u78 78),Z4651,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1490 93),(R (R (R Z5355 u27 27) u91 91) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6094,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z6956,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7386,(R u65 Z32 65)⟩,⟨Z943,Z4854,Z943,Z943⟩,⟨Z1791,(R (R Z5530 u27 27) u91 91),Z1791,Z1791⟩,⟨(R u113 Z2719 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z181,Z4210,(R Z7503 u88 88),Z181⟩,⟨Z1102,Z5010,Z1102,Z1102⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R (R Z5672 u27 27) u91 91) u103 103),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2979,(R Z6568 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z351 u103 103),Z4448,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1333,Z5262,Z1333,Z1333⟩,⟨(R u60 (R u44 Z2250 44) 60),(R (R Z5970 u16 16) u80 80),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3337,(R Z6817 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z565,(R Z4743 u103 103),Z565,Z565⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5401,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2511 113),Z6134,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3614,(R Z7008 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R (R Z7419 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z990,(R (R Z4925 u27 27) u91 91),Z990,Z990⟩,⟨(R u44 Z1832 44),(R Z5560 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2771 120),Z6408,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4270,(R Z7587 u64 64),(R u65 Z227 65)⟩,⟨Z1146,Z5194,Z1146,Z1146⟩,⟨(R u109 Z2121 109),(R Z5709 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6664,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4496 u27 27) u91 91),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1358,Z5293,Z1358,Z1358⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z6873 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4786,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5433,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2528 49),Z6192,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3661,(R (R Z7080 u16 16) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4016,(R (R Z7439 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1006,Z4957,Z1006,Z1006⟩,⟨Z1894,(R Z5600 u103 103),Z1894,Z1894⟩,⟨(R u120 Z2820 120),(R Z6456 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z283,Z4329,(R Z7675 u88 88),Z283⟩,⟨(R Z1196 u88 88),Z5213,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2182,Z5738,Z2182,Z2182⟩,⟨Z3158,(R (R Z6716 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z475,Z4568,Z475,Z475⟩,⟨Z1456,Z5329,Z1456,Z1456⟩,⟨(R u109 Z2360 109),(R Z6054 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,(R Z6920 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z771 u80 80),(R Z4805 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1654 u88 88),Z5457,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2576 49),Z6254,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3733,(R Z7169 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,Z7248,(R u65 Z20 65)⟩,⟨Z921,(R (R Z4838 u27 27) u91 91),Z921,Z921⟩,⟨Z1749,(R (R Z5509 u27 27) u91 91),Z1749,Z1749⟩,⟨Z2628,(R (R Z6314 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z165,(R Z4092 u103 103),(R (R Z7484 u16 16) u80 80),Z165⟩,⟨Z1039,(R (R Z4992 u27 27) u91 91),Z1039,Z1039⟩,⟨Z1968,(R (R Z5653 u27 27) u91 91),Z1968,Z1968⟩,⟨(R u113 Z2928 113),Z6528,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z323,Z4388,Z7794,Z323⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨Z2235,(R Z5821 u103 103),Z2235,Z2235⟩,⟨(R u120 Z3310 120),(R (R Z6782 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z536 u27 27),Z4687,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1494 93),(R Z5365 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u104 Z2469 104),Z6106,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3543,(R Z6970 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R (R Z7400 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z960 u27 27),Z4861,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1812 u103 103),Z5535,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2751,Z6358,Z2751,Z2751⟩⟩,⟨⟨Z185,Z4220,Z7516,Z185⟩,⟨Z1114,(R Z5021 u103 103),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z5678 u27 27) u91 91),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z2991,Z6584,Z2991,Z2991⟩⟩,⟨⟨Z356,(R (R Z4470 u27 27) u91 91),Z356,Z356⟩,⟨Z1343,(R Z5269 u103 103),Z1343,Z1343⟩,⟨(R u44 Z2255 44),Z5978,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3353,(R Z6823 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u44 Z574 44),Z4769,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5418,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2515 113),Z6150,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3619,(R (R Z7038 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z69 65)⟩,⟨Z994,Z4931,Z994,Z994⟩,⟨(R u104 Z1845 104),Z5567,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2776 120),Z6416,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z247,Z4286,(R Z7629 u64 64),Z247⟩,⟨Z1152,Z5198,Z1152,Z1152⟩,⟨Z2136,(R Z5717 u103 103),Z2136,Z2136⟩,⟨(R u60 Z3056 60),Z6674,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4518,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1425,Z5305,Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R Z6028 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3420,Z6887,Z3420,Z3420⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4790,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5437,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2532 49),Z6200,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3677,(R Z7095 u88 88),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4024,(R (R Z7444 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1013,Z4961,Z1013,Z1013⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z6472 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z292,Z4334,(R (R Z7686 u64 64) u88 88),Z292⟩,⟨Z1200,Z5217,Z1200,Z1200⟩,⟨(R Z2186 u108 108),Z5755,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6730 u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z488,Z4584,Z488,Z488⟩,⟨(R (R Z1463 u91 91) u124 124),Z5333,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨Z2382,Z6062,Z2382,Z2382⟩,⟨Z3491,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z776,(R (R Z4814 u27 27) u91 91),Z776,Z776⟩,⟨(R (R Z1658 u80 80) u88 88),Z5464,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6272,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3741,(R (R Z7189 u16 16) u80 80),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z926,(R (R Z4842 u27 27) u91 91),Z926,Z926⟩,⟨Z1760,Z5516,Z1760,Z1760⟩,⟨(R u120 Z2661 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z173,Z4116,(R (R (R Z7488 u16 16) u64 64) u80 80),Z173⟩,⟨Z1065,(R (R Z4996 u27 27) u91 91),Z1065,Z1065⟩,⟨Z1993,(R (R Z5657 u27 27) u91 91),Z1993,Z1993⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨Z332,Z4404,(R Z7842 u64 64),Z332⟩,⟨(R Z1304 u91 91),(R (R Z5249 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2239 u108 108),Z5845,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3319,(R (R Z6790 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z545,Z4735,Z545,Z545⟩,⟨(R u93 Z1498 93),(R Z5374 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2491 49),Z6114,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3550,(R Z6979 u88 88),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R (R Z7408 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z972,Z4869,Z972,Z972⟩,⟨(R Z1817 u103 103),Z5542,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2756 u56 56),Z6368,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z189,Z4232,Z7554,Z189⟩,⟨Z1127,(R Z5030 u103 103),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R (R Z5685 u27 27) u91 91) u103 103),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R Z2996 u124 124),Z6594,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4475 u27 27) u91 91),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1347,Z5279,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5988,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3373,(R Z6838 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z593,Z4773,Z593,Z593⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),(R Z6166 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3635,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4004 u27 27) u91 91),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨Z998,(R (R Z4940 u27 27) u91 91),Z998,Z998⟩,⟨(R u104 Z1851 104),(R (R Z5587 u27 27) u91 91),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2787,Z6432,Z2787,Z2787⟩⟩,⟨⟨(R u14 Z262 14),Z4314,(R Z7640 u88 88),(R u14 Z262 14)⟩,⟨Z1167,Z5202,Z1167,Z1167⟩,⟨(R u44 Z2150 44),Z5723,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6688 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4526,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),Z5316,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),Z6038,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,Z6895,Z3452,Z3452⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4794,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1628 u64 64),(R (R Z5445 u27 27) u91 91),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2552 113),Z6216,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3684,(R Z7109 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R (R Z7451 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1018,Z4969,Z1018,Z1018⟩,⟨(R (R Z1945 u40 40) u46 46),Z5615,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u120 Z2877 120),(R Z6480 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4342,Z7699,(R Z297 u78 78)⟩,⟨Z1206,Z5225,Z1206,Z1206⟩,⟨(R u44 Z2197 44),Z5769,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3205,(R Z6736 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z500,Z4596,Z500,Z500⟩,⟨(R u29 Z1474 29),(R (R Z5340 u27 27) u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z6078,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R (R Z6940 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4818 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5475,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2591 49),Z6284,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3761,(R (R Z7193 u16 16) u80 80),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z28 65)⟩,⟨Z932,Z4849,Z932,Z932⟩,⟨Z1765,(R (R (R Z5524 u27 27) u91 91) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2682 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z177,Z4198,Z7497,Z177⟩,⟨(R u93 Z1082 93),(R Z5004 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1999 u40 40),(R (R (R Z5664 u27 27) u91 91) u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 Z2959 60),Z6556,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z347,Z4426,Z347,Z347⟩,⟨Z1322,Z5258,Z1322,Z1322⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5958,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3327,Z6803,Z3327,Z3327⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4739 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1502 29),Z5385,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R Z6124 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z6995,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R (R Z7412 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z985,(R Z4881 u103 103),Z985,Z985⟩,⟨Z1822,Z5549,Z1822,Z1822⟩,⟨(R u120 Z2762 120),Z6386,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z193,Z4258,(R Z7572 u88 88),Z193⟩,⟨(R Z1142 u88 88),Z5040,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z2089 45),(R (R Z5693 u27 27) u91 91),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6656,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z380,(R (R Z4490 u27 27) u91 91),Z380,Z380⟩,⟨Z1354,(R Z5286 u103 103),Z1354,Z1354⟩,⟨(R u44 Z2264 44),Z6006,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3384,Z6850,Z3384,Z3384⟩⟩,⟨⟨(R Z612 u80 80),Z4777,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6182,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3644,(R (R Z7076 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4010,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z1002,Z4947,Z1002,Z1002⟩,⟨Z1860,(R (R Z5591 u27 27) u91 91),Z1860,Z1860⟩,⟨(R u63 Z2805 63),(R Z6448 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4322 u27 27) u91 91),(R (R Z7651 u64 64) u88 88),(R u14 Z267 14)⟩,⟨Z1192,Z5209,Z1192,Z1192⟩,⟨Z2170,(R Z5730 u103 103),Z2170,Z2170⟩,⟨(R (R u60 Z3074 60) u64 64),Z6704,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4559 u103 103),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u60 Z1433 60),Z5321,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2328 109),Z6046,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,Z6903,Z3458,Z3458⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4801 u27 27) u91 91),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5449 u27 27) u91 91),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6234 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3704,(R Z7127 u64 64),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z141,Z4065,(R (R (R Z7460 u16 16) u64 64) u80 80),Z141⟩,⟨Z1025,Z4974,Z1025,Z1025⟩,⟨(R u104 Z1954 104),Z5620,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6496,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z308,Z4364,(R Z7740 u64 64),Z308⟩,⟨Z1213,Z5229,Z1213,Z1213⟩,⟨Z2205,(R Z5790 u103 103),Z2205,Z2205⟩,⟨Z3209,Z6744,Z3209,Z3209⟩⟩,⟨⟨(R Z507 u78 78),Z4614,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1486 93),Z5350,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6086,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3512,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4824,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2605 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3765,(R (R Z7199 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3795,Z7238,(R u1 Z11 1)⟩,⟨Z906,(R Z4830 u103 103),Z906,Z906⟩,⟨Z1735,Z5494,Z1735,Z1735⟩,⟨(R u113 Z2616 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z162,Z4084,(R (R Z7480 u16 16) u80 80),Z162⟩,⟨(R Z1036 u88 88),Z4985,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1963 104),Z5638,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u49 Z2908 49),Z6518,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z318,Z4383,Z7785,Z318⟩,⟨(R Z1225 u56 56),(R Z5239 u103 103),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2230,Z5802,Z2230,Z2230⟩,⟨(R u120 Z3304 120),(R (R Z6779 u16 16) u80 80),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z512,Z4652,Z512,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5357 u27 27) u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z6096,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3533,(R Z6958 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7395,(R u65 Z34 65)⟩,⟨(R Z957 u27 27),Z4857,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1799,Z5532,Z1799,Z1799⟩,⟨Z2731,Z6350,Z2731,Z2731⟩⟩,⟨⟨Z182,Z4211,(R Z7506 u88 88),Z182⟩,⟨Z1107,(R Z5013 u103 103),Z1107,Z1107⟩,⟨(R u104 Z2069 104),(R (R Z5673 u27 27) u91 91),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2982,Z6578,Z2982,Z2982⟩⟩,⟨⟨(R Z352 u103 103),Z4450,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨(R u44 Z2251 44),(R (R Z5972 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3339,(R Z6818 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z567,Z4744,Z567,Z567⟩,⟨(R u29 Z1507 29),Z5403,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2512 113),Z6136,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3615,(R Z7026 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3982,(R (R Z7420 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z991,Z4927,Z991,Z991⟩,⟨(R u44 Z1833 44),(R Z5561 u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 Z2773 120),Z6410,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4278,Z7594,(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),Z5195,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2122 109),Z5710,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3051 u91 91) u127 127),Z6666,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z406,(R (R Z4506 u27 27) u91 91),Z406,Z406⟩,⟨Z1359,Z5296,Z1359,Z1359⟩,⟨(R u109 Z2316 109),Z6016,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3397,(R Z6880 u64 64),Z3397,Z3397⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4787 u27 27) u91 91),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5434,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2529 49),Z6194,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3671,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4018 u103 103),(R (R Z7441 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1007,(R Z4958 u103 103),Z1007,Z1007⟩,⟨(R u109 Z1905 109),Z5601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6458 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z285,Z4331,(R (R Z7677 u64 64) u88 88),Z285⟩,⟨(R Z1197 u88 88),(R Z5214 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2183 u108 108),Z5741,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z6721,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4572,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1460 u91 91),Z5330,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2361 109),(R Z6056 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,(R Z6931 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z772 u80 80),Z4806,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1655 u80 80),Z5458,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z6258,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3735,(R Z7171 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,Z7251,(R u65 Z21 65)⟩,⟨Z922,(R (R Z4839 u27 27) u91 91),Z922,Z922⟩,⟨Z1755,Z5510,Z1755,Z1755⟩,⟨(R u60 Z2648 60),(R (R Z6316 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z166,Z4094,(R (R (R Z7485 u16 16) u64 64) u80 80),Z166⟩,⟨(R Z1040 u88 88),(R (R Z4993 u27 27) u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1969,(R (R Z5654 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u113 Z2933 113),Z6534,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z328,Z4398,(R Z7795 u64 64),Z328⟩,⟨(R Z1278 u27 27),Z5245,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2236 u108 108),(R Z5823 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z6783 u16 16) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z539,Z4688,Z539,Z539⟩,⟨(R u93 Z1495 93),Z5366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u104 Z2475 104),Z6108,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3545,(R Z6971 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R (R Z7402 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z962 u27 27),Z4862,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1813 u103 103),Z5536,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2752,Z6362,Z2752,Z2752⟩⟩,⟨⟨Z186,(R Z4224 u103 103),Z7520,Z186⟩,⟨Z1116,Z5023,Z1116,Z1116⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R (R Z5680 u27 27) u91 91) u103 103),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z2993 u124 124),Z6586,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z359,(R (R Z4471 u27 27) u91 91),Z359,Z359⟩,⟨Z1344,Z5270,Z1344,Z1344⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5980,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3357,(R Z6826 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z579,Z4770,Z579,Z579⟩,⟨(R u93 Z1527 93),(R (R Z5419 u27 27) u91 91),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z6154,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,(R Z7052 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z70 65)⟩,⟨Z995,Z4932,Z995,Z995⟩,⟨Z1847,Z5572,Z1847,Z1847⟩,⟨Z2778,Z6426,Z2778,Z2778⟩⟩,⟨⟨(R u14 Z249 14),Z4294,(R Z7633 u88 88),(R u14 Z249 14)⟩,⟨Z1154,Z5199,Z1154,Z1154⟩,⟨Z2144,Z5718,Z2144,Z2144⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6676,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4519,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u60 Z1426 60),Z5313,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),Z6030,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3424,(R Z6889 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4791 u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5441,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2549 113),Z6210,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3679,Z7101,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R (R Z7447 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1014,Z4964,Z1014,Z1014⟩,⟨Z1930,Z5608,Z1930,Z1930⟩,⟨(R u120 Z2871 120),(R Z6474 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4336,Z7688,(R Z294 u78 78)⟩,⟨Z1202,Z5220,Z1202,Z1202⟩,⟨Z2187,(R Z5762 u103 103),Z2187,Z2187⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6733 u16 16) u80 80),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z489,(R Z4589 u103 103),Z489,Z489⟩,⟨(R (R Z1464 u91 91) u124 124),Z5334,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2383 45),Z6064,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3493,(R (R Z6935 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4815,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2588 49),Z6278,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3756,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R (R Z7298 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z927,(R (R Z4843 u27 27) u91 91),Z927,Z927⟩,⟨Z1761,(R (R Z5521 u27 27) u91 91),Z1761,Z1761⟩,⟨(R u120 Z2667 120),(R (R Z6334 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z174,Z4190,(R Z7489 u88 88),Z174⟩,⟨(R u93 Z1070 93),(R (R Z4997 u27 27) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1994,(R (R Z5658 u27 27) u91 91),Z1994,Z1994⟩,⟨(R u60 Z2947 60),Z6550,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z334,Z4414,(R Z7852 u64 64),Z334⟩,⟨Z1307,(R (R Z5252 u27 27) u91 91),Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z5855,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3320,(R (R Z6791 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z547,Z4736,Z547,Z547⟩,⟨(R u93 Z1499 93),Z5375,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2498 49),Z6118,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3551,(R (R Z6981 u64 64) u88 88),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R (R Z7409 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z981,Z4871,Z981,Z981⟩,⟨Z1818,(R Z5543 u103 103),Z1818,Z1818⟩,⟨(R Z2757 u56 56),Z6378,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z190,Z4246,(R Z7556 u64 64),Z190⟩,⟨Z1128,(R Z5034 u103 103),Z1128,Z1128⟩,⟨(R u104 (R Z2078 u103 103) 104),(R (R Z5687 u27 27) u91 91),(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R Z2998 u124 124),Z6596,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4476 u27 27) u91 91),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1348,Z5280,Z1348,Z1348⟩,⟨(R u44 Z2260 44),Z5990,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3375,Z6839,Z3375,Z3375⟩⟩,⟨⟨Z594,Z4774,Z594,Z594⟩,⟨(R u93 Z1533 93),(R Z5423 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z6170,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3639,(R (R Z7071 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4005,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z90 1)⟩,⟨Z999,Z4942,Z999,Z999⟩,⟨Z1854,(R (R Z5588 u27 27) u91 91),Z1854,Z1854⟩,⟨(R u63 Z2801 63),Z6434,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z263,Z4316,(R (R Z7642 u64 64) u88 88),Z263⟩,⟨Z1169,Z5203,Z1169,Z1169⟩,⟨(R u44 Z2151 44),(R Z5725 u103 103),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u60 Z3067 60),Z6692,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1430,Z5317,Z1430,Z1430⟩,⟨(R u109 Z2324 109),Z6040,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z6896,Z3454,Z3454⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4797,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5446 u27 27) u91 91) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),Z6218,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3688,(R Z7112 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨Z1019,(R Z4971 u103 103),Z1019,Z1019⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5617 u103 103),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6484 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4347,(R Z7704 u64 64),(R Z298 u78 78)⟩,⟨Z1207,Z5226,Z1207,Z1207⟩,⟨(R u44 Z2198 44),Z5772,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3206,Z6738,Z3206,Z3206⟩⟩,⟨⟨Z501,Z4599,Z501,Z501⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5342,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2393 45),Z6080,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3500,(R (R Z6941 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4819,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5476,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2602 113),Z6286,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3762,(R (R Z7196 u16 16) u80 80),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R (R Z7342 u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z933,Z4850,Z933,Z933⟩,⟨Z1770,(R (R Z5525 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u49 Z2688 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z178,Z4202,Z7498,Z178⟩,⟨(R u93 Z1083 93),Z5005,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2000 u40 40),(R (R Z5666 u27 27) u91 91),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u60 Z2962 60),Z6560,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4430,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1323,Z5259,Z1323,Z1323⟩,⟨(R u44 Z2247 44),Z5960,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3328,(R Z6805 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z560,Z4740,Z560,Z560⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5388,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2508 113),Z6128,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,Z6996,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R (R Z7414 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z986 u91 91),Z4887,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u44 Z1826 44),Z5553,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2764 120),Z6394,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4262,(R Z7575 u88 88),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),Z5042,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2107,(R (R Z5696 u27 27) u91 91),Z2107,Z2107⟩,⟨(R (R Z3046 u124 124) u127 127),Z6658,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4492 u27 27) u91 91),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1355,(R Z5287 u103 103),Z1355,Z1355⟩,⟨(R u45 Z2303 45),Z6008,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3385,Z6854,Z3385,Z3385⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4782,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),Z5429,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z6184,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,(R (R Z7077 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4011,(R (R Z7434 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1003,Z4952,Z1003,Z1003⟩,⟨(R u104 Z1863 104),(R (R Z5592 u27 27) u91 91),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2807 63),(R Z6450 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z270,Z4325,(R Z7654 u88 88),Z270⟩,⟨Z1193,(R (R Z5210 u27 27) u91 91),Z1193,Z1193⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4560 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1450,Z5322,Z1450,Z1450⟩,⟨(R u109 Z2356 109),Z6048,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3460,(R Z6905 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4802,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1639,(R (R Z5452 u27 27) u91 91),Z1639,Z1639⟩,⟨(R u113 Z2557 113),Z6238,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3706,Z7128,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z158,Z4066,(R (R Z7475 u16 16) u80 80),Z158⟩,⟨Z1029,Z4977,Z1029,Z1029⟩,⟨Z1957,(R Z5626 u103 103),Z1957,Z1957⟩,⟨Z2893,Z6498,Z2893,Z2893⟩⟩,⟨⟨Z309,Z4370,Z7757,Z309⟩,⟨Z1215,Z5230,Z1215,Z1215⟩,⟨Z2207,(R Z5791 u103 103),Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6749 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4621 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1487 93),(R (R Z5352 u27 27) u91 91),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2397 45),Z6088,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3525,Z6949,Z3525,Z3525⟩⟩,⟨⟨Z883,(R (R Z4826 u27 27) u91 91),Z883,Z883⟩,⟨Z1712,(R Z5483 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2612 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3771,(R (R Z7200 u16 16) u80 80),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,Z7239,(R u1 Z18 1)⟩,⟨Z907,Z4831,Z907,Z907⟩,⟨Z1736,Z5497,Z1736,Z1736⟩,⟨(R u113 Z2617 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z163,Z4086,(R (R Z7481 u16 16) u80 80),Z163⟩,⟨(R Z1037 u88 88),Z4986,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1965 104),Z5641,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2921 113),Z6520,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4384,(R Z7786 u64 64),Z320⟩,⟨(R Z1226 u56 56),Z5240,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2231,Z5805,Z2231,Z2231⟩,⟨(R u120 Z3305 120),(R (R Z6780 u16 16) u80 80),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z519,Z4656,Z519,Z519⟩,⟨(R u93 Z1492 93),(R (R Z5358 u27 27) u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z6098 u64 64),Z2435,Z2435⟩,⟨Z3536,Z6962,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z35,Z3868,(R (R Z7398 u16 16) u80 80),Z35⟩,⟨(R Z958 u27 27),Z4859,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1800,Z5533,Z1800,Z1800⟩,⟨Z2734,(R Z6354 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z183,Z4215,(R Z7509 u88 88),Z183⟩,⟨Z1108,Z5015,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5674 u27 27) u91 91),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2989,Z6580,Z2989,Z2989⟩⟩,⟨⟨Z353,Z4452,Z353,Z353⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨(R u60 (R u44 Z2252 44) 60),Z5974,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3351,(R Z6819 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z569 44),Z4745,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5406,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3617,(R Z7030 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3986,(R (R Z7421 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z992,(R Z4929 u103 103),Z992,Z992⟩,⟨Z1834,(R Z5564 u103 103),Z1834,Z1834⟩,⟨(R u120 Z2774 120),Z6412,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4281 u103 103),Z7620,(R u65 Z233 65)⟩,⟨Z1148,(R (R Z5196 u27 27) u91 91),Z1148,Z1148⟩,⟨(R u109 Z2128 109),Z5711,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3054 60),Z6668,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4508 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z5298,Z1413,Z1413⟩,⟨(R u109 Z2317 109),Z6020,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3413,(R Z6882 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4788,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),(R Z5435 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),Z6196,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3672,Z7082,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4020 u103 103),(R (R Z7442 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1008,Z4959,Z1008,Z1008⟩,⟨(R u109 Z1906 109),Z5602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2867 120),(R Z6460 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z286,Z4332,(R Z7678 u88 88),Z286⟩,⟨(R Z1198 u88 88),Z5215,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2184 u108 108),Z5745,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3180 u61 61) u64 64),Z6722,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u14 Z478 14),Z4582,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5331,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2363 109),Z6058,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R (R Z6932 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z773 u80 80),Z4811,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5459,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),Z6260,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3737,(R (R Z7173 u16 16) u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,Z7259,(R u65 Z22 65)⟩,⟨Z923,(R (R Z4840 u27 27) u91 91),Z923,Z923⟩,⟨Z1756,Z5514,Z1756,Z1756⟩,⟨(R Z2651 u56 56),(R (R Z6326 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z167,Z4096,(R (R Z7486 u16 16) u80 80),Z167⟩,⟨(R Z1041 u88 88),(R (R (R Z4994 u27 27) u91 91) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1975,(R (R (R Z5655 u27 27) u91 91) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2934 113),Z6536,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z329,Z4399,(R Z7796 u64 64),Z329⟩,⟨(R u93 Z1286 93),(R (R Z5247 u27 27) u91 91),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),(R Z5826 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3317,(R (R Z6784 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z542,Z4702,Z542,Z542⟩,⟨(R u93 Z1496 93),Z5367,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z6110 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3546,(R Z6973 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R (R Z7405 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z968,Z4866,Z968,Z968⟩,⟨(R Z1814 u103 103),Z5537,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2754,Z6364,Z2754,Z2754⟩⟩,⟨⟨Z187,Z4226,Z7528,Z187⟩,⟨Z1117,Z5024,Z1117,Z1117⟩,⟨(R u104 Z2074 104),(R (R (R Z5681 u27 27) u91 91) u103 103),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2994 u124 124),Z6588,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z365,(R (R Z4472 u27 27) u91 91),Z365,Z365⟩,⟨Z1345,(R Z5277 u103 103),Z1345,Z1345⟩,⟨(R u44 Z2257 44),(R Z5982 u88 88),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3359,(R (R Z6828 u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z580 44),Z4771,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1528 93),Z5420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,(R (R Z7068 u16 16) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z71 65)⟩,⟨Z996,Z4935,Z996,Z996⟩,⟨Z1848,Z5575,Z1848,Z1848⟩,⟨Z2780,Z6428,Z2780,Z2780⟩⟩,⟨⟨(R u14 Z256 14),Z4306,(R Z7637 u88 88),(R u14 Z256 14)⟩,⟨Z1155,(R Z5200 u103 103),Z1155,Z1155⟩,⟨Z2145,Z5719,Z2145,Z2145⟩,⟨(R u60 Z3061 60),Z6678,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4522 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,Z5314,Z1427,Z1427⟩,⟨(R u109 Z2321 109),Z6034,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3427,Z6891,Z3427,Z3427⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4792,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨Z1606,(R (R Z5443 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z6212,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3680,(R Z7106 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4032,(R (R Z7449 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1015,Z4966,Z1015,Z1015⟩,⟨Z1931,(R Z5609 u103 103),Z1931,Z1931⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6476 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4338 u103 103),Z7695,(R Z295 u78 78)⟩,⟨Z1203,(R (R Z5223 u27 27) u91 91),Z1203,Z1203⟩,⟨(R Z2188 u108 108),(R Z5766 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3195,Z6734,Z3195,Z3195⟩⟩,⟨⟨Z495,Z4594,Z495,Z495⟩,⟨(R u29 Z1468 29),Z5335,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),Z6066,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3495,(R (R Z6936 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4816,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2589 49),Z6280,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3758,(R (R Z7191 u16 16) u80 80),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R (R Z7301 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z930,(R (R Z4844 u27 27) u91 91),Z930,Z930⟩,⟨Z1762,(R (R Z5522 u27 27) u91 91),Z1762,Z1762⟩,⟨(R u120 Z2673 120),(R (R Z6336 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z175,Z4194,Z7490,Z175⟩,⟨(R u93 Z1076 93),(R (R Z5000 u27 27) u91 91),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,(R (R Z5661 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u60 Z2957 60),Z6552,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z340,Z4416,Z340,Z340⟩,⟨Z1310,(R (R Z5253 u27 27) u91 91),Z1310,Z1310⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨Z3323,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z551,Z4737,Z551,Z551⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6120,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3559,Z6990,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z983 u91 91),Z4874,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u44 Z1820 44),Z5544,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2758 u56 56),Z6382,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z191,Z4254,(R Z7565 u64 64),Z191⟩,⟨Z1139,Z5036,Z1139,Z1139⟩,⟨Z2083,(R (R Z5688 u27 27) u91 91),Z2083,Z2083⟩,⟨Z2999,(R Z6600 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4479 u27 27) u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1349,Z5283,Z1349,Z1349⟩,⟨(R u60 (R u44 Z2261 44) 60),Z5992,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3378,Z6842,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4775,Z599,Z599⟩,⟨(R u93 Z1535 93),Z5424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,(R (R Z6174 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3641,(R (R Z7072 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z91 1)⟩,⟨Z1000,(R Z4944 u103 103),Z1000,Z1000⟩,⟨(R u104 Z1856 104),(R (R Z5589 u27 27) u91 91),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2802 63),Z6440,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u14 Z264 14),Z4318,(R Z7646 u88 88),(R u14 Z264 14)⟩,⟨Z1172,Z5206,Z1172,Z1172⟩,⟨(R u44 Z2152 44),(R Z5726 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6696,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z455,Z4546,Z455,Z455⟩,⟨(R u60 Z1431 60),Z5318,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2325 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,(R Z6900 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z724,Z4799,Z724,Z724⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5447 u27 27) u91 91),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2554 113),Z6220,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3697,(R Z7113 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R (R Z7455 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨(R (R Z1948 u40 40) u46 46),Z5618,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z6492 u64 64) u88 88),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4350,(R Z7722 u64 64),(R Z299 u78 78)⟩,⟨Z1209,(R Z5227 u103 103),Z1209,Z1209⟩,⟨(R u44 Z2199 44),Z5774,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3207,Z6739,Z3207,Z3207⟩⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨(R u93 Z1484 93),Z5345,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6082,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3501,(R (R Z6943 u16 16) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4820,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5479,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2603 113),Z6288,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3763,(R (R Z7197 u16 16) u80 80),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3854,Z7364,(R u65 Z30 65)⟩,⟨Z934,(R Z4851 u103 103),Z934,Z934⟩,⟨Z1788,(R (R Z5526 u27 27) u91 91),Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z179,(R (R Z4206 u27 27) u91 91),(R Z7500 u64 64),Z179⟩,⟨Z1095,Z5006,Z1095,Z1095⟩,⟨(R Z2001 u40 40),(R (R Z5667 u27 27) u91 91),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2971,Z6564,Z2971,Z2971⟩⟩,⟨⟨(R Z349 u103 103),Z4434,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1327,(R Z5260 u103 103),Z1327,Z1327⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5962,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3333,Z6812,Z3333,Z3333⟩⟩,⟨⟨(R Z562 u91 91),Z4741,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1504 29),(R Z5391 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2509 113),Z6130,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,(R Z7000 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R (R Z7417 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z988 u91 91),Z4921,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u44 Z1827 44),Z5554,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2768,(R Z6402 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4265 u27 27) u91 91),(R (R Z7577 u64 64) u88 88),(R u1 Z201 1)⟩,⟨(R Z1144 u88 88),Z5045,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z5700 u27 27) u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6660,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4493 u27 27) u91 91),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1356,(R Z5290 u103 103),Z1356,Z1356⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6010,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3392,(R Z6855 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4784,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5431 u27 27) u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2526 49),(R Z6186 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3649,(R (R Z7078 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4012,(R (R Z7435 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1004,(R (R Z4954 u27 27) u91 91),Z1004,Z1004⟩,⟨(R Z1868 u108 108),(R (R Z5593 u27 27) u91 91),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2810 u56 56),(R Z6452 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z276,Z4326,(R Z7655 u88 88),Z276⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨Z2179,Z5733,Z2179,Z2179⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6713,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z471 14),Z4561,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1451,Z5327,Z1451,Z1451⟩,⟨(R u109 Z2357 109),Z6050,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3462,Z6908,Z3462,Z3462⟩⟩,⟨⟨Z767,Z4803,Z767,Z767⟩,⟨Z1645,Z5455,Z1645,Z1645⟩,⟨(R u113 Z2558 113),Z6242,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3719,Z7131,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z159,Z4070,(R (R Z7476 u16 16) u80 80),Z159⟩,⟨Z1030,(R (R Z4979 u27 27) u91 91),Z1030,Z1030⟩,⟨Z1960,(R Z5627 u103 103),Z1960,Z1960⟩,⟨(R u49 Z2895 49),Z6500,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z310,(R (R Z4374 u27 27) u91 91),(R Z7758 u64 64),Z310⟩,⟨Z1218,Z5233,Z1218,Z1218⟩,⟨Z2209,(R Z5794 u103 103),Z2209,Z2209⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6750,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z509,(R Z4627 u103 103),Z509,Z509⟩,⟨(R u93 Z1488 93),(R (R Z5353 u27 27) u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6090,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3527,Z6950,Z3527,Z3527⟩⟩,⟨⟨Z894,Z4827,Z894,Z894⟩,⟨Z1723,(R Z5486 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2613 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3773,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3773,Z3773⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32812 ok32812)
