import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s26835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900827138058944536) (lf 57349) (lf 57349)) (node (lf 352291) (lf 8264898036627138740254) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 15973179502) (lf 1728707) (lf 1728707)) (node (lf 7584194605) (lf 17181098006) (lf 7584194605) (lf 7584194605))) (node (node (lf 79791760605864921497911300) (lf 123151745450051) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 7527082324569524437036) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8707854107422429315212) (lf 1130512371275055172) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25636487262) (lf 1044925280483147812) (lf 25636487262) (lf 25636487262))) (node (node (lf 96216999387275) (lf 7527136352371890192400) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416572945) (lf 1008916274136907848) (lf 35737416572945) (lf 35737416572945)) (node (lf 778267) (lf 81372987424776) (lf 778267) (lf 778267)) (node (lf 3457321) (lf 1153051259327840312) (lf 3457321) (lf 3457321))) (node (node (lf 87421443301523) (lf 900803495874592792) (lf 87421443301523) (lf 87421443301523)) (node (lf 105565532881048) (lf 16845488142) (lf 105565532881048) (lf 105565532881048)) (node (lf 1990891) (lf 14496661516) (lf 1990891) (lf 1990891)) (lf 3539297))) (node (node (node (lf 872488965) (lf 774708756708950046) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 7527136360068471586846) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 1098968479434702884) (lf 15503909063) (lf 15503909063)) (node (lf 16040943791) (lf 130853024677926) (lf 16040943791) (lf 16040943791))) (node (node (lf 110512261177481) (lf 8264825971336519286800) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416781) (lf 1008900882047959084) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101173961) (lf 1044943975603830854) (lf 15101173961) (lf 15101173961)) (node (lf 3293443) (lf 1153052357497307172) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 6346382606463792283672) (lf 1187857) (lf 1187857)) (node (lf 64324987412517) (lf 747682759421771784) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956932425629850) (lf 129751499767816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3506487) (lf 1153051260133146692) (lf 3506487) (lf 3506487))) (node (node (lf 31337759285257) (lf 8264852999531353325596) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 138005219229710) (lf 2056383) (lf 2056383)) (node (lf 15906709733) (lf 91268994875406) (lf 15906709733) (lf 15906709733)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 918828887084204067) (lf 13221601413) (lf 13221601413)) (node (lf 1035920284480454790) (lf 7084324435803647606824) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012103) (lf 138005219426342) (lf 15638012103) (lf 15638012103)) (node (lf 9224480056519836713138) (lf 108864805060676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 24740957888523) (lf 6641539514444890226704) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060943) (lf 1008901981559586862) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509764628) (lf 16846340312) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3211535) (lf 1153030367398641702) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 8264852997332330070040) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1130534357481406472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510338079) (lf 1062924286098276360) (lf 6510338079) (lf 6510338079)) (node (lf 3227973) (lf 140753998757958) (lf 3227973) (lf 3227973))) (node (node (lf 972878684850667656) (lf 7084333436405832597532) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094009373) (lf 1071941933398343700) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 1107994369514323982) (lf 6912794663) (lf 6912794663)) (lf 3441021))) (node (node (node (lf 10134560903) (lf 900827140743299136) (lf 10134560903) (lf 10134560903)) (node (lf 57727112224777) (lf 900812290088566824) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328511995280900106) (lf 130852286480432) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577872086) (lf 134155988795496) (lf 16577872086) (lf 16577872086))) (node (node (lf 95118293082253) (lf 7379472327789397770256) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189365801) (lf 1008905280094470196) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798002144061571270) (lf 140754334629998) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408159) (lf 140750776483888) (lf 3408159) (lf 3408159))) (node (node (lf 99516339658901) (lf 7895990173451506008088) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 882790748511567884) (lf 4362543129) (lf 4362543129)) (node (lf 17248821465) (lf 140751984984072) (lf 17248821465) (lf 17248821465)) (node (lf 3490125) (lf 140753999085678) (lf 3490125) (lf 3490125))) (node (node (lf 990878240020267148) (lf 864776897878818844) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 175926223011888) (lf 16845668388) (lf 175926223011888) (lf 175926223011888)) (node (lf 108807456308923179341512744) (lf 9002839851673342902292) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 774708755769425936)))) (node (node (node (node (lf 1106053) (lf 711654507528044572) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 774706002963824670) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 2097307) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 110016382146554406048989228) (lf 91270471270436) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84122371432583) (lf 123156241973344) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936279962468488) (lf 7527136367765052981292) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1827015) (lf 1130531062973005892) (lf 1827015) (lf 1827015)) (node (lf 2105568) (lf 1153022670682914852) (lf 2105568) (lf 2105568))) (node (node (lf 9731956871) (lf 7527172381168909221904) (lf 9731956871) (lf 9731956871)) (node (lf 91880723694654925561987088) (lf 112157702914124) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1810643) (lf 8707529810309797806088) (lf 1810643) (lf 1810643)) (node (lf 3359023) (lf 972886384317087812) (lf 3359023) (lf 3359023))) (node (node (lf 118207768879239) (lf 918817894384107544) (lf 118207768879239) (lf 118207768879239)) (node (lf 499755) (lf 85221681004558) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 17181016076) (lf 1990819) (lf 1990819)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 963857187447791646) (lf 1409392645) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 7527172388865490616350) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 882796796832153638) (lf 1646665) (lf 1646665)) (node (lf 62129856946225) (lf 1769520) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7379454313395251101828) (lf 6346382602065745772560) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884133) (lf 7527136368864564609070) (lf 130304812884133) (lf 130304812884133)) (node (lf 1728595) (lf 1071965573368102982) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 1098969576328527910) (lf 3514795) (lf 3514795))) (node (node (lf 26939175837705) (lf 7379400274593406222360) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 1130504670667014152) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321693) (lf 6125057697579801018376) (lf 6510321693) (lf 6510321693)) (node (lf 3473723) (lf 1044953874094161990) (lf 3473723) (lf 3473723))) (node (node (lf 84122774184073) (lf 8264898035527627112476) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 738675560972320788) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 14496677902) (lf 16443613413) (lf 16443613413)) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 1008900880973979692) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 774711502401011752) (lf 31338833174565) (lf 31338833174565)) (node (lf 14564270277) (lf 101165472088112) (lf 14564270277) (lf 14564270277)) (node (lf 7852679221) (lf 130855037943876) (lf 7852679221) (lf 7852679221))) (node (node (lf 24740957888517) (lf 8264852992934283558928) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142049619144025096206) (lf 7527172400960118521908) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 119311441748167) (lf 1130534363923857512) (lf 119311441748167) (lf 119311441748167)) (node (lf 3490065) (lf 1153049059096592422) (lf 3490065) (lf 3490065))) (node (node (lf 1220629) (lf 756688305919426584) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 140754333794312) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321431) (lf 972885280778911752) (lf 15101321431) (lf 15101321431)) (node (lf 3211591) (lf 140753059381352) (lf 3211591) (lf 3211591))) (node (node (lf 253979) (lf 783712104586002460) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 738675561106538518) (lf 12953559213) (lf 12953559213)) (node (lf 15638257831) (lf 1153051256509267982) (lf 15638257831) (lf 15638257831)) (lf 3359103))) (node (node (node (lf 11208351879) (lf 1008911876090257472) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 918826690477129768) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 882806692436803640) (lf 1679437) (lf 1679437)) (node (lf 7852597305) (lf 17181802604) (lf 7852597305) (lf 7852597305))) (node (node (lf 112711552966797) (lf 774698308261478416) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 8265042170506912530496) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798002144061472918) (lf 76974940848136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3522847) (lf 134154915053616) (lf 3522847) (lf 3522847))) (node (node (lf 702645114753925252) (lf 7379508360984463310872) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 466969) (lf 138003205947404) (lf 466969) (lf 466969)) (node (lf 843843) (lf 1153051256106614792) (lf 843843) (lf 843843)) (lf 3473749)) (node (node (lf 1302559) (lf 8265042150715703230492) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 2056240) (lf 106115624304824) (lf 106115624304824)) (node (lf 1049465172316979368) (lf 1107994369916977172) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 900827137522073616)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 783713202218582046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 918844288368394372) (lf 828752501791981604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1067481769849749676) (lf 127554355527716) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 110511187370119) (lf 6198790635077291409424) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745468587) (lf 900814489111822380) (lf 11745468587) (lf 11745468587)) (node (lf 16040648847) (lf 1130534361507938372) (lf 16040648847) (lf 16040648847)) (node (lf 17248813248) (lf 8781541981979301953572) (lf 17248813248) (lf 17248813248))) (node (node (lf 96217938911371) (lf 918813494458548240) (lf 96217938911371) (lf 96217938911371)) (node (lf 434227) (lf 1008923971792142422) (lf 434227) (lf 434227)) (node (lf 1827027) (lf 90169080578056) (lf 1827027) (lf 1827027)) (node (lf 3244337) (lf 1062968272469459012) (lf 3244337) (lf 3244337))) (node (node (lf 7895918115861830975622) (lf 1008889886931681304) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 118757658837006) (lf 1564861) (lf 1564861)) (node (lf 7852597349) (lf 118756651433996) (lf 7852597349) (lf 7852597349)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 783718705078321192) (lf 4630683653) (lf 4630683653)) (node (lf 3154436103) (lf 918821191039942686) (lf 3154436103) (lf 3154436103)) (node (lf 57729259970569) (lf 118758397141030) (lf 57729259970569) (lf 57729259970569)) (node (lf 1657386792662171696) (lf 16375513136) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1006739467) (lf 7379400270195359711248) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 7527172397661583638574) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 138005219688518) (lf 16309182611) (lf 16309182611)) (node (lf 3211529) (lf 972885282792177702) (lf 3211529) (lf 3211529))) (node (node (lf 79724190736521) (lf 6198817661073102192664) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 1130512367248523272) (lf 101716973740181) (lf 101716973740181)) (node (lf 761933) (lf 9002749773083725561864) (lf 761933) (lf 761933)) (node (lf 3408193) (lf 135254427353158) (lf 3408193) (lf 3408193))) (node (node (lf 119309428007063) (lf 7084324429206577840156) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548349) (lf 828747553519894548) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 17181032462) (lf 16443547813) (lf 16443547813)) (lf 3375481))) (node (node (node (lf 2617319431) (lf 918841538044854318) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 783718701655769128) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502109321) (lf 108862053597232) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852433461) (lf 17181491270) (lf 7852433461) (lf 7852433461))) (node (node (lf 81000834017446539126980612) (lf 6641584550441164013584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 918833285667848244) (lf 131403384971431) (lf 131403384971431)) (node (lf 122610110881943) (lf 140754334580840) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490073) (lf 1153055656166457382) (lf 3490073) (lf 3490073))) (node (node (lf 46731190542357) (lf 7084324427007554584600) (lf 46731190542357) (lf 46731190542357)) (node (lf 170428060811302) (lf 698140415009931276) (lf 170428060811302) (lf 170428060811302)) (node (lf 14967038111) (lf 8707754990291166740488) (lf 14967038111) (lf 14967038111)) (node (lf 3408201) (lf 135256306548852) (lf 3408201) (lf 3408201))) (node (node (lf 1269907) (lf 810733700471226396) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 1130511268676403222) (lf 12684992669) (lf 12684992669)) (node (lf 16577781959) (lf 108861583835156) (lf 16577781959) (lf 16577781959)) (lf 3473791))) (node (node (node (lf 13356032135) (lf 918844288233209928) (lf 13356032135) (lf 13356032135)) (node (lf 128104447402149) (lf 1008898683024703528) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601153092) (lf 1044936279022436408) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 206715971502136) (lf 747687701318516772) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 7527046286980976582794) (lf 783705505637187600) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446959) (lf 918839884616663104) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441666201) (lf 6051171642093026263048) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260709) (lf 140753326932016) (lf 3260709) (lf 3260709))) (node (node (lf 810733705035423876) (lf 810731503327019032) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825639449) (lf 1071941932861472780) (lf 3825639449) (lf 3825639449)) (node (lf 1925349) (lf 1153055654153191432) (lf 1925349) (lf 1925349)) (lf 3359067)) (node (node (lf 105014031999119) (lf 918820093407363100) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 13288824902) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449976939) (lf 9003056024455457079316) (lf 7449976939) (lf 7449976939)) (lf 1008885487810928656)))) (node (node (node (node (lf 1597575) (lf 85767544659996) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 810734799982854174) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 118758262923300) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 101166210285606) (lf 1957999) (lf 1957999))) (node (node (lf 110511187370117) (lf 7084234350616960499728) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633859947400709554314) (lf 8265060173910305767468) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679505) (lf 138005219672132) (lf 1679505) (lf 1679505)) (node (lf 3195139) (lf 1062968270321975332) (lf 3195139) (lf 3195139))) (node (node (lf 10671480967) (lf 79172354080784) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 698139315229851656) (lf 16308936883) (lf 16308936883)) (node (lf 2056403) (lf 107761266884616) (lf 2056403) (lf 2056403)) (node (lf 3522869) (lf 140751985475652) (lf 3522869) (lf 3522869))) (node (node (lf 1253401) (lf 7084261378811794538524) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 1062934733740933134) (lf 2056381) (lf 2056381)) (node (lf 7315693605) (lf 1153052355886694412) (lf 7315693605) (lf 7315693605)) (lf 3244397))) (node (node (node (lf 11074084997) (lf 878297596391964716) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 86868935475230) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512069) (lf 1062940781927301158) (lf 13490512069) (lf 13490512069)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 702640714223419408) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 8265060175009817395246) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 138004548747372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3490059) (lf 1153029267886997542) (lf 3490059) (lf 3490059))) (node (node (lf 79724123619464) (lf 7084261376612771282968) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 1130531058946473992) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101304989) (lf 9002758780282980319240) (lf 15101304989) (lf 15101304989)) (node (lf 3522881) (lf 9003074066341757288518) (lf 3522881) (lf 3522881))) (node (node (lf 119309428007049) (lf 7895981168451274506268) (lf 119309428007049) (lf 119309428007049)) (node (lf 532541) (lf 138003206012948) (lf 532541) (lf 532541)) (node (lf 7047274567) (lf 118756785651726) (lf 7047274567) (lf 7047274567)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 98961684193332) (lf 4764852231) (lf 4764852231)) (node (lf 31339370061861) (lf 7379562412976084877352) (lf 31339370061861) (lf 31339370061861)) (node (lf 15638012041) (lf 127553751547952) (lf 15638012041) (lf 15638012041)) (node (lf 16443654324) (lf 16376332404) (lf 16443654324) (lf 16443654324))) (node (node (lf 95118293049483) (lf 756683909751963664) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 1008905279020630068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1130537662727225452) (lf 135804116164807) (lf 135804116164807)) (node (lf 3473693) (lf 1062957271447273520) (lf 3473693) (lf 3473693))) (node (node (lf 86321931657363) (lf 774702706307989528) (lf 86321931657363) (lf 86321931657363)) (node (lf 3825639465) (lf 1130494775330652172) (lf 3825639465) (lf 3825639465)) (node (lf 15101321433) (lf 1153030365385375752) (lf 15101321433) (lf 15101321433)) (node (lf 3375437) (lf 140753999036520) (lf 3375437) (lf 3375437))) (node (node (lf 10478164998020038606868) (lf 7379562406379015110684) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 1044920335768289302) (lf 1581121) (lf 1581121)) (node (lf 7584161865) (lf 17181081620) (lf 7584161865) (lf 7584161865)) (lf 684626312694005776))) (node (node (node (lf 40133852274697) (lf 112155823800387) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168319113) (lf 7527055302971760164908) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 138005219573816) (lf 15906480325) (lf 15906480325)) (node (lf 208914994790460) (lf 9002758795676143108132) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 25840603766799) (lf 7527082309176361648144) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695672361) (lf 1008911877164236864) (lf 62125695672361) (lf 62125695672361)) (node (lf 778333) (lf 8781289765007005958152) (lf 778333) (lf 778333)) (node (lf 3211559) (lf 1153029269094957112) (lf 3211559) (lf 3211559))) (node (node (lf 5838675991) (lf 8265006119719660945432) (lf 5838675991) (lf 5838675991)) (node (lf 106115288703129) (lf 135250333237260) (lf 106115288703129) (lf 106115288703129)) (node (lf 1925351) (lf 972858892767887372) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 999903581552459918) (lf 1008892085954936860) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 15570526312) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 108861718052886) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 711652308504789016))))) (node (node (node (node (node (lf 90117) (lf 918817891968114712) (lf 90117) (lf 90117)) (node (lf 417827) (lf 756691606333358110) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 16846274670) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 140747555078166) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79791760605869319544422404) (lf 7516880963) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044936279962468516) (lf 810742496564248620) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663175) (lf 118760410406980) (lf 1663175) (lf 1663175)) (node (lf 3129454) (lf 1098968476816900132) (lf 3129454) (lf 3129454))) (node (node (lf 9731956875) (lf 864770298930003984) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446953) (lf 109958679658568) (lf 62126769446953) (lf 62126769446953)) (node (lf 680011) (lf 6051198663690790535176) (lf 680011) (lf 680011)) (node (lf 3375405) (lf 1153052358839484472) (lf 3375405) (lf 3375405))) (node (node (lf 118207768879251) (lf 918817892505059352) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716906541208) (lf 738675560569667598) (lf 101716906541208) (lf 101716906541208)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (lf 3162467))) (node (node (node (lf 1409359877) (lf 864777994370547742) (lf 1409359877) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 864777995511398430) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14430036103) (lf 135250937339940) (lf 14430036103) (lf 14430036103)) (node (lf 16040911023) (lf 17181229094) (lf 16040911023) (lf 16040911023))) (node (node (lf 110512261243017) (lf 684626315713904656) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403915789) (lf 810743596075876398) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758963857) (lf 1130531063107223622) (lf 13758963857) (lf 13758963857)) (node (lf 3350935) (lf 828753594659766310) (lf 3350935) (lf 3350935))) (node (node (lf 9346855575561) (lf 6420169582758764707864) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 1130494775062216712) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 130851011411976) (lf 1810525) (lf 1810525)) (node (lf 3359035) (lf 1153052359644790852) (lf 3359035) (lf 3359035))) (node (node (lf 1261038683667218452) (lf 711654510547943452) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1466539) (lf 698140415546802196) (lf 1466539) (lf 1466539)) (node (lf 16443580645) (lf 9529851918) (lf 16443580645) (lf 16443580645)) (lf 3309935))) (node (node (node (lf 11074183301) (lf 918828892922937388) (lf 11074183301) (lf 11074183301)) (node (lf 1035923583015338118) (lf 7379472340983537303592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 140748629696550) (lf 13490512009) (lf 13490512009)) (node (lf 2007157) (lf 14497120324) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841409253391) (lf 864790090139303988) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 1062977065811017832) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 1071975469710950438) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 711652311524687896) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1130537656016338952) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778327) (lf 1098953083654111240) (lf 778327) (lf 778327)) (node (lf 3293509) (lf 1062977069904658536) (lf 3293509) (lf 3293509))) (node (node (lf 972878684850651272) (lf 7379481341585722294300) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499757) (lf 1098963531162615828) (lf 499757) (lf 499757)) (node (lf 16040927463) (lf 1153030365788028942) (lf 16040927463) (lf 16040927463)) (lf 3473789))) (node (node (node (lf 11208302727) (lf 105558753960000) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061833) (lf 8265042157312772997160) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679563) (lf 138005084799024) (lf 1679563) (lf 1679563)) (node (lf 135805928259798) (lf 17181769832) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 112710479126669) (lf 7527046280379342618640) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 7527172407557188288576) (lf 35737416622125) (lf 35737416622125)) (node (lf 8191327264458147414166) (lf 138005220065396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3440927) (lf 127557845188656) (lf 3440927) (lf 3440927))) (node (node (lf 99516071190661) (lf 8264925054926368129048) (lf 99516071190661) (lf 99516071190661)) (node (lf 532537) (lf 891797947766325260) (lf 532537) (lf 532537)) (node (lf 1153045214564942040) (lf 9003056017858387312648) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375445)) (node (node (lf 990895282651873428) (lf 7527172387765978988572) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 175926222979120) (lf 11141341222) (lf 175926222979120) (lf 175926222979120)) (node (lf 128108474212521) (lf 972885281584218132) (lf 128108474212521) (lf 128108474212521)) (lf 878296495001272336)))) (node (node (node (node (lf 1138821) (lf 756694358065217564) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 8264916051025648255006) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 2097403) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307900154029) (lf 11006246948) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 92918464454791) (lf 123158389456992) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044936279962452104) (lf 8265006130714777223212) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1958087) (lf 1062957274601717828) (lf 1958087) (lf 1958087)) (node (lf 2105536) (lf 1153029267752779812) (lf 2105536) (lf 2105536))) (node (node (lf 96217938927759) (lf 900799095949033488) (lf 96217938927759) (lf 96217938927759)) (node (lf 91882494649641645491191848) (lf 963882477960216652) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1810635) (lf 8781316786604770230280) (lf 1810635) (lf 1810635)) (node (lf 3457327) (lf 1107994373138202692) (lf 3457327) (lf 3457327))) (node (node (lf 118208171532435) (lf 1008889885857841176) (lf 118208171532435) (lf 118208171532435)) (node (lf 499739) (lf 882790748645785614) (lf 499739) (lf 499739)) (node (lf 8929278100447367282850) (lf 972867688861040652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 1008893184392585246) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 900806792530427934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259987013) (lf 1130511269750145062) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856913457) (lf 15570108464) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7379454317793297612932) (lf 6420169578360718196752) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 864786791604420654) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1130534361642156102) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 140748628820006) (lf 3547567) (lf 3547567))) (node (node (lf 10035244958226898321416) (lf 7526974227183351070744) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93091568025198314593337380) (lf 882790748243132424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241820749) (lf 7305649318299359805448) (lf 6241820749) (lf 6241820749)) (node (lf 3522875) (lf 1062968272603676742) (lf 3522875) (lf 3522875))) (node (node (lf 101715094462613) (lf 756690506821730332) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 747682760227078164) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 129751902421006) (lf 15906676933) (lf 15906676933)) (lf 3457393))) (node (node (node (lf 1105927) (lf 94568939651116) (lf 1105927) (lf 1105927)) (node (lf 22542605918217) (lf 7084333443002902364200) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012101) (lf 138001057775664) (lf 15638012101) (lf 15638012101)) (node (lf 958549) (lf 17181474884) (lf 958549) (lf 958549))) (node (node (lf 42333143932933) (lf 711647913478176784) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328842871013457958) (lf 900818887158333492) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804250415315) (lf 1099005862830047336) (lf 135804250415315) (lf 135804250415315)) (node (lf 3277077) (lf 8781713119864653971494) (lf 3277077) (lf 3277077))) (node (node (lf 15944596496403) (lf 8264898033328603856920) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 698136016963354636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843423) (lf 8707745983091911983112) (lf 1843423) (lf 1843423)) (node (lf 3227975) (lf 1099008065946943596) (lf 3227975) (lf 3227975))) (node (node (lf 221195) (lf 7084360458003596869660) (lf 221195) (lf 221195)) (node (lf 12953559197) (lf 85222217875478) (lf 12953559197) (lf 12953559197)) (node (lf 16577847527) (lf 1153052356020912142) (lf 16577847527) (lf 16577847527)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1008913531800387648) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582280) (lf 1008898681950863400) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710733) (lf 1130511270958104632) (lf 59928551710733) (lf 59928551710733)) (node (lf 206715971502136) (lf 17181818990) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 6346382602072256233604) (lf 7084333429808762830864) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189333009) (lf 900825486107148352) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798001593970114710) (lf 8707493781512778776584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178789) (lf 17181638704) (lf 3178789) (lf 3178789))) (node (node (lf 810733705035423890) (lf 7527082313574408159256) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 35737953542169) (lf 1044920335097200652) (lf 35737953542169) (lf 35737953542169)) (node (lf 843811) (lf 9003083039456151584776) (lf 843811) (lf 843811)) (lf 3539285)) (node (node (lf 1288046537603203086) (lf 900805694897848348) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1153027620231151800) (lf 12349300792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1049465172316979368) (lf 1044953870738718740) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 918813493921603600)))) (node (node (node (node (lf 1138823) (lf 900805692213452828) (lf 1138823) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 8264925058224903012382) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 882795697320525860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307833036972) (lf 129753378816036) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 84122371432581) (lf 6346364587667236257808) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 8265042159511796252716) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 1098986071620747332) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248813248) (lf 9002902910864219226148) (lf 17248813248) (lf 17248813248))) (node (node (lf 10671480971) (lf 8265060158517142978576) (lf 10671480971) (lf 10671480971)) (node (lf 417811) (lf 698134917183275016) (lf 417811) (lf 417811)) (node (lf 2056415) (lf 91268592222216) (lf 2056415) (lf 2056415)) (node (lf 3309873) (lf 1071975471724216388) (lf 3309873) (lf 3309873))) (node (node (lf 963857191877664914) (lf 6198817663272125448220) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548467) (lf 138003205963790) (lf 1548467) (lf 1548467)) (node (lf 7047258181) (lf 1062926485121531916) (lf 7047258181) (lf 7047258181)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 900827139132686376) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 8265060166213724373022) (lf 6912598055) (lf 6912598055)) (node (lf 1477237857281687620) (lf 138003206160422) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1657386792527921200) (lf 2097200) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 80396297311661228071944203) (lf 7526974222785304559632) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1062952877763674252) (lf 900815588623450158) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089988771729391762) (lf 140754334302278) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3227913) (lf 8707745999584586399782) (lf 3227913) (lf 3227913))) (node (node (lf 9731956877) (lf 6346391613663047041048) (lf 9731956877) (lf 9731956877)) (node (lf 134702322573461) (lf 118757658787848) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755165) (lf 1153011673687425032) (lf 6241755165) (lf 6241755165)) (node (lf 3440961) (lf 140751985492038) (lf 3440961) (lf 3440961))) (node (node (lf 101715094446217) (lf 7379472334386467536924) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575925) (lf 882790749048438804) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 1153011674090078222) (lf 15369543845) (lf 15369543845)) (lf 3424633))) (node (node (node (lf 4764803079) (lf 95665028358190) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128487) (lf 7379508369780556333096) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 138001997414448) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852433461) (lf 15571026024) (lf 7852433461) (lf 7852433461))) (node (node (lf 86321394720907) (lf 7084306408210998558736) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 7896125296833490157620) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804250415303) (lf 1071986464089030764) (lf 135804250415303) (lf 135804250415303)) (node (lf 3375389) (lf 1044936275599491120) (lf 3375389) (lf 3375389))) (node (node (lf 46732801155093) (lf 7379472332187444281368) (lf 46732801155093) (lf 46732801155093)) (node (lf 170428060811286) (lf 10403020812) (lf 170428060811286) (lf 170428060811286)) (node (lf 1826975) (lf 8781541966586139164680) (lf 1826975) (lf 1826975)) (node (lf 3424585) (lf 17181884632) (lf 3424585) (lf 3424585))) (node (node (lf 1269899) (lf 7896017197248293535772) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 891797948437413910) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 14496727060) (lf 16577781927) (lf 16577781927)) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 109956800512067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168335497) (lf 6641611587432091074604) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052438445024641036) (lf 1130531062167699512) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2056435) (lf 6789149506826970382372) (lf 2056435) (lf 2056435))) (node (node (lf 7527046286980775231620) (lf 8264925050528321617936) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695688721) (lf 1008911876090396736) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709622395033) (lf 6124958618387998687240) (lf 123709622395033) (lf 123709622395033)) (node (lf 3309861) (lf 140753461166128) (lf 3309861) (lf 3309861))) (node (node (lf 1237015) (lf 7379562404179991855128) (lf 1237015) (lf 1237015)) (node (lf 4362543145) (lf 1130534357749841932) (lf 4362543145) (lf 4362543145)) (node (lf 1990885) (lf 140753998249992) (lf 1990885) (lf 1990885)) (lf 3391835)) (node (node (lf 855771350710796430) (lf 1008892084881096732) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 16845946950) (lf 565315) (lf 565315)) (node (lf 13355938164705535279146) (lf 1153055654958497812) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1008885487811190800)))) (node (node (node (node (lf 1204363) (lf 963856087936163868) (lf 1204363) (lf 1204363)) (node (lf 99517145063557) (lf 8264952079822667284510) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736542807803314182) (lf 1044925283906158628) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584210991) (lf 107763280150566) (lf 7584210991) (lf 7584210991))) (node (node (lf 110512261111941) (lf 7379382255796850196496) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 918828889500385324) (lf 1417261) (lf 1417261)) (node (lf 1843401) (lf 140754334285892) (lf 1843401) (lf 1843401)) (node (lf 3219847) (lf 1098997067341004836) (lf 3219847) (lf 3219847))) (node (node (lf 11745222791) (lf 8265105194513416765456) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 1130484879457419272) (lf 16308920467) (lf 16308920467)) (node (lf 1728667) (lf 108860778528776) (lf 1728667) (lf 1728667)) (node (lf 3359031) (lf 8707908145663846449220) (lf 3359031) (lf 3359031))) (node (node (lf 13745439023113) (lf 7379409283991684235292) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564851) (lf 1071941932995690510) (lf 1564851) (lf 1564851)) (node (lf 7852564549) (lf 82472901722126) (lf 7852564549) (lf 7852564549)) (lf 3309933))) (node (node (node (lf 13221568645) (lf 810742495423397932) (lf 13221568645) (lf 13221568645)) (node (lf 783718705347707014) (lf 1008893185466564638) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 128106595147973) (lf 1071947981182058534) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577880275) (lf 130854232637496) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 6198817656675055681552) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349415) (lf 918829989012013102) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544200348022960848916) (lf 130856380489838) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3195149) (lf 972886382303821862) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 7379409281792660979736) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 1062934733338279944) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832738461) (lf 1153012773199069192) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1153051260267364422) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 8264916049926136627228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074925) (lf 1044920335634071572) (lf 4094074925) (lf 4094074925)) (node (lf 7047274535) (lf 140747018207246) (lf 7047274535) (lf 7047274535)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 1008905279020367907) (lf 2617434119) (lf 2617434119)) (node (lf 26940786647049) (lf 864783493069537320) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906121) (lf 138004279394352) (lf 128107668906121) (lf 128107668906121)) (node (lf 134706416615604) (lf 2015448) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 86321394720901) (lf 6420241635954756255760) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 98963563380788) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 118211661586583) (lf 1130537662861443182) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 140750642249776) (lf 3490077) (lf 3490077))) (node (node (lf 99516071190675) (lf 7084333434206809341976) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 85221546786828) (lf 3825639449) (lf 3825639449)) (node (lf 17248821471) (lf 1044953869933412360) (lf 17248821471) (lf 17248821471)) (node (lf 3391821) (lf 1153052362329145452) (lf 3391821) (lf 3391821))) (node (node (lf 10478164998020038606860) (lf 7527136358968959959068) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187618913452080) (lf 1130531059885998102) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7584161833) (lf 972867689397911572) (lf 7584161833) (lf 7584161833)) (lf 702640711203520528))) (node (node (node (lf 40134926016521) (lf 1008918473160097859) (lf 40134926016521) (lf 40134926016521)) (node (lf 128105521160357) (lf 8264925065921484406828) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931085) (lf 140749837656120) (lf 13758931085) (lf 13758931085)) (node (lf 208914994659388) (lf 1153012775078117412) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 81604190059559036492267526) (lf 810727103401459728) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416605713) (lf 918844280784126024) (lf 35737416605713) (lf 35737416605713)) (node (lf 761939) (lf 9002650693891923230728) (lf 761939) (lf 761939)) (node (lf 3227943) (lf 1153030368606601272) (lf 3227943) (lf 3227943))) (node (node (lf 2080563219) (lf 864774698855563288) (lf 2080563219) (lf 2080563219)) (node (lf 101716973658265) (lf 698139315632504846) (lf 101716973658265) (lf 101716973658265)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 8191210140077751713934) (lf 6346436652957855711262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 16846225512) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 14496743446) (lf 1941613) (lf 1941613)) (lf 783709901133471768))))) (node (node (node (node (node (lf 90119) (lf 83568521404440) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 7379472335485979164702) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 16846323828) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693613) (lf 1153030366324899862) (lf 7315693613) (lf 7315693613))) (node (node (lf 79791760605869320014209030) (lf 1008923970718318659) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 8264952087519248678956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1958091) (lf 138003206406212) (lf 1958091) (lf 1958091)) (node (lf 3129438) (lf 140748494602276) (lf 3129438) (lf 3129438))) (node (node (lf 87420906365063) (lf 8265006115321614434320) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695639569) (lf 1008916275210747976) (lf 62125695639569) (lf 62125695639569)) (node (lf 12765570287955020955674) (lf 6124985639985762959368) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391789) (lf 1153055657374416952) (lf 3391789) (lf 3391789))) (node (node (lf 87421443301511) (lf 7896125281440327368728) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532782744) (lf 747682759824424974) (lf 105565532782744) (lf 105565532782744)) (node (lf 1925283) (lf 130851279847436) (lf 1925283) (lf 1925283)) (lf 3195235))) (node (node (node (lf 2483101701) (lf 918821190502998046) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 8265006123018195828766) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 91269867372582) (lf 15503777927) (lf 15503777927)) (node (lf 131407344877742) (lf 12348489776) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6198790635083801870468) (lf 5829873768000938803216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90673421238059478307651620) (lf 8264952088618760306734) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101173905) (lf 1062958374113345606) (lf 15101173905) (lf 15101173905)) (node (lf 3449251) (lf 118758396264486) (lf 3449251) (lf 3449251))) (node (node (lf 26939175854093) (lf 6641530511643681980440) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 85221278351368) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510321749) (lf 134149546344456) (lf 6510321749) (lf 6510321749)) (node (lf 3391803) (lf 1153055658179723332) (lf 3391803) (lf 3391803))) (node (node (lf 1261038683667218440) (lf 6641584557038233780252) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1466523) (lf 10403086356) (lf 1466523) (lf 1466523)) (node (lf 15638241477) (lf 107761669537806) (lf 15638241477) (lf 15638241477)) (lf 3342703))) (node (node (node (lf 13221666949) (lf 918841537910636588) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 7527046293573482151976) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 140754334040102) (lf 128107668906183) (lf 128107668906183)) (node (lf 958579) (lf 127556503011396) (lf 958579) (lf 958579))) (node (node (lf 42333143965709) (lf 7526983229984559317008) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049810471) (lf 8265006135112823734324) (lf 61026049810471) (lf 61026049810471)) (node (lf 1540282755446358086) (lf 1130533264412213352) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3440913) (lf 1098997067475222566) (lf 3440913) (lf 3440913))) (node (node (lf 12013723795) (lf 6641584554839210524696) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 138005219180552) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376054815) (lf 140746615554056) (lf 6376054815) (lf 6376054815)) (node (lf 3342661) (lf 1099005866923688040) (lf 3342661) (lf 3342661))) (node (node (lf 1269787) (lf 783712102706954268) (lf 1269787) (lf 1269787)) (node (lf 499741) (lf 140754333892628) (lf 499741) (lf 499741)) (node (lf 16577798375) (lf 1062968268845580302) (lf 16577798375) (lf 16577798375)) (lf 3506557))) (node (node (node (lf 13355786375) (lf 963875879145463872) (lf 13355786375) (lf 13355786375)) (node (lf 57728186064937) (lf 900812291967615016) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663115) (lf 16846340144) (lf 1663115) (lf 1663115)) (node (lf 16577773782) (lf 134156257230956) (lf 16577773782) (lf 16577773782))) (node (node (lf 112711552868493) (lf 774698306382430224) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365777) (lf 900825484228100160) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798002144061571222) (lf 140754334679156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3473695) (lf 129756868476976) (lf 3473695) (lf 3473695))) (node (node (lf 99516339626117) (lf 783709905562746904) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825541145) (lf 1130512367516958732) (lf 3825541145) (lf 3825541145)) (node (lf 843877) (lf 1153049057083326472) (lf 843877) (lf 843877)) (lf 3391829)) (node (node (lf 990895282651873420) (lf 900805693018800156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197744825) (lf 16845684774) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108541542600) (lf 972886381095862292) (lf 128108541542600) (lf 128108541542600)) (lf 900809545336029200)))) (node (node (node (node (lf 1204357) (lf 774708756574732316) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 774706004842872862) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 747687708499165220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307833233612) (lf 107763145932836) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 110510650499207) (lf 5756068777307456864272) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 864785693971841068) (lf 1400875) (lf 1400875)) (node (lf 1630351) (lf 1130533261996294212) (lf 1630351) (lf 1630351)) (node (lf 17248813248) (lf 972886382169604132) (lf 17248813248) (lf 17248813248))) (node (node (lf 10671497359) (lf 8265042144118633463824) (lf 10671497359) (lf 10671497359)) (node (lf 91882494582086001678942224) (lf 1008918474234003532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 2056413) (lf 82472499068936) (lf 2056413) (lf 2056413)) (node (lf 3178801) (lf 1153030369411907652) (lf 3178801) (lf 3178801))) (node (node (lf 118208171532423) (lf 83570400591896) (lf 118208171532423) (lf 118208171532423)) (node (lf 417835) (lf 891797947900542990) (lf 417835) (lf 417835)) (node (lf 1876069) (lf 1153011673955860492) (lf 1876069) (lf 1876069)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 774711505823563816) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8265042151815214858270) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 891803996086911014) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722695729) (lf 15838576688) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7379454317793767399558) (lf 6641530507245635469328) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 846771849111306380) (lf 8265006131814288850990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 1098987171132375110) (lf 16309215443) (lf 16309215443)) (node (lf 3383707) (lf 8560118003799113007142) (lf 3383707) (lf 3383707))) (node (node (lf 1225005488064806920) (lf 8264843990133075312664) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93091568025198314593337364) (lf 1130511267736879112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761941) (lf 972867688592605192) (lf 761941) (lf 761941)) (node (lf 3350935) (lf 1071975471858434118) (lf 3350935) (lf 3350935))) (node (node (lf 101715094462601) (lf 6420241642551826022428) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056347) (lf 1130494775867523092) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 130851414065166) (lf 15906676901) (lf 15906676901)) (lf 3482023))) (node (node (node (lf 1006706695) (lf 107213927350316) (lf 1006706695) (lf 1006706695)) (node (lf 57727112241189) (lf 7379481348182792060968) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490495625) (lf 107762541953072) (lf 13490495625) (lf 13490495625)) (node (lf 958517) (lf 14497136710) (lf 958517) (lf 958517))) (node (node (lf 42334217805837) (lf 6346436645261274316816) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328842871013457934) (lf 8265042163909842763828) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 119311441748119) (lf 135255500742760) (lf 119311441748119) (lf 119311441748119)) (node (lf 3408153) (lf 1153051258119880742) (lf 3408153) (lf 3408153))) (node (node (lf 46731190509587) (lf 756688307798474776) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825524759) (lf 698139315498287116) (lf 3825524759) (lf 3825524759)) (node (lf 15101321375) (lf 1153029265873731592) (lf 15101321375) (lf 15101321375)) (node (lf 3293511) (lf 140753327816812) (lf 3293511) (lf 3293511))) (node (node (lf 1286299) (lf 7379508363183486566428) (lf 1286299) (lf 1286299)) (node (lf 12685058221) (lf 137998776008726) (lf 12685058221) (lf 12685058221)) (node (lf 16040911047) (lf 140753998299150) (lf 16040911047) (lf 16040911047)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 105560633008192) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335525) (lf 92366493614120) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 1130512370469748792) (lf 59928551661581) (lf 59928551661581)) (node (lf 25233883192) (lf 17181868148) (lf 25233883192) (lf 25233883192))) (node (node (lf 7526974222789667537028) (lf 7379481334988652527632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62125695688745) (lf 918839882737614912) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709622509769) (lf 5460875831733246869512) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195173) (lf 1099005860212703280) (lf 3195173) (lf 3195173))) (node (node (lf 810731505810817156) (lf 810731501447970840) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 1130531059214909452) (lf 4362543157) (lf 4362543157)) (node (lf 106994141370981130044981282) (lf 1108016359344553992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424599)) (node (node (lf 1288081172555055126) (lf 918820091528314908) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 140750441922748) (lf 13154607172) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108541313192) (lf 1062968269248233492) (lf 128108541313192) (lf 128108541313192)) (lf 918841536031588368)))) (node (node (node (node (lf 1204359) (lf 918820090991370268) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 7084360459103108497438) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 891802896575283236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1067481769849749676) (lf 17181212708) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 92918464454789) (lf 6420151563962208682000) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772000427) (lf 900814490990870572) (lf 15772000427) (lf 15772000427)) (node (lf 1679561) (lf 1130537660042870852) (lf 1679561) (lf 1679561)) (node (lf 3162371) (lf 1107994370990719012) (lf 3162371) (lf 3162371))) (node (node (lf 11745222795) (lf 918813496337596432) (lf 11745222795) (lf 11745222795)) (node (lf 942131) (lf 1130480481410842632) (lf 942131) (lf 942131)) (node (lf 1826971) (lf 9127198728) (lf 1826971) (lf 1826971)) (node (lf 3375413) (lf 1098997069488488516) (lf 3375413) (lf 3375413))) (node (node (lf 963853893275631750) (lf 6346391615862070296604) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548459) (lf 1044920335231418382) (lf 1548459) (lf 1548459)) (node (lf 7047258149) (lf 140746883989516) (lf 7047258149) (lf 7047258149)) (lf 3178861))) (node (node (node (lf 9463472261) (lf 918826693899681832) (lf 9463472261) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 918821192918990878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477220814650114056) (lf 1044926383417786406) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1990771) (lf 108863999754296) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 702640712344371216) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 8265042160611307880494) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135158293) (lf 127557845606504) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293449) (lf 8781532975879558823974) (lf 3293449) (lf 3293449))) (node (node (lf 9731956873) (lf 6420178589958019465240) (lf 9731956873) (lf 9731956873)) (node (lf 103916265447589) (lf 138003205914632) (lf 103916265447589) (lf 103916265447589)) (node (lf 761885) (lf 7305658325498614562824) (lf 761885) (lf 761885)) (node (lf 3473729) (lf 9003056051943247773766) (lf 3473729) (lf 3473729))) (node (node (lf 119307280490633) (lf 7527046286976412385308) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 891797948303196180) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 7305658328797149446158) (lf 1892455) (lf 1892455)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 107214061568046) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999399) (lf 810740297540993064) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638143177) (lf 14496784432) (lf 15638143177) (lf 15638143177)) (node (lf 16443654372) (lf 15839461484) (lf 16443654372) (lf 16443654372))) (node (node (lf 95117487743115) (lf 7379454313390888255504) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 8265060178308352278580) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441649815) (lf 1130534364192292972) (lf 119311441649815) (lf 119311441649815)) (node (lf 3391773) (lf 140749836845104) (lf 3391773) (lf 3391773))) (node (node (lf 46732801187861) (lf 7527046284777389129752) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 738675560435449868) (lf 1515577) (lf 1515577)) (node (lf 193520556818524) (lf 9002902895471056437256) (lf 193520556818524) (lf 193520556818524)) (node (lf 3457353) (lf 1153051262549065832) (lf 3457353) (lf 3457353))) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 1130512368188047382) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 129752305074196) (lf 15503777959) (lf 15503777959)) (lf 3539327))) (node (node (node (lf 1122313) (lf 109958679560259) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 7084333445201925619756) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601153036) (lf 1071957876786708536) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056427) (lf 7305658340891777351716) (lf 2056427) (lf 2056427))) (node (node (lf 7527046286980976582788) (lf 783705507516235792) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737416605737) (lf 105560633147456) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311374549144) (lf 972855593964519432) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326245) (lf 140753863868464) (lf 3326245) (lf 3326245))) (node (node (lf 1677910035) (lf 7527136356769936703512) (lf 1677910035) (lf 1677910035)) (node (lf 4362543129) (lf 1098963530625744908) (lf 4362543129) (lf 4362543129)) (node (lf 1876163) (lf 78074720927756) (lf 1876163) (lf 1876163)) (lf 3440987)) (node (node (lf 999886538786652302) (lf 85769423847452) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 1769627) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 91269531746326) (lf 16040960235) (lf 16040960235)) (lf 79172353941520)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008892084880957468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 810734801861902366) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821732469624815622) (lf 1062939682415673380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927727) (lf 14496874534) (lf 7449927727) (lf 7449927727))) (node (node (lf 92919001391241) (lf 7526956208386795044880) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055082509) (lf 1008900880974118956) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646737) (lf 118760544624710) (lf 1646737) (lf 1646737)) (node (lf 3227907) (lf 9003056033251550101540) (lf 3227907) (lf 3227907))) (node (node (lf 11745353871) (lf 1008885488885170192) (lf 11745353871) (lf 11745353871)) (node (lf 1089970077883973778) (lf 10402988040) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2056395) (lf 14496628744) (lf 2056395) (lf 2056395)) (node (lf 3424567) (lf 9003056050843736145988) (lf 3424567) (lf 3424567))) (node (node (lf 31337759301653) (lf 7526983236581629083676) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564843) (lf 1130534357884059662) (lf 1564843) (lf 1564843)) (node (lf 7852564517) (lf 1153003977508569102) (lf 7852564517) (lf 7852564517)) (lf 3162479))) (node (node (node (lf 10000375941) (lf 900814488306475052) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583082487970) (lf 6420241649148895789096) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 110514274869385) (lf 1130534359494672422) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880243) (lf 134152767569976) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 6346391609265000529936) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 1008901980485746734) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879316) (lf 138004682965102) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3244301) (lf 8707755006783841157158) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 7526983234382605828120) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1130533257969762312) (lf 134702591025301) (lf 134702591025301)) (node (lf 123160135041180) (lf 118756382998536) (lf 123160135041180) (lf 123160135041180)) (node (lf 3178821) (lf 1153052359779008582) (lf 3178821) (lf 3178821))) (node (node (lf 972861642219094152) (lf 774704905331245084) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 1130531059751780372) (lf 4094074909) (lf 4094074909)) (node (lf 7449927751) (lf 1153022669206519822) (lf 7449927751) (lf 7449927751)) (lf 3391869))) (node (node (node (lf 4765048839) (lf 1008905279020490804) (lf 4765048839) (lf 4765048839)) (node (lf 57727649128485) (lf 8265006128515753967656) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 129752774836272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443539636) (lf 2097368) (lf 16443539636) (lf 16443539636))) (node (node (lf 95117487743109) (lf 6641602564839673528336) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 8265105214304626065460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 138005220016238) (lf 135804116164759) (lf 135804116164759)) (node (lf 3522845) (lf 118760543928368) (lf 3522845) (lf 3522845))) (node (node (lf 99516339626131) (lf 7527055291976643887128) (lf 99516339626131) (lf 99516339626131)) (node (lf 466997) (lf 137998104920076) (lf 466997) (lf 466997)) (node (lf 15101305049) (lf 1062968268442927112) (lf 15101305049) (lf 15101305049)) (node (lf 3440973) (lf 1153055660864077932) (lf 3440973) (lf 3440973))) (node (node (lf 85837127663780156267462668) (lf 864776895999770652) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187618913452080) (lf 138005219295254) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 62129453998121) (lf 972868788909555732) (lf 62129453998121) (lf 62129453998121)) (lf 711647910458277904))) (node (node (node (lf 79790579942186610048679940) (lf 112157702848579) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 783720900679024684) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480269) (lf 140754334187576) (lf 15906480269) (lf 15906480269)) (node (lf 208914457788476) (lf 828752495148138532) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 9961448974183116652550) (lf 8264952072126085890064) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62126769446957) (lf 8265060189303468556360) (lf 62126769446957) (lf 62126769446957)) (node (lf 761883) (lf 1107963582785634312) (lf 761883) (lf 761883)) (node (lf 3309863) (lf 135254427238456) (lf 3309863) (lf 3309863))) (node (node (lf 47830836371475) (lf 900803493995544600) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288604825) (lf 698140415144149006) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892547) (lf 90169349013516) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 303139) (lf 6641584558137745408030) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 15838961772) (lf 1630403) (lf 1630403)) (node (lf 7315742765) (lf 129752439291926) (lf 7315742765) (lf 7315742765)) (lf 864774695634100248))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008889885857701912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 7527046288075924013086) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 2056438) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315497005) (lf 1153052356557783062) (lf 7315497005) (lf 7315497005))) (node (node (lf 79791760605869320014209028) (lf 123152819290147) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118005452542083208) (lf 810742498443296812) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663119) (lf 1044942876092203076) (lf 1663119) (lf 1663119)) (node (lf 25636487262) (lf 8560118002699601379364) (lf 25636487262) (lf 25636487262))) (node (node (lf 96216999387271) (lf 864770300809052176) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446929) (lf 1008918473160163404) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827037) (lf 7305577260705321746440) (lf 1827037) (lf 1827037)) (node (lf 3457325) (lf 140753998643256) (lf 3457325) (lf 3457325))) (node (node (lf 118208171548823) (lf 8265060162915189489688) (lf 118208171548823) (lf 118208171548823)) (node (lf 499763) (lf 1130494775464869902) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 86867056287774) (lf 4630585349) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 864777997390446622) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 137999849750566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 13288128560) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7379382255801213173892) (lf 6198808649475800924176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90673421238059478307651596) (lf 7379562416274619760686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123158994157712) (lf 1130533262130511942) (lf 123158994157712) (lf 123158994157712)) (node (lf 3482023) (lf 1044926379994775590) (lf 3482023) (lf 3482023))) (node (node (lf 26939175854089) (lf 7084252369413516525592) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864341) (lf 137997836484616) (lf 64325255864341) (lf 64325255864341)) (node (lf 794717) (lf 17180983304) (lf 794717) (lf 794717)) (node (lf 3440955) (lf 140753998741572) (lf 3440955) (lf 3440955))) (node (node (lf 1261038683667202056) (lf 756690504942682140) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056371) (lf 16845537300) (lf 2056371) (lf 2056371)) (node (lf 15638241445) (lf 108861181181966) (lf 15638241445) (lf 15638241445)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 94563637682220) (lf 13221798021) (lf 13221798021)) (node (lf 26940786663461) (lf 8264916056523206393896) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 101158828245019) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852679253) (lf 129755526299716) (lf 7852679253) (lf 7852679253))) (node (node (lf 42334217707533) (lf 711647911599128592) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 864790092018352180) (lf 61026049777679) (lf 61026049777679)) (node (lf 1540282755446358038) (lf 1071984265065775208) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3457297) (lf 9003056034351061729318) (lf 3457297) (lf 3457297))) (node (node (lf 7748434236364146507923) (lf 7527028270378879615000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 140747891343368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778271) (lf 1153022668803866632) (lf 778271) (lf 778271)) (node (lf 3162439) (lf 135255501242472) (lf 3162439) (lf 3162439))) (node (node (lf 237595) (lf 8264925057125391384604) (lf 237595) (lf 237595)) (node (lf 12953559221) (lf 10403102742) (lf 12953559221) (lf 12953559221)) (node (lf 15638257863) (lf 140751985033230) (lf 15638257863) (lf 15638257863)) (lf 3539325))) (node (node (node (lf 10134610055) (lf 1008911880586788928) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128457) (lf 8265060171711282511912) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246155) (lf 17181138992) (lf 15772246155) (lf 15772246155)) (node (lf 135805928259798) (lf 16510713964) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 95118293049477) (lf 8264916043329066860560) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 7896107289032050409536) (lf 62125695688749) (lf 62125695688749)) (node (lf 9076770979996205891734) (lf 17181925622) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3490079) (lf 130856380121136) (lf 3490079) (lf 3490079))) (node (node (lf 6641530511650192507012) (lf 7084360455804573614104) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 466985) (lf 118757658820620) (lf 466985) (lf 466985)) (node (lf 876645) (lf 9003074032256896827400) (lf 876645) (lf 876645)) (lf 3424597)) (node (node (lf 8117414155484147122316) (lf 7896107269240841109532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 1269808) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108541542568) (lf 8707754996888236507156) (lf 128108541542568) (lf 128108541542568)) (lf 900799095143686160)))) (node (node (node (node (lf 1335429) (lf 878296495806578716) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 7379481342685233922078) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026932878649893058) (lf 90170355744804) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307833233580) (lf 14496858148) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 92919001325703) (lf 5829855753602429288464) (lf 92919001325703) (lf 92919001325703)) (node (lf 3154485291) (lf 7527172396562072010796) (lf 3154485291) (lf 3154485291)) (node (lf 1958031) (lf 1071964473856475204) (lf 1958031) (lf 1958031)) (node (lf 17248813248) (lf 8707755005684329529380) (lf 17248813248) (lf 17248813248))) (node (node (lf 11745239183) (lf 900799097828081680) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 123152819290196) (lf 1466419) (lf 1466419)) (node (lf 1810587) (lf 6124994647185017716744) (lf 1810587) (lf 1810587)) (node (lf 3211569) (lf 1044953873959944260) (lf 3211569) (lf 3211569))) (node (node (lf 711652314142883974) (lf 8265105198911463276568) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1414163271698956314) (lf 1130512367651176462) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 7315726437) (lf 1153012773467504652) (lf 7315726437) (lf 7315726437)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 878296496611885096) (lf 2483200005) (lf 2483200005)) (node (lf 3154452519) (lf 900806794409476126) (lf 3154452519) (lf 3154452519)) (node (lf 57729259986953) (lf 1130512369261789222) (lf 57729259986953) (lf 57729259986953)) (node (lf 13577312605488510992432) (lf 15972810800) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7379454317793767399556) (lf 7084252365015470014480) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877763674276) (lf 864786793483468846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 1130537660177088582) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1153022670817132582) (lf 3178761) (lf 3178761))) (node (node (lf 1225005488064790536) (lf 702645112269930520) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 101716973740197) (lf 891797947497889800) (lf 101716973740197) (lf 101716973740197)) (node (lf 6241820701) (lf 8781388844198808289288) (lf 6241820701) (lf 6241820701)) (node (lf 3375425) (lf 1098997069622706246) (lf 3375425) (lf 3375425))) (node (node (lf 119307280507017) (lf 6641602571436743295004) (lf 119307280507017) (lf 119307280507017)) (node (lf 9224227824150015983770) (lf 85222083657748) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 16509943822) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 900827139535339566) (lf 1543577607) (lf 1543577607)) (node (lf 31339370061863) (lf 8264925063722461151272) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107668906181) (lf 138001863180336) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564533) (lf 127556637229126) (lf 7852564533) (lf 7852564533))) (node (node (lf 80999653353768227677749252) (lf 6420223621556246741008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328842871013425166) (lf 900818889037381684) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 122610110881991) (lf 138005219967080) (lf 122610110881991) (lf 122610110881991)) (node (lf 3424537) (lf 1153052357631524902) (lf 3424537) (lf 3424537))) (node (node (lf 29139004497941) (lf 6420241640352802766872) (lf 29139004497941) (lf 29139004497941)) (node (lf 1396146674166186006) (lf 1130484879725854732) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1827031) (lf 972886380290555912) (lf 1827031) (lf 1827031)) (node (lf 3342663) (lf 140753462034542) (lf 3342663) (lf 3342663))) (node (node (lf 1302683) (lf 7527082315773431414812) (lf 1302683) (lf 1302683)) (node (lf 12685058205) (lf 882790749182656534) (lf 12685058205) (lf 12685058205)) (node (lf 16040911015) (lf 9932505108) (lf 16040911015) (lf 16040911015)) (lf 3441023))) (node (node (node (lf 13355901063) (lf 918844280247222339) (lf 13355901063) (lf 13355901063)) (node (lf 92919941079177) (lf 8265105207707556298792) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625468941) (lf 138003206307896) (lf 59929625468941) (lf 59929625468941)) (node (lf 25233784888) (lf 2097398) (lf 25233784888) (lf 25233784888))) (node (node (lf 7527046280383705464964) (lf 7527055287578597376016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 8265060184905422045248) (lf 35737416622097) (lf 35737416622097)) (node (lf 123709622509721) (lf 78074452492296) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227941) (lf 140753058463792) (lf 3227941) (lf 3227941))) (node (node (lf 810733704834072708) (lf 8264952076524132401176) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825639465) (lf 1062934733606715404) (lf 3825639465) (lf 3825639465)) (node (lf 1892581) (lf 1153052355618258952) (lf 1892581) (lf 1892581)) (lf 3490135)) (node (node (lf 1288081172555055118) (lf 8265060165114212745244) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 140750441922744) (lf 16845930564) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108407095464) (lf 1098997066267262996) (lf 128108407095464) (lf 128108407095464)) (lf 79170474893328)))) (node (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 7379508364282998194206) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 1130512369127571492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307430383788) (lf 11140464678) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 92919001325701) (lf 6641512492847125954576) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745452171) (lf 918828887621337132) (lf 11745452171) (lf 11745452171)) (node (lf 1843405) (lf 135253084823620) (lf 1843405) (lf 1843405)) (node (lf 3187075) (lf 1153030367264423972) (lf 3187075) (lf 3187075))) (node (node (lf 96217938911367) (lf 1008885487811330064) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 698136016694919176) (lf 12148170899) (lf 12148170899)) (node (lf 1728715) (lf 101164197019656) (lf 1728715) (lf 1728715)) (node (lf 3424565) (lf 135254427336772) (lf 3424565) (lf 3424565))) (node (node (lf 963857191877664902) (lf 6641539521041959993372) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1548443) (lf 1130531059349127182) (lf 1548443) (lf 1548443)) (node (lf 7315693637) (lf 1062968268711362572) (lf 7315693637) (lf 7315693637)) (lf 3195245))) (node (node (node (lf 10000343173) (lf 783720904101576748) (lf 10000343173) (lf 10000343173)) (node (lf 96218610196615) (lf 1008893184392724510) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237857281671176) (lf 1130531060959739942) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16577896691) (lf 14497022008) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 8264843985735028801552) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763625100) (lf 900815590502498350) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 64327135043605) (lf 138004280311912) (lf 64327135043605) (lf 64327135043605)) (node (lf 3326217) (lf 1107993271613292582) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 6641539518842936737816) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447573) (lf 1044920334828765192) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305037) (lf 972868788104249352) (lf 15101305037) (lf 15101305037)) (node (lf 3506497) (lf 1153049061244076102) (lf 3506497) (lf 3506497))) (node (node (lf 119309428007061) (lf 774704903452196892) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575901) (lf 1130512368053829652) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 1153012773601722382) (lf 7449944167) (lf 7449944167)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 900827139937992756) (lf 2617368583) (lf 2617368583)) (node (lf 57727112241161) (lf 8264952085320225423400) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 16846094384) (lf 14564270217) (lf 14564270217)) (node (lf 134706416615604) (lf 15973679214) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 112709673787531) (lf 8264898028930557345808) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780147877691534) (lf 918833287546896436) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804250415255) (lf 1099008061853302892) (lf 135804250415255) (lf 135804250415255)) (node (lf 3440925) (lf 118760409694256) (lf 3440925) (lf 3440925))) (node (node (lf 83418980840614172431630340) (lf 8264916047727113371672) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 747682759690207244) (lf 4362543157) (lf 4362543157)) (node (lf 193520556818524) (lf 1107994369111670792) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293515) (lf 1153055660595642472) (lf 3293515) (lf 3293515))) (node (node (lf 10478164980977407000588) (lf 810733702350274588) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 138003206029334) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 134150351650836) (lf 1908841) (lf 1908841)) (lf 107214463729699))) (node (node (node (lf 22541666230281) (lf 109964249923656) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 7379481350381815316524) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758980293) (lf 1130534360702631992) (lf 13758980293) (lf 13758980293)) (node (lf 208914994790492) (lf 8560036937906308562980) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1171471) (lf 7379508356586416799760) (lf 1171471) (lf 1171471)) (node (lf 26941055115281) (lf 8265105220901695832128) (lf 26941055115281) (lf 26941055115281)) (node (lf 123159866572952) (lf 8707502788712033533960) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162407) (lf 17181884464) (lf 3162407) (lf 3162407))) (node (node (lf 2080579607) (lf 864774696976515096) (lf 2080579607) (lf 2080579607)) (node (lf 106115288703145) (lf 1130537656284774412) (lf 106115288703145) (lf 106115288703145)) (node (lf 1876131) (lf 81373255860236) (lf 1876131) (lf 1876131)) (lf 3539291)) (node (node (lf 999903581552459926) (lf 8265105201110486532124) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 2056408) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 10066722838) (lf 15906726059) (lf 15906726059)) (lf 702645109250031640)))) (node (node (node (node (lf 1089541) (lf 85769423708188) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 7379562407478526738462) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504384708614) (lf 1071946881670430756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503521126143666995246) (lf 127554489745446) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110511187435657) (lf 684626313834856464) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 94565516869676) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843345) (lf 138003206422598) (lf 1843345) (lf 1843345)) (node (lf 3260675) (lf 1153051257985663012) (lf 3260675) (lf 3260675))) (node (node (lf 6420178585566483398790) (lf 5829873772398985314328) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 738675560167014408) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 127552476479496) (lf 1663131) (lf 1663131)) (node (lf 3473719) (lf 1153049061109858372) (lf 3473719) (lf 3473719))) (node (node (lf 31337759301641) (lf 711654508668895260) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 1130537656418992142) (lf 1564827) (lf 1564827)) (node (lf 6778560549) (lf 90169483231246) (lf 6778560549) (lf 6778560549)) (lf 3244399))) (node (node (node (lf 11074117765) (lf 900827139401121836) (lf 11074117765) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 6641602578033813061672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270279) (lf 1130537658029604902) (lf 14564270279) (lf 14564270279)) (node (lf 16309182643) (lf 17181376568) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 6420178585559972954128) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 8265105211006091182126) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308434414017740820) (lf 138005085618292) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162383) (lf 8781541983078813581350) (lf 3162383) (lf 3162383))) (node (node (lf 10134659219) (lf 711652309645639704) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 1071941932593037320) (lf 134702859460757) (lf 134702859460757)) (node (lf 794719) (lf 1044909887320358920) (lf 794719) (lf 794719)) (node (lf 3195205) (lf 1153055658313941062) (lf 3195205) (lf 3195205))) (node (node (lf 972878684850667668) (lf 6641611578635998052380) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499765) (lf 1062934734143586324) (lf 499765) (lf 499765)) (node (lf 7449927719) (lf 1153029266276384782) (lf 7449927719) (lf 7449927719)) (lf 3416479))) (node (node (node (lf 9597689991) (lf 900825483422752832) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999397) (lf 7527172394363048755240) (lf 57728185999397) (lf 57728185999397)) (node (lf 7181279307) (lf 138004547862576) (lf 7181279307) (lf 7181279307)) (node (lf 16577872102) (lf 129757942218856) (lf 16577872102) (lf 16577872102))) (node (node (lf 112709673787525) (lf 7084324422609508073488) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 963869283820683316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 140753461534830) (lf 135804116066455) (lf 135804116066455)) (node (lf 3359007) (lf 1062958370958917680) (lf 3359007) (lf 3359007))) (node (node (lf 86321931657349) (lf 783709903683698712) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543145) (lf 828747552983023628) (lf 4362543145) (lf 4362543145)) (node (lf 17248821469) (lf 1071975467697684488) (lf 17248821469) (lf 17248821469)) (node (lf 3457357) (lf 1153055660998295662) (lf 3457357) (lf 3457357))) (node (node (lf 846763051944411276) (lf 8265006121918684200988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223011896) (lf 11007123492) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047028777) (lf 118757188304916) (lf 7047028777) (lf 7047028777)) (lf 756694357259911184))) (node (node (node (lf 79791760533807327459983364) (lf 117653516222531) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160329) (lf 7379508371979579588652) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886822541) (lf 891820488761327684) (lf 130305886822541) (lf 130305886822541)) (node (lf 1711431637323710524) (lf 118758262046756) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 87420906365067) (lf 7379562399781945344016) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672337) (lf 918844282663174216) (lf 62125695672337) (lf 62125695672337)) (node (lf 778315) (lf 1152999579059339272) (lf 778315) (lf 778315)) (node (lf 3326247) (lf 140751985377336) (lf 3326247) (lf 3326247))) (node (node (lf 5838725143) (lf 8265042148516679974936) (lf 5838725143) (lf 5838725143)) (node (lf 105565532881064) (lf 10403037198) (lf 105565532881064) (lf 105565532881064)) (node (lf 1892515) (lf 9395634188) (lf 1892515) (lf 1892515)) (lf 3514795)) (node (node (lf 319523) (lf 756691604454309918) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 16846258284) (lf 1663171) (lf 1663171)) (node (lf 7584194637) (lf 130851950936086) (lf 7584194637) (lf 7584194637)) (lf 900803493190197272))))))
set_option maxRecDepth 524288 in
private def p26835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1694845441587f6010420a47238f961c8c1c7443b8b8e10ea844c1ff04a24222851c5a1010942860da909f806e029a7e8c2071fa142760d480aaa137168c810473f87f61052386c0fd0d861d2a043c73f0f72017404346f78e1a1bda84bc51709c10cde1fd8041212d0cc619b8331075d41ae2f88608888b171c1fe844520d542662be857f00394216842874ca12f11fc209443b8b4a10ea7ffc3fd0b8a11147ff50958b7a187a849c5bd08354246029841a8f0b1ee43c2856c8483081c120508f8b4a17aa32dc33d0cb5021e3a48f50810b17d43084001810a0004043443b88761792846c3f3004e102a845c3fb211541ee83d860ca06340c439f508b808a422a802c5c92009422e2278414a1130af411a50878986198a274c4e90dfd42163bc86fca107172c3d590818b021892268c4d1099b1334290507fa0321e2a83ec2bf046941ee2c0865489d31cb43a7841a89cf139c28884e8a0f318dc2d7858a88a316bc2284f8787f63e1a35ac7790d6941de0d78061015541d62e88065084d41ce01a813120a141c62d185eaa0df06540c9800d021a029a836c6fb0d871ebc361506b89aa109a834c00d0012063a1a5c27f08b602b21a3c34b07260d1a7e8c0711fa1197622585a50bc9065e71b81a11ba5064e0cb801503251966102803f0445185e32e85730cb1184e30b85710c25419e29880c707de181c15390658f861c1e3d68706a0c716cc11550618bea1892075c0b501d507e61cb83910a9a07e282fc1130039090e1eb8242a0bb24e41ab8936a0b7162400e50598ade415e2b886248f231cb43c846978d2e1e2a108c1fd00560a8c1085055827e05b2829c0b5023d414605a80ee8ccb18dc32d46618cc215ec332504f840e174c121504d872a0e741f6472b8faa0e3c39d872aa0970d4c824c7cf0e3b1ed438e4fdb87ae3f6a0f2c1cd03c9411e05a80eca08b074c0e680eca0870824149801ca05b014c816504187a60fa23a3c6af0d2f1a5c3a3841a9ea3170420dc3f50835103e1fd840e9dfb3d443348efca07f014402e8d54a07b0e5c1d482aca07701140b45039840e173c2c550379f061aba81ac64d0c9623ea819c0810ddb1bb4818c7b90d611c463d78710a05f178411a8f830f151c363db870ca05b0fd420d80810e8e1edc357502b8c9a192c52a50298972409e3e087678f6a1d9a228c3fb08a200ec20a50258b1619cc31d8520a047113c2f250218b86179a3bec77d0aa9407e1db83de8f671f0433686a58d4a1eca80ec3b90cf110261f98408a0371bac80cc7b70e8d405e0fe8210a02b01840535013877e19e2808c5c30bc9403e14880bb023d3de609f816881eb061c2a881fa81e303c400580f487e307240bb81ec87df0f0c303867c83ef073c0fb41718a6217fc7bc416b82d600340b840af87e20e441f740ad815e0024056500d808a1042805c4af0d3712342714699800e1a6c34c477b9ee21dea367c7b50d9d40262d2840ea00f169c13885e8a00b081c13a8240a00716541084e278252014c0268e269fdf0ff47f75001891636b27ffc4d3084d3ff61dc83e09ff30fec7fc4ffb87f60814023801c9ff3105c24a84148f3b1edc3ce44898906122426d85209fef2e745cd85209feb3fc43c64ff38b66011c20947438ef21d0a7f8c7b90dd93fbe26a843f084d3fb60a083ae8deb134c33146a38d461bd205ec1d301791e0606280c713791aae246848b05b9155e37485570d561e027f5c61905b93fa62e982409fcf081c1214fe5828a063a7f1c13f031d3d8e29c8f629fc312346284fdf85220b727eec37d1f61389e6d1848d1c4d3f6e2a981cf023a07e27e7c1cd1f9d3f6610385d504853f5e1e583ec9f9b1d0435ec7af0d791e860e68fcc8d971e8436547998f5e1e627eac6370ca91c6635587189fa71ee439f4fd18baa0902382c7bf0e091dbe3bf876e8edb1a943b64fcf8a763f361e581e49f971d0c3bc86f29f930f247d54f658a763d927e3c7170f6a1b5a7e2c2910fd13f0e32683bf0cf53f062fa860e8f4f1e9c3184fbf8e2e1ed43e04fbd85220b627ddc5c50bc93ee62b7865e8bdf394c3348e368bdb17b42b785ee9f6f1b6c3e247c9817e17ec7d547ab8b96197a3d3c7c90f961e9a353c6a70f553e6e1e08f9a9f6b3dc43dd4fb38f7a3e9a7d8c3c907d13e9e1de8fa69f5f0df41f44f6b86f23daa7d6c20904160eba7d5c29105653ea60de833103811ab6356871b06a53e9e29a864d0cf53e967ca83de9f471cc436ac7bf0da91b267ca83dc8d531aa436447e9842a0f341564117822e07e21ffc3ff080214823f2c7e90fca00727d0c4ab09793dde25584c68c673ddc3194f9f860e0f827cec601054d3e6e29a86010cf93e6614883cd075d3e5e0e3853503b13e563de8730895312a42904f93879e3e460b081e29f1f07940f083cf02d93e361178e169f170c441a94f898a6a19ea7c3c5af08293e163758f838f6e1bda7c0c0f91b453dfe3ea83dd0e731aac39c47838d2e1e0c2b6470b8f5a1c2a166c2cd0f4e1c263e587089efb04fc00e4f7b839e07e2143c21b050d3de6318867d1eef1ea43dec7bf0f793dd639786df8f961b7a7b9c7d30dcf1dfc3734f718f961f227b7c0bf05653db61bb8f6b878e0fa27b4c3cd055d3d9e3e487cb0e5d3d960e680e91ec70f440f246db8d521b6a0f1c1cd03c517e62fc83a90a41) (q (ReplayFast.packedGroup 6 0x46461d182aea31f0fa48c6c39d055d462e296864b0cf546263258f88a30f3ed433d51858cda460e35287cea3031d9c25c517f87a60fb28bec5391d0d45ee1888722a2e345c4239517982163a028bbc37d015d45d67da8684a2e71a943e051718ebe1b628b7c76f0fa51cb639687c4a2db1f043528670a2d703840f251698daa1b328b3c5ab22cb0ab48b1c2950c1945862c0860ca2bf010c111515d8a721e828adc53903c945662cf9106a2af00e41135155809a049c03e4f7d80ce3df28a9c5c10469454688381292065453e0a0820aa29b01a486c514b804a04a4819913aa29315440fb4e278106389c00047b9896e1ee220ac5b308921052161c595004a013435886af1fe23e0c3b082130eee437418883bb0586451e3918703054d447e021911ea28b15447bd51438852179231cc639041545060368240a27f0104208513d824e40b2168c2d305a144ee2ca9106a27316e42178025226f16548965135804240b2899c027010544c62ca85b70c5643d488350c180420134860512f88921cfa896c791010144ae2d980470e7d44a624184cf899e132429050df8082437a365c6cb0425449e21c8414a24b16942258414a247009c816512188d23fba83ec5bf20f9447e13d85a7223b0ce4114511b8b7e1dca88bc325222d44662d185e4a22716fc01081232225445e2ce8212a22b112c2f446cb8d96055a889c2c70102444681b8234a21f11542f6510d8baa08fa885c1af202941fe83f841aa213015c882510780560a7480b51058162049473851038b6208a2880c50709c943fe1e68faaa1fb060c0a350fb84a60af452650f98b4e089a87bc3d31ed943d67f8878d0bc143ce02e85c120f943c62d98228a1df0f241f490ed873a0aca875c5b3044d43a601d8410a1cf01840d680a4a1cb00e411150e39fe2084a378c55303ed1b2e36586f0a1c305841e7853b03c5437e23d8410a1bb16ec12b8234a1b7170402e82bf0f95436616a870d8b9e3f9a02cc059201a0b0438642d185a20eba86bc5790c1943561ea83ec9f9b165c058802d054203447e684088f7f0f543df50d38b8642e62d085e6a15f16ac20b43eb87a60faa849d0191ea11dc62fa87708f73166c20545678f121bec2b387b8a113164c3c45079857a08d234ec69d01f939c615e8e708bd717142f54e878796078a73ec3d503e539ce18b814684ab09547438e7304a639f234ec6c30d3941be2a681f4a0db169439f4c17982a305c290506b8aa607d2833c6a10df9418e811859300621e347e9840aa05f015c15e85bb0469408e2c985e08f971f2c7a850038b56104a7cec0d300393e3e7a885c1057a1f2a740c54d1ef539de29c81e09ce303f483682348f971d3c37f823484ab0954740824f1ced095612a82651ce1001e36580068f7f154c7bd47b98f3e187a3dbc5d506391ed62e9865e8f5b019c8374793839a3e3a3c4c5bb205d1e1e2c790ae8eff0f0c83345f98cea17e23bcc3c31f3917be2f78e588eef013485c47758c5241aa3b9c05121111dc61fd90788ec307f480146818a861a0239dc5a5204507660e381d883d707240f541ef839207ba109c1fd0425076e0e381da83bb071c0ee41d7838e075a206c3f3081907b60e481ec883b0fd420e423583fe08d208bc3d7022d107e1fa841e8dd31cec37446dd8e761b72059c77f01651cb63bf87608da31dfc36846b78e5a1ada230c77908c11a863bc86a08e9b1de43a6475f8f5a1d7a3aac7ad0ea91c063d687008d8f1eb436347538f6a1d4a38bc7b50e2d17ce3df85f28e4b1efc392469f8f7e1a7a3adc7bf0eb51c9e3e587268e371f2c38d46bb8f721aea34ac7b70d2917ce3c985f28adb1e242b647578f0e15b2282c7770a091ca63ba85048e4f1dc428247258ee61412230c75708c10e3e393838e8d731ca41c7469f8e4a0e3a059c6b90165001e34f80068d3b1a7400346958d2a001a350c6a1000d403602c9092869706e41a54243840e090a804c20520c508462cc82109ea301747a840f5839e03d2803c3fb20193ec61e98fb09fdf0fec8044f6380de3fba320c5c9200d12ce0e68f62828f07440a344278ce6190214cc209053108fe103823e847b081c11e41df839a077a0f0c1cd03c1079e0e681e6845708141154229840a08a2112c2050449089e10282268477081c11d441187f6104220bc3fb082d0c761fe84268417082c18e4401880212ca111c205044507d60e781f483f7073c0fd41f3839e07ca7c4c3c51f11104e1fd8412a1a301b47f447af8ba21eba802c06d2009433e0388fd89fe70fec7f942b783020072158c2b1072a0ada866c0b101f940be129902ea0eb111c1fe84d320e90cde2d583368dff1cb437f50af84ca42ba865c50909c140be0ff82bf0c5640ba274c5b909d143262dc8696a0ff41fc2f050c78a2e13aa862c2070ba608f27f4c2071fd11d963df8764a18707fc163823488170fcc20550c18246020285fc06d209d42f62dc841aa177045400e507d83fe41f285cc5bb211142de2c985b70c56178285ac1290101196e31b85af0cb542ce2fa860c8f231adc3c885e0a1631e4435b50af8c5a1782853c1b3214d42b681b807c888b01bc22247af87fa01bc26f84268f2f1ee43cb46bf8f6e1afa3cfc7af0f3d41ae150859708da41aa855c6f7061942a60da90a7806e02aa852c61f0f4b1bfc39687a4a117) (ReplayFast.packedGroup 6 0x43e440682051ff6497c00e848107fa49945ab8b4b16c22d8c02b8f8f085610b45b5827d162549961509265106d20361cf839707520acc929848f05ae2efc28f81d10a1e074c93182a1101a20dc00e83fb09024996421846d18520af45c5526396ae2d2c5aa82bd053e20da406c39f072e0ea41599253091e0b5c5df82a1106e498c40684990fc20bcc425480d839a0a844068577108611b406287e1093a104c425862d190d498e15088370afe15dc42582f30fc2498624e85e4a1f3494c0e881d321f20a8441b82ed109a212c00e525f83a2074c92f50f9848a2d5c123825316aa43e45b5525f844e08142ba801c908707440e98843108a007292ed25d048e096c590525d981a094458f5255a4aa09741298c0ca4ab306c1238c34977f0e5c1d482b324a607440e98c39177e00741028c1d048e4954645848b194a17045b78205183a0a7441681cd101a00ac2bb925d1086104c06284290fc240b40508b3aa4bb2dbc1028c1d053a126424787e1024a2e6292acc39040a30741238b6f22b21bac7c192550916329292ac5c100ba49525dfc39707520acc9298c3916de0fec1fe8c8b194a00b42e0805d177e307414e859f048e405c3758f8324ab41e42478b98977f30e41fe8ca50b820fec645802d0aea089c1158245177e330c13e8b3b025210b48164bbf848a30e41fe8ca500ba17041fd8c8b08562efc92a874d0835495602e85c103a6073c37e902f046a2e6415c8cd7826a047a5dfc3fb19160ff4652842b0bae091461c805d005a2cec144812906720cec0408bbf19ae1ac47e987b8a4a7147c0e8850f03a6081c00e83fb07fa15d4240925516de322c652802d24a63074113824504de09c459d8cc3025210c492dc5b92059494e1fd8c8b005a15d42e781cd053a211440780c524b2330c417824504b617a422c8b3a905f0fec645859f053a00b41fe8ca5105e09dc59d842d24a549663f183fd194a0fec645842b04ba1d8441f882f0de6028435a8b3b24af014c04052558a1e147c1fd848124aa20e287ad0f50ec14956287851f07f6120414f88450bfe2132929c05322a120e62ba83fd07f620e4150884508da304c1138271190e18b4426483983a207345b08b6316aa165c113824504da09bc1388b5f16262dac013843100a618b42dc85e10f1e1ad40418199034205a45a6483783a2074c41c88370039494614f8b54a49f081c0e881d3249e09141338b13007200742ba8226a49f074c0e88ffb16c216dc103924d003a0ff42ba8b63044e10ac1379091162549360e981d11ff62d8400f803900862c4c5a6843120c6178425b878f16ea1ad42d8924b03422d7c1368224a497020c8aa8053169649262468b62844b0cec1125247819a076a104c209040e0b5a8fdc18b031a00723bdc53f038e14a43924297852e0b722aac53f23f61dec2aa52458aa2061c0fa52438aa2061c0fb45578aae07ba920cf710dbe1a1c0f7861901ee124a863c54f218e124a91fc3c10186076a91ec73107b948ee0b0834685bf153c211849285b70b7c1ce82daa43f0f3c90f51bd8d0a460c1b691bca4731ef48c452378a723e4a905c64d0786180433c87c10f861c5c383920aa46b3d9c34252338c3208b4918c3d305b11dfe14782e50efd48be2578146a45b0f4c7d7522b8e121c0a903c3bf240d48a6034823aa44f0a3c11782ca897b12f43e052258c361a1e2a38686a447176c17c8eeea443119405e521f82c2077a90ec5ad044d46ee0a491baa4370f4c7b550818af6420290cc5310cf9451e14791468e570c443958684a42f08dc1c1463b8c7610028a7c63d229d48561e3917ea4271ecc7c452118cda460c3424feb81ee3faa907c7230e060a92906c06d04753a167428ef10b5a08927dfcfbf0655482e17c820f054a0e3419552098c361a0a903c3110c9a0d74195866b06a208342eb822d05054816188835d0655404e3269012a407038c7e75201851e0b9c15343ef8a620fba25ec7670979040e23281028d431a843ab51ff8a861a128fec291021e0b5a8cdc7c723111ea632691de8f4f1e9c31884ff23361ea28fdc53f0d0947e61e880e103be05640af8089013a410c8e651f78a8a45d48c451ef81ba47ba8fac215068147ce2e485e4a3e3186c34351ef81aa0072081c103017947b62d5873e8ed71b2433d47198e321daa8f5c31123d3194c8e351e78a8e1a128b9c52d0cda45cc33d51e587ba478e7ca867c8e5b1cb423851e18a7212cc0f1803d01b2056400e51df8622471a8eec22d06a1471e1df91c6a3b70d4c38e86e2a3b3173c11e51d78a72078a8eac06905b9474e34291830cd547461e8853922d5473607091cca39f1eec7e151cd83be0acc156815f2391472e15691c98b5a08a28e3c32d0e2e1f0433d51c586fa023c0e051c3878a14d42fd867ca38308541a151bf879245fa8dec6510cd946ee3218344a37308bc1a851b781c2077a8dac311045e0d4438e87cf0d0946ce2a484ef0ac546c63e687bd1f12192c58151af8c361e9a8d6c4ef2357108c0c484e6a2c315cc8b051a98a96158a8d3c64b0c9a2b2a8d2cf890c9625f238fc70b0e3d468e1b486850c9646128d0c52d1f85467e19e8616a33b17fc3d3c7a70d0d466e3ad8474a33318047cd906505491ae6188822f0d721c2c165517987ae45e28cbc6851ee607ba8cac14f03b1464e3e687bd1f85))) (q (q (ReplayFast.packedGroup 6 0x1e5e59f8039183d1d362cb801f039a0a7c80b86eb0dde1bcc3ce87990e861d345b88b3f08da00dc4da8a450fc610323a6c5f10c52187c3ba85bd24911c4e7f8870e8aaf155c023803b163d155e5958039182511be1d4839f01420b6416e82b90056007c2ab882108de166480b86eb0dde1e743888713061a18b43148cc716e217242468ca900a645442168cbb0e76323a389c3a9073e0ae40948b710d5617c4314861f0b7a2d8a2abc3a9073e028416c82dd057200ac1cb82b30a3e074428781d31ff612042ab812916e220e435585f10c522d8c2de80530c3e106c3a687a28aaf010c0e981d11ff60ae400f81cf0aae203c314883710720a84186870f0e261e5c35a877500fa2ecc0cc819b107741a45e7483996c210b492448378c52074c0e88ffb01021ac435786b31fa64064388830d05422d845a685970f722d9c5ba924f16d609c42e4845520e1203e5b88c8f054211b4522821b04da2a041ae8c748aaf074c0e88ffb00a649242ab848d1951155e31482a1061a1c3c3cb87750a83123463f446f803e147c28a850f0a3620845aa8c1f025218a4186870f0e261e5c35a8775182601145d4832308de01f2191c1d1039e06640cd818f17910286050832317bd1116094801f0a3e1454287851b0a820204029804f182e2f242228c188a8304a400f851f0a2a143c28d81a122aa01f45c1846f80a6123460b41a18342067c5d48c19179201142228c13085a3052191c80f01420c8c122925d04b6097411f85c9166d0c8e4078b1d0646028460085f1104218a42cc82110dde1e64304846f0e2220bc0948821072e0ea415988e9039e283424f8aa10a82155a191c80f072e0ea4159802b0142300431488210a1e145428f851b0bf2007c5aa8b130b32096c80b86eb1f0620dc1918b5700a241f2191c5f10c522d542cc801f04b6405c7f8878d0dd607f40078011072e0e9441c8b6b0b9209d45af832316c20fcc41d87830c6a162c2d18b7506860c94543483b8b7a2de45b18fff16cd0c8e5af8b5503fa003c0088397074a01142d28b4d0682162c1918635107629cc30e8782907316dc2f0842f219e2d8a41bc39707520acc524480f901e2d4a408c1d3039e335a407c50f0a3e00ac01d8481072e0ea415980a1180218a441081d3039e203c40882110dde1e643888775105e335c5c5482f8582049418648118076074c0e78c1308da29e452282c1012a047c5c1480f807618a4408880f18252046122803b04ba091c408846d190e1f8461448118c522a6a3f1c097178205444aa40a1814230023f0c5c9047d0286287851f03a607447fd8481005600e41cb83a9056617c431487e10fc62d84589859701422d5c11f85b50b922dac133924c8143094405047e38c520a843f1880f88da2a6a3f1c2a10c522cac3f18c29047e1724643826714911f8e15f825114791f8631480430072074c0e88ffb003e091410d87e105421f8c5958bb30252203c61482bf0b7e014418686f70469203e12281d303a23fec136827118d2321c0d085b70fda1e1c8588e268fdb10bc8678c7e8fc70a840e6846d0b2e1dd453c89b515021e6c15f8743081210340aa8bab163209c42188bba8fc3091431485f10072074c0e88ffb16c22c4c2cb80a116ae09c45b585b72499028615f85bf00a2429411a402b872e0ea4159851f03a20e7c28781d30fc200ac102820d1ff6497c050801d09021f8c3f682a110722dc45ab82d90c520afc42a47ed87fa143c28f8481075207341cf8b6f19a6322c65287ed05b230e415f8851019a20423f6c5bd005a091413782711676330c094842d00a6020431590b120451f8e5fe839707520acc287851f03a607440158ffb0902081400e80a1041a1f841cf883905b2212c438402b8fc20e5c1d482b303a20e7c0e987ed108a2084421802b05ba0b64103801d0fc6203c5b886291099203e1fd846d17d91f8e41081cd101e2dbc60e80c501961f8c92c8cc3026a20bc12d8b3a805720840e881d3039e20dc438884b19a6307415f82c1005630e45cc8207023e0074090857d24b208fc6618245105d212e41b884308da212c28f81d10a2a074c40b8207003a0ff4249484b83a2074c0e7811f093a317400e85771096104c5df4c5d87f621345dfc629191d21c641b81d103a62dbc5b88629057e2d5c103884d00392086410925116dd21163f687e1072e0ea4159851f03a20e7c28781d309020fec00e820705b2203440b88371042498c5b74821853a0a8460e4817902e0b0415e8c3a902f147c28a850f0a362e1415f8ff6901b074c0e7880c8fdb1f841cb83a90566147c0e8839f0a1e074c0e78c5d16b6318460787ed054612041fd801d040e0b646128837058e2e24406c499023d1f861cb83a90566147c0e8850f03a6203462e8b5b0142303c15187ed09020fec00e8207184a205c122848b0422314437585c100ba3e0c11a81cf1042123c24c8b8901f21f8240bc207184a15fc2bb882d049a445462c47ed981e0a8c0e881d3108611b462683fb003a081c2bb8c25082611342258b25050a092c41640a196b631741cb83a90566147c0e881cd0a1e074c1028ffb24be00742408c4d048a0ff42368597005a3144422881701861fb45df8871081202843a28b250d6e495a5dfc42b085a316413e8b24901b0e5c1d482b30a3e07441cf850f03a6494c5df848f05ae) (ReplayFast.packedGroup 6 0x3002224cbe7163a099c0078841004204a4224880f0e9a1e8c60c474d872e0ea415681cd091610fc3a689eb152a033424c8afe889316e402987910102306435a878f0bc2408c2c68c13089217e2420cbe704ce2d9c5aa8595004a1e6c5b185b900a641fa3cdcbe704ce122c5b8874d0b6e04842f090b10f3520e60c88bce906f496c407c2670a3e1454287851b182e452c8988051009a32a461690d917191f8e63f879118251e8e133914b2262013465d849117211e6e92580810332013c0c88b508f2f0084050479180a644e23a6c48d087e2f9c1d4839f05ba1d0c4768fd9102d1d0e093812916951cee02e87888e1f02c409280588e1b097489d4665891631fa32ec479010918d62fa90388c1307440e681688bf311e4207419183a2073c26a81908b2f014c0288c511fa230922abc24504d20984624911d181d15060e881d30b0e416a240c5ab0892104e23c841288df07440e99098864f168422a85e482971bb403e400f801e2f9a068c8e11366031454740a184ce496a007c00f17f900ae027819b00f9003e0078bf4802302c409280d0801f0e5c1d482b30056003c0088b1d014200ec5f6850f0a3e00ec240803700720a84236814b08da143c28f8481072e0e9422b848b151e2ed42158bbb0b8644641a48327069709fc887414b88ae122c547814b03432fc42158bf8829700e401b81a10b86052c83841a1839a26d41cb83a506921504540414b839a26d401b8039072e0e9404b827f12aa0d040a78a808143007c589803b007200dc5b0882116aa02845b5814b0b86116488c414b969a2d545b08397074a1d32050c5970c5a09743b08ff10f1a122c5b1842b0b721782008cb53001e00ac00f812900220684050814b091e2e520a5c0530c5a163c133842f0b7244b2050c05307ea04a4150801f01620d2c0508c87008e011460d8bbb03fa096c10886eb0dde1bcc34a86bd0d6a033c0a5807c814304a421680a0869718b42c78267085e16e43c890c08343007c245812905423284316826703421be4387830d0572123c5c6902f0e1a30b20d0c58f0a3e074428a850f0a36074c7e98ff10422305c7fd8c7f08da10c420440118022096c2cc91070de61ad4007802b003e122c0d091512182014c2478b8c83430e5c0d0825b0b32441c3758f830b860a841d482b3069610b4237865d190511be2e1846f0e76324a237c05304b6170c237910f04ea1cec61485c120f2123c5c5446f8a1e0e5c106851f074a0d0c2378325088a2a0439d848088df1cec634434b84b6166488386f30e86007c6568c9d0e7631fc236864b0819068612d8599220e1bbc35e85c302520a8400f85a303420344002914322a1068600f81a1089644820d0c46d0b4616642e185e504b610a4220915100a631fa008c00f054200ac1cb83a90566147c0e8850f03a600440d0834b1ff6010c2d3821b04f61204193846f08da199464b446f839a26d4540846f0a83055454b446f95020d745d843278a1e147c24081cd064e2a044da8a970ca605545e1432788da31a46498bb3064e11162ff8a8686970a8400f839707520acc6068051088a30841a585c30a3e143c237865d090111be3258a96888b091409485a30696170c32e85e5182610a42cb8409206202021a5c5c3069506860088129054201d4007839707520acc0d0925d119a170c28f850f149217fc52284810946423a0d0c46f001d0046007802b072e0ea4159801103421114237c5a7204111162e1823f0572098c1aa812905420e5c1d284450d66426c388834306120db451f41a18022003c2e18129054200ac00f8271091e2e0c05881a10d621aec068834b88da197460941a1809a098c00f808103424552008c01104e209d46084011801e170c00885a70bcd02862368fcc8023443c60c400f8056003c008839707520acc28f8515073e143c1d2851b0bf2028416c846f048a0d2c12d826704c618242a08c1f198e155c63a4609874a146c5aa8b6b16be155e2d385c91fd218222a0c50f0a3e00ac28a851b0bf20ea41cf80a105b211bc122834b04b6099c131855709020b7400f800f00220e5c15981290c6a1e5c23685408f2f0a8408788e28c6b18d464385970eea11b421687958f361d0c20446358b7a0fd415085f10b921e5c6088c690b4e165c3ba846d0b161e5442086350f051e5e2e483a50a363fa461185a70c13162c11284268aaf003c00883a50a36011c3cb8c1a869711bc12283a9073e028416c850f0a2a147c28d85f90056003c00883a506961824201855704ba2cdc3cbc5c90b4a3fa42c58427089641c2304c34b1626028460086290be20ae459587750f2a1e7484a879686970ea41cf80a105ba043c015803b08de3004304855704ba09646438c690696320a304c3a9073e028401580391042143c28f80370c5217c423782d905720e5c15985150a3618245aa87750f2a1e7430f85bd0d56305a304c629048a0e5c1d2825d0c1211b45b58b4d08b21724838874d96ea0d2425b8329150518262cb85f10c121e543ce861f0b6a0902237c0a10056007c237874d0aae0a7c2cc90170dd61e743d18b3f0076323a3d1c2b907520e7c2f886290c3e16f43cb803b0d5631fa3cbc3a9073e1aac597474d872e0ea415982b9073e0b7428f850f080612043a687970be218a43cc8b130eea1e54355879d212a2cba3ccc03917bd)) (q (ReplayFast.packedGroup 6 0x21dc18388608343003c050841304122f9c0e8839f03a6068410285ad007209bc13e822b003a0ff42c28f6d16de218417d883e8b0b0ff420981d103a616145b787e48b0b0ea41cf813516fe0b5c7b68b6f17c60af441b41a1801e02842098bed17ce02840078413041209142bb8b530b0a11a41d4839f005a2f7c14e91590dde1af400881a08b0b11a45ef8bed0066167c597915883432dfc408848f091a0b6413b81a08b070fa44204577801e0e5c1d480a10aee00e4438457783a2074c2c185750aee00722c1c00f0142104c10483a903a20e5c0e98585003a160c3cc827d14a11e660e981d10b0a00742c1800f0c222d4c0e981d10b0a00741fe800f0142104c104824517ce147c1d483970a2a0e7c14d82ad04de09e43ef879918fe30a42dc805d1666104c614848f220a2e2a3efc3fd186a32842e0805d0fbe123c8828b948fbf0ff428f83a90a2a0e7c599479987fa0ea41cf879905b2204440b884f085630b45c68ca9205e18ac37b882e8f330ff41d4839f091e0b5c3cc842b185a2e342dd91088f330e5c1cf8877109e0bc41f488608b0b003c1d48397040a161452844138b5600ec226841284132cec0508be707520e5c1cf8799040a081c1569255105a1f7c14e82091022123c16c4209840e2d5c1cf820916960af441847df839a202c1028b55019a030c41a84990fbd1e665cc8397075202845be8039055a2cfc59d8be70f322d4c5f6829d0e1a1bbc3888bf508ae290c0d0848b091a30045bf862b105d2e660508b7d00722cfc5f3825d17bd2df659f8be703a6074400e8b7d04a611bc1208be296fb0ff459d80a116c220cc5b7c1a117d92d8622b8bf4967f2fe459dc0a1001e147c1d48515073e168422c85e90b8617242e38b3385b220442494b2f9f961022595c03924bd2c7e5b5829d183529e653c8b6096332f7c12c8bea962f147c28a850f0a362d8c14e8c1696272e5415e8c34950f303415e8b829507242445880cd11c129e614e8c1294e70ea41cf81d3039e047c24882d894a30ab43084a4986f60a02522c5a1202128fe2e485e690e30ab4309484b8a8e465a406c081206e41f23f6c051215a41f23ebc139119d059e0e881cd00860ce40db81668ccb098c63840a181422fe43328be7001e0ea40e88397073e074c2d0880d055a08143f68b13167e212c4388b2f0bce085c138801d16420b6415f91430e1e213c3eb8b16909711bc10b910f16651fb63f686650a3e145442585c70925212e3f683a90cca0e5c40682ad001e1684438884a91eb2d5c61d8c2d0e1e2e12438c20503a2074c1fe8441003a085c2f447ed872e0ea440682ad001e16843f684290bda085c42ac46f0bc9203e010802716c11fb624681d303a20e5c1d4880d055a3fec00785a10cca2f9c5f68bf116a6009c0298129101e1d3c35b808104a2098c5f18beb0b921fb2407cc01091a2fc42de9090901b1994007880f092a16841d4839f101a47cc16c485197da10b45f8484d872e0e7c1f4480d8cca003c40784950b42203442585c70bc9212e28f85150925211613d910e9083210442188df05ce241a421c2e305e223a2420c8db11ea0bf4475483794ee2adc17e8aa6901f184c00747ed84ea179a3ebc1d3039e127408f47439f0a08d2332c00f0cca02143a1479b993a10b46414797804a00845aa40858b4202142e184950bc91d0e0508bf88ccb02843328bf88cbb0ea41cf865c8ccb170c00785f5072e0ea415685ad073e179c138865d891e053616b86248143003c1d481d1072e074c050814d08923fec156865c8893122c2248431085e1992224cb2f08562caa0a6c0a108522f9c007814d089210c4217874303222d823a1c5f90e8606446474743891a099c0c8862b18262e2c14e913b0e2620ba2fcc19118fd11260a680a108522f9c0078b13167e2c7c315829d04ba44ec3778711105e2c5c2468b2f08562cac0c8c5ab0bf105360508be7075207441cf81d31ff605345898b3f165618ac2158b2f091a2c5c16e8125058206441228253221a2c820c8c1d303a208141fe801d039a294447a89c9042e29f40668499157505360e981d11ff62f9c1d4839f04ce10c42178b61191e31fc09485b7091a0b745c580b1009a39c43f68c2881432f9c58e8267089202840108129029a064492d87428323053458e8be7089202840e981d11ff604a413383a9073e123435581910d5e1ad47c1878f0f2e10fc3eb8b9b0eee30ec2ea879a8faf18ac85b8ab705822e2a3cdcb9b0eee3f9c61d4797997642dc641474d809a013c5c88f6316f906460108e27218202040cc8b91009e06445be4743825200840e981d11ff6099c0e78ca918fe42dc3c786b51c4e020411fc199009e063c5e9414d963a2f9c22480a1025200840e981d11ff6003c2d6820504ce07342fa87430cca0fcc2c9848f09162e34058804d21821ac43578fd30d763e0c35f840b08121ddc07e8469185a0ae430885cf047e0a6c10b8215019e00740b78bb5029a05543eb86988e872c745f38449014204a43cb40a183a607447fd8be716ce2d843a180a116e11d0e0e981d11ff62d84013859317ce099c31585b7216e1e6c3c58b6320324242050c027014111265f38b1d089218ac3a68b5516e20094050c48b16c61d0c05047a396c219762d5865c8e87123c3a1474d97ce11243158b1d04ce008409488370916) (ReplayFast.packedGroup 6 0x7340e98569003e159a07dc01700fe2ff40e681d301f616ec07e8c51074a40b42b3c027004a3134607842788fe0aac07940fd81fa03ea1d2c01f205903f660085bb00a201fc15f862b0ace41f207dc01700fe2ff40e681d3184a30b461d862b0f223034155803f00df11f4079401780fe2ff400780a10012012c037801700d203ec2fc80fd184a2d5c01080810d6a1e3c2b58481186103f603f800f002e01a407d8bfd00de17e407e8067074a203c010802316b62d8c5a88b7916e22d3439d834d0b222d7c32d8b74874b16ec007804b014201fc04086af1f0643741d282bf205a31421d2c07f0b7602848168ca881fb003c02580a118b22dac61a8cc70042203207dc48f002f01bc007804b014201fc5fe801701f632846288b8d16c602c41d290c10d5e3e0c35f902f185a03f415c82c119522ff42d6800f003217d48409038874b10a421883a518fd03ee007804b014201fc07d842f0b7244d42dc842f00fe2d2c3a38426847311a40bec593081103ee007804b0012028403f8bfd18b22dac5ca80210d6602043578f8301f62f640368c3502cf17043b940fb97fa31645ca8b6b001e0024359870f198e0284037807502e601cc2e780fb0572418207dcbfd00121acc025807f0042020435786bf2199005e037800f0096028403f8bfd07520e7c0e7903d0f2e17e404086b10d5e3fc480c816707ea005c15c82d705ba01b411b80fb18b2306c5b58b9517b207f48a8829d01621a642b289fb02fa107207dc0a1001e012c03f879701021abc35f9019207a16e420e823917062d545e480b102fe03ea11cc0a1001e012c03f80810d5e40642dc841d07ea1afc35881fd04722e245ad8bcb01621a640be80fa847301fc2dc8bfd2296448c3d141679942314458b87611829005e0b380a100fe1e5c5fe806f0bf2496c0078075050a08e4050804b00fe1e5c5fe806f0bf202043588ff1002e316460d8b6b172a45648a8870f190e16746638ccd0ee2332a2fcc00f00121acc2148ca1086217e2359c42f085a32d42408c868c172e0c8068c1e8ad3182c6288c5918c216dc816416780de1e5c050807f02ce182c628925b18b1059e03a80a100fe1f5c81e80a100ea04e446682e711b101be03a800f00e201bc142839f00d60ea416b804b001201fc5fe848b0cca059c61a8c0d184a2d5c2b48c288ccb10e48f64167801e012c0b38c61198e307c5b88c8f0ad310c48a541678f2e40f4007804b0142059c37e86b5010215a41638a3d0b2e29e42188b1e8b2f31642188c4c82cf16fc83e8235011b0b1c5c4406f801e01ac038806f0096028403a807f17fa0234144848b0aae059c6308c4d184a2e2462c8b5b0862444a0b3c07f02ce165c5cd8b95170a42245c54597884e1abc35a8f830f1e15ac3bb911b198d15ae61a8c3b216e30a22abc4390749059e03f8bfd08520e9440785690aae10c42c28c29179e059c3bb8bb30dfa1ad401545578ad2203c5b58bd9186a2c4c05885568ad32e542188b8a8aaf15a465a86af02ce00ac5dd4427a1822d4a046c08d18b22d6c007806b171201c4612804b00fe2ff4213911309163182213c429086231341d2c4791fe50236007806b00e201fc046848b102d02361cf800f00d60ea403882d7014201d43eb407f97fa0914046887708de21c441f800f00e20914046887710e220fc007846f00d221dc28f8515092617d40468245074a146c23785cf0cca45042ab826704b632845ca8bd918360fd402981270b5a20fc0078b6b0032002401080b1207208a4113833906760a6c5dd8427033604f486282b901fa1b0436186bb0d321d2c35980110ad620bc03f8469190e10a47f94557811a09143058bcb18a231642cb82610b72303c20d85ad107e1d3c00780a116b61adc004802100fe155c0cd8bae8ccb19941348267189119963328c588af323d4612408d963209142d08579011a17b434484a10c1902360468b1d163217243cc4b19848a42e241fc03f107d29461d4839f218a47547f44a43a4ba3094607824b16491826022860890ef023458e487197be09845fc48618b56103a41fc5ad0556089a046c86117c6018c046824517ce003c41f8b1890c302345f5824f17cd023604681b917e9215e23e9044909f04c4007483f85562caa046c08d014b002401a800e811b029409b800f011a018c12285ed0a81029612280ad014a115c22c8063186232d41298c548d97167419486ca906f237406688f8906b010423d904490630ea41cb81cd03a603b4078803f055d20be216841a905b04dc01a80a8902307440e9820700e2007234ac59f006640cc80b456983fe1afc7c1823501f615a40bd86949017151c0f7480190420a8c60747e58b1e095c2f047df8a6a0f1433e479998ce094462147139eea0f7a305cc59085e31422c2c431190515de038910c8a832f9c5fc825317c511be2378c2504ce30d2237c25104ae3162186c54723ce3dcc1f842098e260c320abc2bf215641f2003c00702ad06862d085e88143003c5f38b53024a04a45bf805f1639003e0508b61001e0284209820907520e5c1cf857703420ab410c8217042a182c102827d04f211bc2a0858b07fa16141f48b6f03a2074c3f2885710c22fac04e836b1001161600780a1082608241cb83a903420ab410b846f043208142a085770c16162c1fe827904fa2f9c1cf83e916de)))) (q (q (ReplayFast.packedGroup 6 0x1be2b0868880b30ca4109402388f2183200bc9e301862a3a001c05f109d00065fa805900020194052800f00de2ff2000c001163a0294041801700062ff41d4839f082601bc011800f00c6017c16b80f3011a2f9a079c05f16fd02360318b6f17c643ec15e808b11d9020e0018bf880ff0174041401788ae0162001c0010006116c58e400397fa16848f98bfd148a000403f83a9073e0b64001801700b2017c40b808d01e603ec04585ec81f702841d4839711b6233c13e82ac81e702841cb839f053617b4045827f0b0502365fe801700120164037c13710ad01660008b1c809700cc2cf9016802f2ff40378bfd0b422152001c51f0a2a2c9402c851f0a2a017c249400197fa012c00180170002023442840238242215c050400397fa00042d080230b8e000a011cbf100020534010802301e6203c5a6908b16cd03ce5fe80010096053401280270b4203cc07d8c1281e72ff4025814d004e07340e982ab01fa03ca0a6c0530096000403f8bfd039a074c0a681c5011a11f442b813301e6048414d82ab01021abc80c860b0d2a2e2c8068c8e838b05345fe80010b4217d423e860c829b2ff4000800f046a07142fa85c3029a01a432e414d8b8617d41d4839f029a434c138903d092a428a0e2c05300fe028404086af20323e0c5f38bfd000216840e282070b9240b42b285bd16e2454430582710bcd08d65fe8001148a014c03f80a101021abc7c18be70b4207148f98207883215e440b9152838b014c05080810d5e3e0c0078069180241f45f1408d889647b2025cbe717ea2ff4000804b0b920c9a025c08d002e2ff4000807f038a00240078041185230b4216801f1876012c2de913d1709023600b8009001e0104000807f17fa08b4028808d0f3607140258817040e1abc7c1907d046a17046544207803e02040938b90838b17d42e1865c811b08b400b8bfd00de0002041c5c10f9501be004851f0a2a0c9c2e180598926012e1d4839f05b2003c0e981cf0266047a00bc0010b8e005c5fe402b8056225c0a888ac805705540a9888c802f1684001c4410bc9000603a807f17fa0ea41cf8017000210a419b859717f210bc218858508fa31fc0018009003e00f42248bb3191e123416e8b8b024e00ac3f690cf185100ae0cc819b1071000e1fe807f17fa07340e9881110ae03cc614813305360aac2dd8b8b18261dcc0128f850ec100065fc801700ea2ff400183fd0002007c01380250046204404680588003000c2458017000600041fe807f00962044020803d007e3134647862b0056049c2468b8a8097005c0018001009601fc5fe808d185201bc0288c4d1716049c0418080811b16ac8934083989a205c103404b97fa11f405f807f038a07340e98009009601c403580f3208a0aac09086651826020461482c317150006001801700fe2ff40e681d3080600040418009009601ac23e848b10ae03cc090829b0556020434a8c0f150e081a041c003091600042c9840300060ff400b807500fe0ea41cf82d9010630946308051047e00fc1428c55087e12340468a4c847f2ff423e807f03a207340e98857003a03cc090820505361a54607408380de205c041804d040e049c04042078d5e1ad47c1878f21ba15aa041cb85040e01443c4406f826629ca000c00307fa005c408803d00022f9c093806f091a2dea037c48b07fa204401f85d500e2164c03f8127040e08fc2db862b0f1a1e3c8318ff10d6a01bc041848d0e99000603f800307fa204400b803d007e164c000848b07520e7c16a82dd219d0b5620c80f7040e42dc7f0423f840e42dc5f342078a3e1454287851b091a3fda000c009039e1e343c78fd31fe21ad420580810002013c0cc806f20d22e8a037c06f064500ae0e78c131766165464785b70bc21e3c35a80010056066441d406f82a6084a02ccc13176616b441f82ab04560ce41444003802e2ff40018059003e009c012806f01fb11fc5f6406f839a074c07982ab215e304a02ccbfd00de0164090885680b301bc02c807f17fa07340e9847d10ae04cc0798b8d05360aac0268c1501021bb43b040fb88fe105a037cbfd0bea03ec23e806e81f700fc004807f0536037407d8ff10ec22f7a07dc0fb0e9242f45f840fb83a6073c0298051009a30b45c682d5023d01be01f803d008201fc0e681cf01e2048403786b101020004029804f033241a45e9406f80fe2ff47f8806f1766304c2ca82130c220ca42d48c9280df3f4c5fe8059176a1ee465685a90c21000e00b8bfd000604840378c5100a6215c00f85b900fe2ff40e6803f181e11f4078829b01f901be090807f17fa073403780530b7203ec23e885701e2007c01f829b183e03f63b0901b083503ee2dc807f17fa073431580fb08fa4114078801f008200fc14d8c130b2a43d207dc5b900a601fc34b90b680df01fc5fe81cd195211f442b883501e2007c01f8c7f0536305485b8ff50ec1000e00b807f03a2073c07d820701fa000c02c8ca90b6e18ac03790b70f1e1ad40408001009608fa037c07f17fa07440e98c7f07f6010400e8427009644da02cc07f24b5000e103807f17fa07440e681d3003e000c01380250ace18ac2138059074a01a400e83fb0fc60aac03744278a3e073428a850f0a36074c60b842718fd159e0e681d3191e109c60f43a5839a074c5c58427170503f600b807f17fa) (q (ReplayFast.packedGroup 6 0x47fa5e1ce171b460b1c7174ba9860a2b025c2c3cd16531a241f6426584d22ca41328b3896f7141c285849284d32c9c625826918b52d5617982eb14e1291629a83c507460c8c5aa87e890730f341a38345043e20e23dcc2eb0f6f20ec4258a0086cb08bc1b28ea28f470e8c156423d902e08f410a87b9079a0fa455687a3051617247f3806900da07cc5e18a248f470f341f4823d042a1ee4556886710d604840318a4512f21e8c51287b701f205dc6cd8b69031d1e8e3788b7b042a0f345b48ba90aa21e8c7bd4b7b842a0f3401b803516f51e8e8fd90430f4529163dc8063170a08f41e683e9155a048404b8a45144a1edc07c8dae847b1ee41e683e9155a29741758e25045a08f43bb85c904d238aa3dcc3cd07d22ab43dc897906d22f047124bc9806a029a3dcc3cd07d22ab43dc82150502048404b808f148a28943db8bc381f2368c5e0c2f315f12916433886b14891ee61e683e90f7229725dfc14906812eee2e2865e976b0f147cb86dd23352ece005811e976311642f64baf8a8a47fc0bf838c8bcf15cc2f34a458aa607dc5228f7a975701a40368d9a975301840ca4ba386d225e25cdc03505592e66148811d05ad2d3614882d71f7a03dc30c8b4d10150b5611082d4972b1d943664b9180c609025c6c23b245201b40f948358ce620d2543c7e901b22a1a5c5c3d51ed92e261458283170b018c827481787b2205a5c1c61b0d522d367b98686902f205c5a64b7fa0d2439a40bc291079a205c10a82af0bf60ee41b183df0e5e1cc47b887bd0f3219f25bec17706a52dee3f483a306812de603c81a6902f03a41c2881696eb151c1f84b71a18a4764867823b245201b48634b6fa18a433c11d806d09cd2dae1b083de96ab02fc2fd8b548e6f3e5c7c481490e6d2da618b813f06812d9e1dc867a96c714043424b618d2238fa162c2c50d052cae10a82b0948b0604384488b948a08d2444c5db1c551d0e1db823481d303a41bd87471695016e02d87429077293c07c8a008e77017c03381bc81d303a43b88b4a8cbb1cec3ea438d9ee607b207ac6d505f61cc41f040e9969a0ee4347865d02c203a418387471112222c1c68b2b167e28ea074c16107720f8439887bd071a0ee41f083cd02c203a407a87310f7a0ee441d8b5f8a1e1cba07ac0f506be38fa32ecb4d05220ee432e8b4a81eb0f5c1f0872f1ee247fc537811d01e92cae1e683d7243e3e4406c80e70a0e143408b8b2b00392d5e3438feb10150cce0c383328cbb0c1c3a3865d13f21fa42fd8535017e2d5633e8b539f6e090a5a8c7bd0daa14d4121867d017e17ec87f4b4d90ee2d2e3478e328f3313e434246a98a8e1e62096c6a902592cfe28787ba856f061415b4b3b87721fb41f04b3380be02a21c6c3cd042a0e3240bc68d06c638fa074c0e9102d2cbe53d86b3138d1c2608c905e871b0d041a383230c8617ec33c42c98e361c24117835f05910b161c682c506a1046e08d90ba9657074418b8f98963f05240b089df163314d41e28b1303b12c5e325917296273edc7c442c9a3720e341644a8781ce007253cc655068929ce0ae8165003929167d183e093f716c432a48f5a3f607da43bc2ef060e2b02438c3a3072a0d0a42bc15b003921561b08956909f180454c48438a6214d44f7483b94761adc5194839862e007241ac3cd1f323eb418c858a905f1acc36e87c723122bca40bc53b03cd204639886d50d651cde32183488d531aa439b47e583c61f940f2480f925a0fc44d0480d85de0bec53d47ed8e621ef416147e5807a03ba3f1c1e503c600f482847d79f460f8a361c2fb0d851f2e5568a5d05d6368c52e8aad24521ee611782eb1c2d1ede80790530fd11e8e05a87e88f370c641d7479981f207ba331c5730ade198a15ac2b506911d361e6874c8f2f0c041778a4e8f2317fc7344789845e1dde68a8e170ee7018c11d4761871a0b2a14cc7310f7a1d8205dc0bb05311dc618382fb15411d861dc918b161d1d3e10f82b08e9b0abc3a5c32f075d19761e682ef060e1d1c56082150cb91d1e180830714e11cee39c83de8e1f05dc0f546c387720fbc360c7c70e720f8235fc5ff0c661ade2ff92188d6714d491f46979f3614d47db923e856b0e8c15a4695879e078a332c2150515197614882ae8cb70f148cc4639889647e22cec5bb0fc901662ce80588c230bbc421436f86de482a305c3bd232917e60108e268b570f348e041cb80ae41e2059c1cb016511861fb84608acb0f042b24243878a090a07dc06501f5167e02e9152844b16c4112459780621ee22cac3d122d51616129902e8b070f5474044798be2187a08bc1cf022d0cce2a98478829b0ccc0a64579808e43aa2b5c0710f6d15a602390088acf0f5492145658a66491a19bcff3066e0ab228fc3c50a6a1b543de81d923763e2228ac52d02a20f140ec450f8a8e11fe7b88684846b14cc11a447987ae04740fd445b8ba2136418e445787a24782225c0e1243d11261ba83e288832da45b38520884f3dc43414403873a0e4415743dd86be0f8a003c0b10052001a1d2c2f107b90e7e2a98329821a3dea191c3a30726085415742d5879a46441a142c38772462a121c53503b508fe29d81e4846b03140ed42078b5218d20e2c24303ed05360a0863881fb014486e40fb888620b2079c061027e06a40ca408d89a61982041c5a920f5) (ReplayFast.packedGroup 6 0x3a454289bb0c9a0d749094b7fa09647fa589c0e906aa0df45bf83c316260d5458b8ad896270d541be8b7f07862c4c58b89f296ff03a44dd8a8512ae0ef462a814f062219345bf4c25984a291a647c2ad190716b46414c8b85223eac157803f807e321e2d38228990700e41144c7f9f4e286a3e4c2910f921f343708b5698eb2f3c7d34c718b4e0ac2597c64d165d31a629a896316eb2dd47d34c558a6a3152612c0e914ae19346124c61877a14bc0aa81d898bb14d40aa91e898b32c4c54547c9878a14d436a87bd0f91315630586b312ad314628787bb234227ca624cb511f6e1ada589c64d16251f2612187c90cf930e64e38a13186b14d4616d19323cd2f8e02390f096ff3f1c1964b758f8a1b6c3054b55807e440a169cb5505a6293a594c0431ef121565ba8990905f00240b447b9868a010c1a146a78026002407742338a8e07b2074c2331fb603a208acbe300720d02074c7b90d4e045441786a7022a03a48708c488f731a9c3dc8115105f2ca45a58c2d05f60c34512481190220f823dcc0e9105d1a9e42a811506f22ca41e183770d4e0d543dc8b17146d1ee63dc8b7f131630662878c1896ff04840bb80771bee2dfc68a4ba386c62e8a417c9df022a20ba42acc3518722154512894106c22d8242acc351872045442a83c3061a25e46168b5f07c12156545885512ae0ee4626c3df1eea2dd261cc233078e410261ac115186a438461c80e918932a2c5128aef18872cfc1f74c3b8c2639a261ccc35079e41041194c35822a30d47b58233022a0f4c61ac0e9151628944ef88350d6530c63038b0c8ee31dc454582ff15f130b64bc82fb12ad30a630c80f705b51b8e36786e28d4f1ee417b8b288c5f1a9c3174c1587860bfc300877920ca19e25f1c341182e089a594c957061a282a3dbc5ad0c1d188e2878a3a8c431884311858a8f3719cc3cd47898f12291c17f8a708f130bdc1828aa08483090416e46a19a3e344c1268d108467045460a82330d420f1c5a546a1822a30541198b4b0d420f5459446a1822a30541198b4b022a3054119837906ee1f2c3db86a100ee1e22119cbe306ee08ca612cb131351308e31b8fb90ca913168b784c4984312bc290485590aa2a2a60fc3b507c111263978448983b1b8c60dc6cf034530563448c1498331eec8c54c17868216c41a24c15822a02bc1198e32901b186c40690591de52036300861b1de23f047794233901a08cc5564beb97d629ea609c3c3231530462968676981f12e42818470981b0a0c14580631fcd1a8641d894084670bbc1728a8a846308cc11886a080cf019c0c742c59ee21c6c1628722905f20bc5454bb582a22ed2600c5d10cbd131e255817f098d2fc65c189f897d7282c5c18aa096272c4c359425f84be3a9a597c9c716262cba5f1cbe305ca0bac5234be3949e0bdc53d4bdf902e1cba5d4c30707c52e6e7d183de8f4f0bcc30d87a6973345a40d34a458a5e29125c6d0530012411a3a3c74714ba0c1457c4a87a3b23aaa522c15103b120ee07c884a8483188c12082d6906b143c36947978f2e29741758aac902f3dc49044737879a087c5cd45e78b8a179c32f42d385d62ea208ac817022a20d41e983d7144a29145f58115106a0f4c40b83d7144a0b4c4bc8177148a0d5452e807716ea1b8c36781a485a7205c08a883507a629741eb8a250a8e0f348f3884b0f9a1f4c07b86d50dce20ec0f6817f15ee153c39b8a8713be0b4c7e884930a16078a543c115106a205c1e983d7144a479c3e6884b0e6e2a1c4ef8b1f9eca2bba522c115106a0f4c40b83d7144a0e6c1e68a45042a16ac1a08643163e2f8a522c817022a20d41e98a5d0d1a29125c2c0d901792d461e28234950f151c07b82db0c322be4182919c906b205c41a8aad15f21a3c435c2f31c65219e384906a907705240b089df10730f147cb4835822a0f5411e837906ee0f943dc87cb05d638ca3e5ca13061a258a11ec689015d04565438b85102e20ec41c85cf0c32289408a886b047a0a4457c868f071a30240bb883512f21f2c1bd85730cbe29741828ef690732e1440b8a25047a0a4416e820781ee212a08acb85102e20ec5128547150e21ac11e8291079a2be43478c09022a0b7430c85cf0c420e3434387cb02ee1f342b9822112f21cdc15789df040e48ea08aca2510ce21ac07b8069022a07bc37087bd0e6e277c7b28aef0a6217fc33b8643107205940ae811a950f205c5c2823d150e2e6411e4a87969a28921c6c547071a1a1a522c3671c7d20d633a883490773f6c11e48358bea1d323e5c83520711dde69d8d4504a6359239bc3c516a108f640b823d0e6e1ddc41d8a2517d61f2a41dc23d0e6e1ddc3468e6f148a413a3bbc22d06f20ddc3b9823b245201b45c6877717bd1ee6500830d12951dde3dc87771b4620ec07c807712811cde11e8817170a1cdc5128a8717d70dec5f1c30d12f12a1e39b8817170a1f2e5568a2501f21f2a39bc817170a2ab439b82eb17c638ca39bcbe30e6e29165ec85510cc239ba39bc817170a29745f18b85102e073c556886710d60f3439b8c0b1cde277c3308bd3150e15441d781f7052647ea39bc3c5042a0f347118e33148a0afc21386d30f761cda5f1cb850d192a1e1d18317150d2f7e5278963142601dc0bb8d0c97b307dc0338f7a97a70f340b280e703bd2f3e3dd8bcb9ee2))) (q (q (ReplayFast.packedGroup 6 0x1c0c90042a588fa1c141e582a515c2295c8bf8a86859f18bc3e842a58e0a0f2c23e82991d0a0a947cc91bf0622235c1ac88f30c360bb411786811236153c1678faf11910b3e1ea82ce854b3a1438283cb08fa1ae4194920322fe196440782a50a8e30c440642a594160be4152480d94f6083c53d8ab90c0630e2152ca0b142628cc10783bb101a0a3c30182a4901f28045238a4f0392151c188886b101d1ae67428705079611f414c88d711ce335c46481c90d7245fc47946b985f20eec35c4e858e0a0f2c23e8299123a0ca49018a3b22fe072456083111d0a3e6607081df1fae0e7415682b300864722742ca7110aa2a841dd82e1051e213c9074c398c263a7a382c47d0e0a2b8452b8c39150a46fc543ca87154930e63828ae108fa295c17c92230bce3bda406c2f90c36489a382c705065211f461c89a11352151c40691bf1862271a406cc3908fa1c1474289bb101a26a261cce850e0a0ca423e8f991f5a46fc61c8a8785da186c5434fad9f323a14382832908fa3eb27d7c54718613eb64068c3514153e66382832908fa30d45004e858e0a0ca44fc8c35147530c61ac91b498371f34904480f8f9a47c2152d22b0549203610782f91d0a1264427470398361c0a382c47d0532247438291bf11fa235c1b788e68e0b0a6448e88f30c36235c17685db1de63bbc81085c320ad11f6057835506fa2034194847d0e091f2e8f88fb50d6d11f6057835506fa2034194847d101e480c1e583ed22fe0e7461887cb01c2186c15982ad1cd617d410c860c901f0ca41be8f9923ce151c3e687d30f7a1b9c7d3880e9f3326845ba89408653154c1ea8328901b0a6447e891d11420c440bc891b0a9e3e6446491e7209220327ccc3d503ee3f6c0b988f306a641249044f979f6a19f27c8c31110d5196632c915f03bd3e3e30b87c91de93de61b481a48caf16c432b4f758c2e39b43e4c64d0f91082e1bb820a9767017c5d980a69ee7039c0af81de9d4f35fc68a81231b4505160a2863d04151a06340904923711d8611783670ec246e2738c23b0ee601b40dd4d0d838e07244d04a879de608bc54348f59a1a473a38fc3b906ae1b248d0434fa412460c33742cf83ee3dec0b980f7069e1c7c1674789817e1e9a3a3cb3f23411b8e2a888f483d71b8c0f542d384ae3aaa14cc2d305321d1c71942d38f120a6471991bf05a5389e1de86488de30f543784c9d829e327242aca71041e2a823c4c2990f1238ca35cc61b051e1ae21c7c60110a90b1e1638eaa853309141c783d905320c1c5a5429981d22b841d98299165d373e8d08a9c858b3dc45b182c49b5f0ee433e4d0d877e32a67b88b63195130363538bc897d712bc0a383a70a412df62e89024963f193430b8e6c90ef2d5c3dd486b851e0eec34f48558c9a19e2406c31106b62df233fc3bf0cfd1dc62d88c0c8e0b286c186896e88fb2b8451d899110aa0c440bb91da871f0e3c074877108fa2b14512854722ea4684579447d88fa46fc40680af06fa21ac3e5447d871e0f2c8bf838f17d620343008c311cd211f47e743218e0a1a7c19082a4901b2b0441d8a3a8ee303a466b87711fb62b141df8af9155a21dc30d8171163d1dc666b87711fb62a2c57c880d1559335e1e590d49863184c734884f986217fc4274c3198622a82669c36b0fae182a666c2ad0bea332e2d6860c9893185c71847c98c962b62327c3c5189118fe31f84af041514061e983c90f910e3e1c7850101d2193c63f8ccb13aa2b141e28ccc999703a463f864f19960ecc666cb5f07bd332e61a89de98ff0d741b18ac48c9f268450d8a250c9e0ef41ef8f9518fd0cae188832a998f110c0534cc38a6a2f02280cfdb0a0132ee00d800d01d92d5e36f8f7116ad32d6329852d02a6471a1c7c501071e2fc634491be96270ecc59745018a0203a458989c7154a31a455e4b1397e203a44ea8a1b0d521b843de8b1297e332d45f889a0996b32d43548fb30dc132d66348a3699530c4416245018a021a346544cad85de222e1db888a995314040748ca9138e2a945568c25876e3092654cca905de38ca654c0e913be2b146348af2993b054c4f94c93877e1ada634cc611f6e46825e0c36b1736182a43bc87717811406074850114ae0c444d483bd038e293c7d3835d19251406074850113aa0e3c1e48c9d12de2ed456c4501871e0f2464e8c69138e24b41df83710c9a0c448c2868509f214046498fc2994b00d40764ca18bfe1e9a64bc56f0c4931a61c783c9193a0d7464b8c68993b0f547d74c97877a071c1888fa719270b143dd417982f22dfa62cc3d518ab0f241f64bcb8c363bca5bac53516e91cae5e5872e8c470fd4311464f86da2892324c35d062207242a391e710961cac3e780f7051a1c748ee82d68adb1924327856c98a30554328832c988f171c2c54c1b9ee247c2408c55307223dea359c16b1b9d188e02e90670b3d0e3e1c78623134203a462889d48c47188c0748a851f4e1f1436d8c611539188e1c786b30da61a5c311479998361b5a1c7c38f01d220444ea89bb13be0bec1b683e30e5e1cc47b887bd0f323f0a408c0e9078a311c5628a8505f62042623c3c518b230967d98731165f0db41ef438f984a3154074838f13aa1acc36e87c713aa2c4e8c48ad8871f0f0c7ed8b13165e0b94147835d0622311c162838f0e2a1ec438e920698ab) (ReplayFast.packedGroup 6 0x144864802296e716cc5b99127212632aa011c24500a241f463b8047187e167401185cb19aa120465e40238b3a16cc33a80231ccd1676316859c86770cec32b4c3f80fe09ec5fd4bad8c52055a3c3c41509020aca03fcbad00fe2fea2dcc4290f0d01fe03f85c50b71309e1b4836312e501fe10285a7179a309c63b807f0ce6197c658407f987e10b45ee824518ca310403f90db19b930fe2238c9a984f2eb41378b39184e17145a24c27968a2f76339865e979b19d433983fd188d2eb613785d705112e8633a851d075a144c2868c9919020ff45be4625888e31f203fc6750c4a0ae403f4b97993e321465e85cd18ed28ce21891328f5b10bc2188c808f0f44ac80745b999ce111e1cc83a107d21a2a20dcb35193e10b4642426f8ce609e4137841b088e404460085b90a261464333c4e30cc116e62149075225616e42158c6b0ce619a432f8a33192916e63398c6d0cd2197c5198cae888f09bc21480390b72199c0d784d52216111c0c9466784de10a42dc87af198116e6137841b085244ac5f785b188562fca223c513074204d47bd441d993e10ac642441b84fa2fea137c27d083609bc20e8ca284df106c13e8ce104de424c61b441d883609f41228ce11f0609e4639826f186e316c1a68bdb0ce612345cb81cb0b6a309c667441b99c2406413c841b083a111c5eb834d18dd111e2238bdd20ea3d445ea4447869a31e483a8f5118d910761378be48837091413782790f5a1e1c3c68fd3083616d42dd85b10b71106e137827919c21eb47c18673088e106c2c28ba1189640641228f8320fa19cc20e86670b963d44655441d8986135c20e8c9e974309146708f8320fa40645d08cdd09223d44658441b888e09bc6709019175a106c6174bad84de2f3462045b184de0ff401c86750ce6081463b858b185616c410e8c3f0b2e2eb40d49054979b110c3d744478ce6111c5e68c4b8ba2309e26f8666979b09bc5e6444784de111c620805d19612f365f9805d17c9111e5e6844719812f36137827919c21eb47c18be50b0a2e823d6cbcd184d111e22384d5035e1eb25e6cc4b069a2f346328c5709ae1982670c27904fa338462d8c4b0cd2318c2d88fd518c933863c5827904de09f4122878717f531de33a8673040a0fec2d9858a8f0f19d428e83ad0a2614341028ce107fa1e1c2d98b7d19c51e1e33a83ab07421e1c63590b718ee173435586248f0f0ff433a851d0ce60eb4289850d040a1e1c5be858b0b9a326485b8cdca02f335485b8c8c8f0f16b42d887870b7619a461f47878f0e19a466c4ce187560e846709017091e0b5a2dcc5b90b7630ba80bc6752022172c3125011998201bc6734ce398f219a4660845119c533866708c6d195642dc3348c81195e114464f4ce1a02232f40378ce0a02316e431590b70bc2164480890db1855404686d8c3f08a230ca807cca3191210b459c500d8b26164464a4f858b82091c0e58f850095402614f90169b170a7c6c544cf8aba133a48ac6010c0e24527ffc3cb03bd3826350826104ae38227fdc1510f322912293c5270aa93fde1b183de9feb15341ea81f687e305dc1f8835b18392d5619d8b549fd7018401b909c8def3ccc6b0842d1e310c2e02e82bf20fa1bdc1854fe980be029a7f0c02104a242d23cac05104a202023bac46d005a1e543ba4fd98066445a4a6c35f06c2253242ac85515c120be00a882e8dc70f543714fcf8a72079a15ac3cd042a0ad20bcc31102f12d9e1bc823c8f671ecc5b34fcd87720bf430091e3183d3f2e1b6847c897b468432984bc8fc301a43f044c78a8a131a421c5271085016601780589f8f0ea400085fb072e0aca7d6c54724813dbe1e891cc9aeb0edc6ba42d58b460b52784c3c30cf53a9e1e081da9873087c61c4d759736076a08fc15b023d33be7db83ee8a3f147c12183a31edd1c162a784e28a23144438245d58baa162a092cea7024a33bc0948d749ab743442704a4b949610426a4cf091a923eb46ad4fc18ade0c721a1c39b07220d0a134d0970925006e00d800d01dd05a60a1816884c7098c13442659a2a38ac12b8e1684c70994131826718e53ece53981e29f5f0edc0ed4f099e123c3c2168f289f5b10ac6a74f09885e10c47844f998b5a185208fc4af023d3dfe7f9840f200e16bc1a34e859d0a1042761c3770d19292e0238a4a9d0b0f3c0b2804103bd07162e990bf038939fe062899481bf037c00e4e218b5a455a08fc31721f9002e0058009023d36466c88e2106020bac5534e2191fe0ba44764d9191aa29341778a5890af00f442b43dd85d20f72674c03710ae02aa61cc16300910496093812519d130c6418800e9667019401c80a8933b031c061899c8e9700e45994335866a1d2a543c1bd0672070253cc16302b61c22525c3cd0082011415a4a49862e056c0a34703818a26c235cc7030d71290616082bd1c41233e7ca83e28d73292435c88cf1481292653a8a4b05ee23aa407c2c1057a3b0a381c80f0e0515ee2bd8a338ade1952360c3b90d822d9a48dc215149108fe071823e91b70b0c1dc8fa491a736441518e7e919f0b8417288d28e0b145c2494637868a18dc38247038e06236c17a88ce901f0bec17783011479203603c8434825b04b41f14705982e29e2381c2e305d2233235cc2eb05c2237a340c10d248918be00a800902dd11f67bf91fe86b3)) (q (ReplayFast.packedGroup 6 0x814137831d202e42dc2d685f2863b0ff433a851d075a144c286820518be16b42b4426f8032008c3c68fd304de317c41f8b5d005a05f4234808684df1e2c7c1820504de33542d68271187a16142468b9c84df1e347e985930032008c3158a65087e110c65c85ad010e09bc234802708110aee3558576849f19d47cc40878cea332a03fc07f010e093c15d866918dd0aee127808700fe0aec03f833a857719a463e40878576301203fc08716e601fc0378ce480ff01fc603413b8ce61ed203fc6730cbe021c03785d3188a021c00c813b063a0e9c0438b7300de017400c90bd0e923f4c03f43a799122ef42cb873d20322f742e98f51186d0c760118339036e0e0a043c019004619cc6428cc116e632fc0438bb91f72055a043c6730f6a30cc043859685af29843298a52849f04ec5fd417580de2fda03fcce5193601fc5e241578086447209dc673177604ec22a8cc08277008c2f6411587560e640ba40ab8cea183200cc4292256008c055801902ae443c20d40ab815600640ab85b8815700640ab842922561eb4598842b165900660ab842900460eac1cc803901560064643822317c608a42d681151946107409d80ad02eb04dc159413b80c601845ea8c2f03720d346364115804600645f18039190e02ac030806308520c7409b80ad17de10ac65b81b9027500660ab842900460eac1cc8115015a04dc5f9801908562fbc2bc8413056500660ab80ab00be006428986750a3a19cc102817517f50456055805f0a2600640ab86750a3a19cc1028115049e328c0bac5a702ea162a127c0ab00c2055c5ea8063185e0d3463681b9049d0456055806100c6045421583fb06aa10941a68399074e2f5c16b8bd0884b0e641d38c3318560b5e0da82d687f70e641d3824f037206d463582d788a20d12127c157085244ac20e41158156017c28981570a3a04545fd81758b86124a09dcbdb186e0d34639411587420eac055805f00c60b5c0448019004619d433982050b16169c1108c5b1ed61ae2055c03902ae10a4011811507f615d42be8229015610742f48cb6815710a4055857d07320e9c240806f20e233442d883fb17dd04562148023007202a41d5851d022a20b409a80bc822b008c01c8429015602a40ab86750756147433983990a260e8428683a70a32081400e813b02ea20b409a831d19d2051c0d68115182e0904159858b1ce2104c20e8c9f196e315c2208c85172631bc61985c3101e00b4058824f03fe188a18ec02307560e6411182290b5a0aca0bad0772152051a0abc157085244ac3398c8502ea32620abc3fd0cea19cc102831d0b161094102867507fa0c74289850d0a3a0eb45be845f086210a45a282050ce619d41fe858b0b9a09c401183ab074e146401c8b33044e0a6c0ab90772152051c00e91ef0205055e0908cbd026a2e4c62b8c330c56094c02b8156890342a40dc8344863b117c2188429043b0c740328b35043a2d1218ec56f063a134c01c848089a715bc18e848d0b5a03ec240cb3509a62d1207dc3fd00460eac28e8399040a03ec05580bd0566007408f822288bf10545fd4447875614741d38519026a04dc05e801d19d2051c83b8cb6882b08142d38bcc84e319d433983fd0ba909be33a87b70c1a0aac2348b15005a05f2011c26f004609c45fd433b87320e842b083e90d1909be137802304da0aec2238ce4857719cc4fd426f804609b43348624843b19cc0ba402380462f92059c673180101fe2158596804701fc3c58f8304de008c5938245168a2cd4339808d0f562cc48798b4080ff09bc03f802301662cb459a8b490ac23b0c15d40b384de008c5938c3f166a19cc5a280b308562cc40bac5d10de902ce1228673216e1eac5a04023987e008c059842f00a213a2059c0231f061e2c61f8245016605d462b8c85086242dc65e848b193d05d610e912b02ea10e4629421d8aae327a0bad12b085210e42ce8ca68167008c37c8c3f00fe0d541cc850d040a2dcc05983fb008e16cc63b81750576120420a833903ce164410e833b0916172c658433b8c5a16ec0ff83ab07420b6432382bf0be2214c4e487850c8a484a10ec6750a3a0eb4289850d194e2df473340b380463e0c3c586fd0d6a1be47e98051187e19d40598429087e314c6408fe10b3a009c0be8b65194e11a42d682ab0c2902ce12280b31466066427b8561181502ce640808d1931008e0288c3f048a008c218842f0166117c10e8699189e320483e833a8d330fec02882050b22161483e86470916311a323c6750a3a0eb4289850d195617ce5be8cdc8b2319d428e83ad0a261434629856996fa319222fc45f0576313a22fd07d0576320419dc48b19210aee2b4804707560e643c341758b1e164466c8557195d02ce62b907d172d008e03f86730676301403f8c3f00462fa402885f30f1e1ad47f0878d1fa61e2c80680fd0576091483e85850b7607fc1aa8c1b07e6009c0be908d0b2e28cc323878308be02cc3e9868281671b4405981a302ea1a622f9d00d048a014483e85850b7616742f08b9f1836009c1f980fd05e60aec122805120fa16ec0ff87950d621ad47e9817d0be6423260dc67319321eac6484b9f99b6123c5cf45f38c8e1d5c22f85f318352dce339833a80472fa4122805120fa30fc2c28c7700461e2c3c786b51fc22dcc2e68c41188f123c5c74c41987e) (ReplayFast.packedGroup 6 0xb947c0429d8eea384c14e8e2c8eeb0a8c1508e0a8ed705bc0dd475d922a238c2ff88e88e9300042fd88008e833f442bb472b81d22432392c0e911ad1c4e009800901d91c260bf835d1f151bf638981ec8db314cc0628d748a0714b439241d78a6605440eb84050db21b5c3af876708e6140c25d46e387ae3a02368c10d20d5042e1eb810b03e503ee1eb80fa8d7b1a2c2b146bb87663f2a357c3cb0a72456c0f18ff50c8e160a355c3b923c60f8207ac3b7018603d4753469986ea3fea22fc3b708bd045e2a681168b9b0ecc66143c1800a2fa41e08be10b9a09745fd40fb8a9a3a0407d81f68ceb30740f64673876e0dd4333cb9b1489026604c80910039196e128907c8c8f02d401e80fa8c8b3dec320c39103c901fe17d87d7247d0086026802100fd001e41c8007048518e61dc918b1f2a109207dc0fb1ef918d607d86e28c4f03ec7d9462581f629e2311c0fb10ad188607d8a72856f03ec15b461581f6219a2fcc0fb0c41046e07d811a8be703ec384445781f6115a2f0c0fb23f5175607d91ee8ba703ec31c419f81f6410a00ec0fb0039013e027819f00f9144e3448298897b14b425e40b38a2614640598666888b174c2228a808ba7181c3008ad68b9b19d42d0860c8b970d8462645bb8b9209dc5c841e7814e00dc0f345b988f641420bac175181516d61bb86168b6704dc5e445b1806e01840d480a683af05440eb459d8842431a06fc3a3072a0d0206bc0fb01ae037a043c0fb01b63e72040c08701010996132859d1a3e094470f459d84ce094c689459982c247d22cbc2fb183d164e39c8591876e3fda2c7c7670eb9162e1d9836b07bd09be2a8826e84bf03dc12f458785e646ba163cdbb058e3bca2bbc3d31f79097e5208bc284b3038415642558d12335a124c2550492096412e82471d5909262bb824904bd15f60618d8881f703ec2be85870cbe39ba2c2c10f05b503ee07d868887830eac1e0441b883618322bcc6871f6a0fba2bbcea3049a3b4a2bac50709d515a61e4918d18a9155e6a685571ab109be085826e8acb3e5c34345578856359228ec00117ce18b45fc43c1800a0aba0edc3c10542076a286c00507560e6415744e987960fa2269c3b71f3d12d61dc86b6890329140a88b9888f314bc3288fa088bf2e6c0ec4455851e0b9c32d445187661cac59744478d220a62221ce831cf20944698444186f202ba21fc3b90ed50c8e19185aa88533e8c0ec442587722daa20ece591c6e0c94707441b9eca183a20acfb50585104e7f3828488170f548a244098792463a1ffc54d0a72158a1fec59920110fee14f804a875b0a7c7c243a79ca610ac721433b853a365a18eced7085a3b7215dce431c9a10b468e4271891e357a137c3d71ef5098e3258c04849f152c2904123824620e211cccef0ac908161028b50844f0804101869e844b0bc47fe421d8a6a1cb43ef40fb81f608742af8e5c843b2fdc5fa854b07fd0816062917082fb12d4393413b829220e209ac3c707d9048e7db87de822b192c72c40fd8c86052458c40fb8ac230242b085590aba302c1ff40cf96a61f7a055c4b70819021e0a9814f134d020652a89a502a2251203fc12300f9011e1e5917e805b38a468e81271b51008e2fa8c970c19007e00f8a710bb2298a00fc5db0bbe2c12002c005008e16cc7fc4019878a3e943ef401180a209445d640058022117c00280110916300a002cbe9000a17ec0118011003200e40328443166604d408a80fb1f82089a00cc0110b6e0014313858f0032008c1d583a1003e2cb413385e10f163e0c01682bb185500b615f80fc803f0044002858f0032008c3ba801f005a2c545aa8b4300fe3f4c3c690b7049e04ec5a2407f8032008c2cb8b1b02ae2cd421f821c805b00642c787750bf6008c13390b70f1a3f4c0168b55180a00642cb8ba70032008c19c82d7087e2fda016c01900460eac1cc82b3044a2ddc2cb8b4f0672457a00fc0050032163c3ba80110bae008c13190b70f161e7400f802d05720afc2bb8b58805b16dc002862708f1007e00c85d704c642dc3c5879d002216dc00286270be2008c00f861f05720afc2bb8b22803f008c00c80050c4e42dc013861900221e3c35a802d11b2049c3c5879d0b6e17c41d583a10c3e123435582bf003d00b61d583a1024204cc3ca808105ba013400fc577170d004603f8bf2800b01fc1028c81194e008c0028b311c420a6c41f8b65005a02ac6518c530032021c234817d0e821af40088b8f026a1d2c250868919650016011883f16ca00b40558ca318a616b400c867304ce04a400290b71956021c00f8469185e05f48188794803f18d424a8832800b164c011883f16ca00b400c878d0f1e3f4c35d86b5003e102c2fc808105360664002804f019e2f540ea815116522eda055cc53004620fc5b285ad003219d405584690f6e0a6c11c8b3104de30bc24a864084df04a412880510f2a1ac435786bb1f06004483e8b8f091e32aa11cc0231761081600c80230cea19cc10283fd082a08e46448cc5107e16b45b682710b16316c0168c370b6a173466482bf04de2ce401c806508862ccc223822884df0944094805122221e5211cc48b00460eac1d0823905762fa4127c25317c908e6137831c803f0064011921d049e007c11c431d80fe081464685ad174109be1fe80190cea14741d685130a1a))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c3988765043a22021fac08d07ea21a444083b90a5a2c6c1ef885d0e620f3c07486950f7a077c3f9853b0cfa038443d860710910fd62a883f307ea102c1ea8fff016a07dc31a80411c861354720443387de0b8c364438b895e062c0ae8e72840b023440e8205011a155440e42058a4a2062097c08d025e22020f9c1f301ff041407f801c825f02343948868811b0e2c102808d14f22954519812e8717023421a83f907ea13144324205811a29e443f412f90361abc414408d811a0814194812e840b0e2c52a838b086614cc10284ef100a209c2a381770a0904be1c584330a66071c097820509de0fcc1fc83f70fde1f6421d81510fba12ec58c87628877081409787ef071613bc3ec815103aa02341f983f51fea135426b818b1e1640ec6f444338866125c43c443394aa0e2e097838b0866127c3ed4433825e02341f983f907ee14e48ae8e87017e052424f87ef0a5611cc2c784ba871704bc1c587690eaa10ec219849f0fd510ce046812f09360fcc1fa92030fce10cc2ec87f4887704bc40a84a50fb50e2e21d838b103110ee097808d087621e490187ee8877023429c8e87029208761f983f90a5a12ea097c20509de04bc10e847110f210ec4014471843a023410284ef07e60fdc2388805101a1d443ad84b91032457405f853108e512e61f983f7018a14cc23944718a5611c43b4838a88e30874046820509de0fcc1fb87550ebe203423980bf018a45743fb421d825e023410284ef09360fcc1fb886f0ffe21cc29589a70716204c3b48b2922b904be102849b043a21cc44184ef100a20343a887bd0daa01e40468471103245747b280bf108e0bfc0974471910621cc2ec880500f2048429a860b1072090c91f8f890fbe21640a480bf108e190c2fd82b5015a17b468f421d94aa087410284ef09361fdc409843b901a1d443b2838b87e60fe425c421d811a14dc74381491eca1abc10284ef07e60fe429684bb0ed21d9c3aa87c1071627ec10e438b8936304c41e408d886a218c04689fb1045023610281cf0a920fd4400808d09ae132c5f9906f0aba121c2904205840a10d44368205086a126c21d885e840b08141e5849b10fa11a41f98ad71c85087640687f8840b127c43e8469148a081410e887d08d229141f9849b10ea08141fc83f70fb617fc396882508e20e2c3fb87590ace1c9c2a38808840b1fd440f83f307ee081243ac87d0936204c10e887490fb2cb443e482587e60fd40cc8824965b125c24d886f087717641f983f508752ca63af80bf08e510d621a84970e5221e2593c5e120dd2c8e0ba852090fb125c43e4ad7a00e44fc7e740fb87a212cc06c81e301ce03ea21acad708692c6e1f983f92342194c814482580f2347472188251c9920361f983f510192c662a387268d8b104420780091f8110d63948882825f0fcc1fa812f086a1d4c362443b9c86394c21d8e4c904b00ec03280a6843b0fcc1fb821c90130fcc1fb8825043a202258ac53907a212cc32381e295af0ee4298872c959719844004a7987f20fd4262d1ff0a861312396c3f307ee17fc39686b694e70d8c46d4a618a121c124d3c53507e60fe432589a70a29295629a83f307f2462432590288dd30dd480f450583920fe41fb85050dd207b2529c307149714c42ff86aa8d83192c3604a458a6a14c440a4a418bfe1f7a4fdc1c913f528ce0e4887f13f7151c27d49a7a3021b5a10ec5ff04391ca61f983f90c9614b481482c289f714b427d44b98c9614b425c44fb87e60fe41fb864b23021ca225fc4bf09f613024d2c30307c525a64b48f1f085a3cda4b4c431085e3c324a2c36306d20d744b34915952e2a0463489b488a700ec229906c8e571cac56641e587a20792471c8e3122a24a40aa897c922b053c0a989e491c727344b4815115951ede09b803500be411c22b85b28aa7154c3db46478aa6191a04cc553013103ee2a980fa8d5f154c35740878aa6021a06bc55301ad18d62a986348ddb154c5e646278aa6189a312c5530c49188e2a986228c43154c31042b78aa60ada30ac5530c2917e62a985f88237154c08d45f38aa617ca2f0c5530bc117562a985d488af154c22b401d8aa600722c4c6ed00b115fe3498ef08aa715fc2c48856847f0f3c11f40e381c614ec2a9810d0c89219e35b88670f7523662ff801890cf3dc491247958f2a385242bc65f1001214e5e782c2907f461c8ff443f86da10fa419ce331a4e0944711482d9fa2356a34ec28900720a0a058c05501621a72407c0bf0271200672d806f1cdd08261fe829f0411190624682da83e707d40f985070c811f5e006800903291ede0e885d51f8d1eb62258f6e88f3055423c40ab806202aa0bcc35b02f1196e028865a8e9302fc3a4432187760c82118c35d230907fe0ff823085930ba4164478d90c2292a313c3cf0c4d0e3e1dd838e85ab168416a4335800a0cd23c5c78b1b960af4767425987a209623c2c78507bd097e12f878c8f2b1e54755824d1ddd1e56123825d1d911e366d08dad057e368a1c6c61b07190b3e16786868f0b1cbc36f8f710f191dd614e8d830eea1e146be478f862232d2333c3b70ccd1e364058c290d0d1e2e30c82c705820afc6db444388861e2c754824b1a851e2e12d82471a711a8670486a11c3e092c7084269891209a22c5d1a11f2a162a3c3c3bd17811e1614f8d7e8f07) (q (ReplayFast.packedGroup 6 0x5f4112826f0b2508962988fcd044a47444d28932844b26944a0417d92c647444a7417b811a26244bd899102f6228c361895902fa250c07d87eb159611cc322417d887625ea0bdc53123a2256420f8607167e1aac4a182e322f22592046c08d02f6261c4c48975125614d40be889d060e1b044c1417da2f225745ef822482f705ec0be845f0bfe14c4529886d1f9a1aac44687c711260bc418180cf00321ce444a8891017e3f143ed417d92f6228c4978cad0d86031436c896512b2033c4a68357052217ec294897082f705ec04685310bfe05f42354593a3fe263c8bc896088d724b449391790d560bc4491417d94821eec7b8817d12f245e4904895a82fb29042c987c682f7127c4c8408d92d605ec046817d134a117e44c864f124d05f64bd88a3125e03141fb408d82f6023440e417b928624e448f85ff0a6608e435580cf003224cc1788303017e417449a8fc512610236090854702fa17fc4d287fd124e29041e280cf0f761f2c06586df0466202c0bd808c82fb151c29881c912f624bc1dc823907ee2cfc33d8959017e225c2fd846b1656253480f845f0e5e05f44c6481d903a26944bb896718d2249a4d2c531167e21b24b5c975087624f23ccc7990c1525a642089cf02a627b2420c14f02a22b423ccc14f0f3112462488840928f08545df40f383ea03cc09c41db8e5e076c60f45f5876a0edc4da43359f620f2414883350b5a3f2440a83830c1a09b42fa8576912f36bc4bd43eb86ee0faa442c6071419006e00d816c9107229406688bc91030f4414880e10b5921fe148825882030404083801c90fb0be4716487b81c20cd243cc6190b0921d64a38f6d12d521ce8b68fc286cb0bb41b2467582ee0da433a42e185c23e32438c0c71cfd21be03985d4883f0fbc4ac405380a6107a403c19f100d1ede0e88bea871314c41c4477d8f6e41ca248c77d024212422c7c3790b1d16661bd85988e9b16847dd437386e626922cdc4c3159502ae2cd80aa866b3ec414883d31f8e0f2419a42698a9e09a2364c3b50d911b2e286874c805f00bc365408183320202436c5ff1b5d21a609e808c88670d842194865819a237a28fc3cd0a3d1c7e0a88ac28c8b263438f897088670ee421943cf8aa20e2c1e780db01a603fc2f081f4879f15441c583cf03e6178407f8644879f0f3c0b281de90c725d43bf895a8efb1df455782ff14e91df617982e5151919167bd839d0efa1912248c3070c220bec53e421d87a60a4410e87050922090242ec00110ba3f1a28fc7bd0a3d20a62e384e08f1705ac6eb451fa386147a19bcff3066e0aba386c26704a23b222dbd0850b3d0b1e3c582c6883f16f420f90850cb516a641484e680b71c342db82bf00b50d262d4834890bf170420f485d8bf620c242cc64b14310cd619a82ac909338a470e8e4d21b6395a423c5a118e120f61d18147033d20d62b98fb89057185c2f74829895a197a413c21501be1fa2412c2b30b5a1832411c1271b49086610c8284903f153c0fb818b0be520764c6897118d224ba40dc2910792472c7e44197832e34723a0c56f21ad18fe28d863e892312443a043a7874e393240cc1d11fd920568b282b09027085443887e8901b433c82784e68e271c4c5e448099dd635840938dc68b5b0acc2d682ac8fff153c3ff8175075d18fe28c863f075d201e00e872901791ffe31f84e109ca108c7f2467f9f7e19fa3c6c7ff1cc516be20785af0f1920162f0922e9007171c27343e185de0f823ffc42b1ca11fe66c88e248fef10bc7a447f5872243b23f9c1d1184100ae01588b5113e053c47d47ef87a2078a3f5c2ef060e25923f3c64d0c962b0a3eec64b12ed1f6e2128357112d1f6628491008f1f321c5f1845c8aaf25a42ab477d8a1602f23bdc5110e091de606c875783121d5a394c0d90e511da65af8b128ecb01946634763863e1a3458f475b873a2f640cf4759831247123abc1830039185615682b10b42458a1adc35b0f1d11ce1c58bd30c2a17cc0c685e1033e11ca2ccc3d10b311d461e984e88e770054004816c8e5b0a441988fb08e53039c00e472796be164237ec7cd23cd10ee2a3843a8c6b0f447b944759f3641943bc446188c211d228fc6d50a3d18c63e48c488b1f05840df456d82be039c7ff45558a8e15161dc853fa46a0f82294c2151ed103ee29c80fa8a4b0c1c058c68b1c65023604680b0800f02340034505811a15b20ffc08d03fd11d60468756871317fc23a42cd8c3605c62ff82f302e218c41c482cc83af03140eb44fba27e401c73b44c59c9612ee2b08e42897314c465043218f7a36bc80e84fd064111ce2328b8488e301dc1828d44887f0ddc332423b8c9a10fa036d229047601b473e43f38c360fca21dc3b9086b1a147b38ff683b714d436987bb03b61f7a1fccb57239d0fde29988351f5d0fce1dc82f102e104be2d7840e811b023429f812f0a520fe41fb877b0ef9023604683f31101102e1db817f0a8a1bf21fac5ff05e21aaa1f9c64b025e0f1429a83f307f240a48c541fb8aa217840fd421d88461c12102c0b5037a1cec01a801c825f149c09741a387a246da097c20514f2023444281a3025e0874046856706d2201a0d1c08d0346087641585470392023427d8880834702342a883f50292102c434856707aa201c0fb888102e608745ca81a288170fd40a4808d0772) (ReplayFast.packedGroup 6 0x1ffc30b87c9159613c44034575831206d403281e30a1215d2403c68922ee149c00f85ed1cc11de631a83d103c6077c3bc87d882bf057c0ac88068fff1fac35ec5391596152427786bc8ffb149c5628aef144a1fee2988c2c8fd7149c30b87c90a011fa62938f8e8fbb0bdc74145138a4e144a23ec3b906c611f2074c52701d11f6e29389168f97149c57947b58a4e2b623d6c35d1951111e29384468f4f150c8de42a58a4e0a923cdc17509111e261e887291f551e067d3917b0f751dde3c08a9a8e071c0c544476185e60bfc1828a3c8e3f02dc38f874f829e054c4ee47198f7a1b541e287df03ba17ec05f90ee8e1b1c9c56344c18a5a130236cc52d23d50e3e1d9838e8d83149c552435981aa0d62356c54f07d50cee19d88d30542362a19dce9906763b921e0c3c103851aae60c89d08983194c8d09027098119b617186ba84770b8c11d43a586220d741d2465d821e04e2323c68922ed1916325883e800f001c11945a990e2267450342d38eee1c341698eee87d716a427140db878e0faa069c62103bd021e08f8161243e034c06d80870eae02240dd4623800e07b21edc09307b50f0632381c083b315ec88c40e581ca0ac202ac37b013a085433282d50781001e02a800703b117e606280c31501164e32589d08b0f159c565455586d219b20c2c1a30b2a18d40ac850b0309076e7b881da820b3e4c90f80db01a60412294c689054914063478e6c84af14d47e6424d849a34c474e82571cf10936280824d04c234e2280cec70496358a107c20f141511e60ef853c86bf1f2478242b781ba1d3a131c26306be2b041748a7084c72ab457c82ed14b907d608785f905b5051e90482ed04c5041615b85090a0e07dc0fa839b020a03fc311814688d712742f6423184621a1222fc2e7228d0ef61c386ac841f083c50043a588f21c641de41fb88ca07ea190c291074a1eb20f9c3b906ae0c8491e41038206043406e80930271061607080ff03e6061440343a587a218d407081df074a0564080418183be05640c0441f81c20f440ef81590c6a174c0c0c13906b2042400e4103873e1b441ce8181030a0adc2ea8102882b175409c43bd877a31421e0c28b07820a02205c76708f22bca1edc08900390f062e49260874b027409c438f86da0e920adc15b02c600721afc30305e2293a1acc2930205080e1b1840a84030804101872286930d7447a42638c36098a19acbcf07dd0b261e285430f9509be20a91e684c71f4438587cf0e3a1d8207ec2c90e5e0ba41af83da81bf08543f4881301fa037a112c65d0d0907962b1848709a105c62c384f90f4d032e7f782ba816f249c4bb815512cd023604680b70d1102e630b8e64811b02dc4c389910bfe30ec05b8987132217fc04680b9008e258c30d846a817302dc14c808d18b225044c38991125a140406540b7811a05c430980b71312255430080b903ca227205cc9890c020f0c112892b22ba1abc05f893d0a8e0d644ae83d3017238b43dd82f9071e21d2112c9890c021f7c3dd80b902fa257205cd1790a1e24f205bc08d02e202dc4ac841f04721eec4978f710d5e479c4a140b78a6205c430985ff17fa127c112853922ba0f2c35787e50fc602fc3538bff016e02e46d5826304de0f0c1f787bb0f861c1c90089350a963eb456591291ca909be44987a7129d098e13185ff04de0794447426f87de1eec1e98b5684c717fc449849b0b6634840938e2c844b17fc0788d83044a031c0628920844b2234066889282e3127c0b88989113a089449e858304c62574179861b091e38ba131c2251fb624f2112c89d131208945c1895d0a022174495917d1f620f4c14881e907922ebc1a48984844b22744c491bf170625720b8c49f02e2228c29882250d5e250c131883b12c9098e357894322fa07341e9829116ae3ec43dd8fc312e2117c19e826306610896451892f16a21b743e3826e82e317fc298849f044a0cd40b8915d0d5e02fc44787a7126905c624f8335044a0f0430d85290c9e05c448f80f70b0514a64468a41102e1eea235ce69004639aa1e0c8950c9e248a19ac2250bfe14c424f833522ba02fc2a383c10f4e45d42ff85310cee192c4af43c18bfe14c444a92250f9a1ef433b864b113d0cd619a89231706223219ac64f01950896298849f10ba08947d88355066a11ac07d917d02920f043d4893687833ec414883d3079243dc19883c1126111ae7ed891e866b17fc06780bf0669089624f885d05220f4c2ff853116ae1eec6498677044a45f4325845f92da0f4c2748291079243dc19883c112910d262b08175075e0cc48a787fe84df46244c640cb8a8e17fc1e28a41019e1f2c3dd87c501961fec36f86db0466202c4348838844b0a441e985ff00020f245a68b570a021eec64989250f361ed440041e585fe38b20bec2e71c5905ee40a83a30691001e09e8006811b05ec046817d044a25e44ba88990a6217fc137893903ca25447ed886283cb14e407d81e50f12256a137c9750bfe14c428787bb0fba19da112c17d02f60234112889d060e3ff43978f7104de24f47ed920912b909be1838554844b14c42ff8a531f9a1aac450889305e2269444a80fb111d05f60bd808d02fa25e44ba91d10bfe184c112417d82f602340be898723a225543098601044b1a2c734417d877214c42ff86b71f9a1aac3dd82f11ee2))) (q (q (ReplayFast.packedGroup 6 0xa120acc54f09c612bc27381590baa197482741598a9e138c28485950a36146428b81bd021218bc16f83cd06f63ea416891d880e7001424e808906b206dc0ac826d00920424039813901c2126424e81b5044e185c0c88617221e1e8a113c37b1ed20a445b841b58e820c9c04181b5032300241bd840b0f921402024c5d5003a0ac40c8804882b312742a78499001a005408f84af245e089c30b883d07361aec3a0832704b204cc29e87b7090a1e8c16e8412800b02242a78499000a092400a815905560aa409c848720161fcc0db8478849302241368249037a2a1c382804302de14242ca426d8846123420a4249908a126424e808906b209240ac801d0106087c10b87a2849312740848073027209b45aa81b5803e1e8c1bc86931cc5056624c849d1fe602241ac81590baa007409c82b70086085c087848d037a443c30b81b482b3154c286854f093212bc12481b702b214f438284830a410926257811f001a154c24c849d1fe6143404486810a9e48bc41e81bd07260e6c18d82b3108a04cc07086570a7a1edc89484851fbe06d41be86930aae09243fe41b58f92007c0da8f1d1e6a358c216878084a3358c1288ec6844f12bc917883d07260aba044c09f013a0d641ed8089214e12bc2a781b909ca48bc18d87050842197a0dac01f0f923bb209bc5d3093214f41ac83db095e024c3ab8137036a1c1424187f307320eac113850c826f04dc2578093011248bc41e8393044e0aca3c0c6ab0f020bb441c47a3803e1f243448f568d770e4c3d1467587724792125c5350a5a21c201fc8db10c5002e68a81211c2e09941258e0b007e321c0058124822b2b6c08a86bb12e219d44eb816b02a2185c3258df28ceb19d450e81150d7624b43578617128a0e043258f048a4f149c64e42638a4e098a107c527041d0236293808c8e57149c39547258a4e1c9200fc527003d215629388548533149c14c47c98a4e1f224bbc5271a19213e293884e92eb149c63f496f8a4e2e8a3cbc5270f2d255e29389568fe3149c3f848f38a4e23ca4b6c52714f525ae2938a1292c7149c4b148878a4e221a48ec5271239241629389049227149c48949678a4e2c024b2c527160d25862938a3692bf149c4c5495d8a4e2af24adc52713ed25662938af692ab149c58849518a4e28b24a7c527134125362938a1a9297149c51249498a4e28ea464c5271191250e29389789283149c577493d8a4e2ba249bc52715f124d62938a849267149c56a48fd8a4e23f2498c52712dd24be2938ac4925b149c570492b8a4e2642493c52712592496293897e91cf149c47349238a4e282a48bc527153124362938a8a91eb149c55048d78a4e2a72469c527129522de2938a6e9143149c52b489f8a4e293a44ec527148d22662938a00912f149c52e48958a4e26ea448c52713bd223e29389e8911b149c4f748758a4e2752438c52713e521b629388b690c7149c535485b8a4e26a242cc52714cd214e2938a709077149c46b48398a4e298a40ec5271141206e2938ab8902f149c4e348138a4e2afa405c5271581201e2938aac8fb3149c58647a78a4e2c3a3c0c52716091dee2938afc8ed7149c486470d8a4e2b32355c52715691a562938a928ceb1a5456f867513ae47dc56d46958cea1aac4eb46758a4e2b8435d89710a8e1a54563917d029219d234ac3d90d2904562938ae10ac2045235dc6bb0b362b7a35dc52715c213bc08acadb0c2e0452355c52715c22b6c30b8bb50c9625c42778e588d2b149c570870d061a275c35e89708cf320d47dd466d8a4e1a3c48b88fd0ca63392323cd2703363762318c68b22fa1a22311c2bb0263238c6e940b5816a04c46524599852233347d5434f8bb20d3a23ec497200d102e1be8015011e06243b54317843a0dec2cc816115960c5c90f863501b21ca43ab808f03750ed629c869486db149c0ed89df15ee149c5628fa708161f0211cc28f0f01089e04e8137191d076e29381db044e1f6456e422786da076c33c89d30472125c56941db844e0db429381db18ea150c8de89f283b7149c4ea81db23fd089e113836d076a31d48bc866d0f4e27121dac22706da45e423e885305c62a8a113c36d08a20ed431881c70332150c8ff88530f9a1f4c36a87bd044e1b9c7c486230a5118c61da86ab132d0db6323863106da19e66128527093e27da1b6c36d07661aec8ff87cd0f9e1ef4352864d0cf218b433546318a4e066424f86308c8f127c32385270ef61f6661289f68ef731d43bcc52713f1191e29381990c632b7442d8a8513aa150c8ff88530f9a1f4c36a86e70c46040c50d4623878a14d4311884a8bd7149c6e78a848a53193442c44579dfa3d1a1afc5270c610b5e2938f74849b149c3508a628493149c5668769145908a6293861706bd08763ff856d15960f44114829107a648b431f881b01b21d5c10e87ff045246fc56584ef0d1108a63ff856d1eca2b2c11484ef08ae06248e28617093610442f68423235a2dbc841877b00be352472c826505ad08a629382290c2e1f2472c42318a4e14a2114c5270ef21ffc2b68acb0ace13c432386170f92431441a82290bd608c41aa81b9049a28042a392108463149c1248a0114ae151c11846478c8e1ffa3bcc7ff0ada2b2c1e888070ef20564323880b0e52067c3d087d90356472c877480b900e46ac56548078a4e) (ReplayFast.packedGroup 6 0x1b4405f810d06b20e441ce85e102720ab43fa80951905015602a8359021a0e7c368839d031606342f08737082901561948fdb093203cc0b1868f017a02fc02a80cf02f738cc178804882c7201c4a089590592224205ec32909323f6c368868f017a03fc10a82631c6503fe1e682b102f60ab205ec3cd027e02f40048163032902f607f80bd0272018400e40f381e603840d1810d06b21b4424e81390bc202547f540f38b2a141c07081a3021a03ca154c84305660aac02485ff05e20aa2159c3b91086205c446887505e217fc1b591e4855714d41dc867d0f8e1ce437442a999a624ca014c3c510ce151c014419b9bfa34840cd8dd48527374c68e819b1bf503561bf81c0817b0a4c06a80bd08ce209207ec25515e203f404682a9146a057c4f883c506d22c5c58442a981fa09b6186808c84cf1f64133849f047d099e07e808d04aa2bc43ec811504ce27c48be814906e209b457f8b790d9a1ef48d08b0884db126c3ec425581fa02341ba88db1611092607e808d0ce62c2207ec0fd0fb2095408a923713e2092458440fd81fa2c2c57887d904aa045491b89f1076e150c21a40fd8fb2095408a923713e22bc41db84ef04da28d41999245157603dc1b180fd14d20dec71b426d8fb2095408a92370e4e27c212ac31f04aa2bc41368567146a1d1c584426d95e22c2c1548a3502be09b44f842a98e121c843b784c71611095612a811484db0e94584426798d22c2212ac7d907b21af44f88b130e621b546308b08849314d41e291890c961eec41f8f711616479c2b38a34847f095448e823f1196153448c824911462b2c0c3924509de158c284869a8493092431c890684ab1a2c124c919047e232c12488a3123a094e7fa824d82e60802124c23f0b0e232a11fc23f0e8e246211fc115123a0c3411f88a3246e22e211fc919044f0f1460c40dd81ba0c0c17c890c8447088c48682f112d904d6344813484470b9c17e880684231a3c108422185da0b9c44e421184c63bca0f9c31d1a79061669e8edd085e3b8a082c49f020a3f6c35541058422223c0af893d05e2061434a828f0c0207cc3868105047e2494219877a830b0844447815f127a0ee417885951eca0614291877b124a17fc1b091e484230ca429a893d04223f3434a4211927a007c49283610cce259a101c3b70d3108061b482108053071c2ff802883df2a7c54a88e903ae2a6a0f6c89503da127c45441ed937a07b44d88307040107b644a81ef132a07b44dc85431fea05cc8ff87cf0eda3ddc4db41ed83da26cc0f789950ace080c49042118c96155458b83bd0f61080e0f78995137a0da41a78fdb1359080659d89b683df26dc44a81ef136214b41868921175e30b440089b9135e20d461184ef03da0de47dd85ee83df26f42a381ef11520c1c2a241f5864e398a0f7c49f112907b624d889483a3052436c41b590b6057c44c411b865225aa087cb3f1f35041e31987de82032dd4075c0e90d81035e123829f04221bac7c1859f03060bcc8ae8776814b09dc3f040a18c0226d2033c5ff0c02281a007c8851469000e4de860713e100060e880a10006046c00085fb03a2073c00480a5036a003c01e80411062123424b806701d62c744288924800702840e881cf0202041c001800f007a035c033808d01d72e9458e819b178d0286075837d06f202840e681cf07a617b428e8115021e45342a089ab1c4e280a087c0eb06fa0ea41e982d914a22002075c3d3072e0fa2050c39707a60fa4087837d06f200042fd81d103a602641d48397039a06d400e806900d607b40f782af01d6028446688210e922d6a0f7c37d06f207440e9809904461e3c2798bf083db290c643846f166e2c841298b24836b00042fd8009001e125441841a18fb614b447e815f185a23220c8d16d0ced060e17982e511e906061ad86c082bf1abc12a4137806e00d47ff413386c625d40748904820706644b740dd912e227417e8852811348143864055911a205c3bc884307e9001e3e687d310961b543de86e72312001a014c3c51482048c06787bb00521b7c10081ed10d207ba00fc01f00aa107c1b68089000a127406e866512360b548f940dd803e022402a815e8113007c04f809d00e71a4c039405586b2153c02a83db023e04da02ac01f0d260b5c00280dd0382007c3498055011103761ac80050eae024c06e801f093204cc34989750451007e11e8005803e0014081809d06fa0db431a80e107a20602081c0050206007c0c183210d120a940ed894b112230d4497418384621a4c13187e88093202c2ff881a803f040c002844b06f60de434980490306007c23582d2803f060c002837b06f2112c08180490d260d6404f83db035a17b400f8a490f2a3bbc258822103ea098a0c1c37906f600141ac8fd102be0f6c0d687731722292408785cf0a21057e2258103009211ac34986611eb235cc1338ef682b3127400f4049916e216c44c8203112d001624c8359000a06240d681b10eae060c2ea849d027209b408780491fe6085c5b885ed1a92099441c4049835a060c0c481ab009104ce1e682b7043e459c61c408989e201ce2f6801f1cc50016044854f093201cc0de80050846120c246826d02be14f40ba87f2800b022403981bd000a12742a7849909c6139c257900702b20644158813310dd06463a081910342352412641918e9a)) (q (ReplayFast.packedGroup 6 0x1bdc7f7819f1a4d02960e780e301760e642a881f71d02121c0eb817309360e7c7ed80990af6058c29081e509ba125c2b7840f1fb602343a0868b02be0f1c1e483e702d603c40cb80390262053405280d781ae399c19d8445029e07b206bc0f11af2399c6ef8ddb1bca377406b875c826305ac09841638936125c2b7840f0a1214e42af84e10b8a04b41e383c902d605344718dd8829b03c40b5808d029a36040d180c710820812096c08d025a05120a6c14d1bc905460638a82829b080c6f54145811a05140a688ed121e23fc1f98908829b053457189e3156214d40a88162829b0534529864f13b107be03c802b1ba210bc6f5419f8fee3cca0a2c90b13ca2bec3278b028177038c8a481450756073c740848703ae02ec065c68b1cb902ee0e780e3028a0eac74084872292075c40f8497093e044c0c08fdb0176126c0c683a30132032c0cf81ef0b6200e40988377068107be0f785b50c2e15ec7f3828683df07bc0b583770f7107be046819706ee04c20cfc08d03de3fbc0cf837702d6188a0cfc19702d607643dc40cb81c6125c0e7814507563a04243914903ae02ec24d819f019607be13f83e8833f038c24b81cf028a0eac8a48e81090e075c40f80bb0936067c01d83a6834700ac81a8dee833f3f6c0c683ab013202346a48ff3008a065c0d182848177038c24d849f2292062c0a283ab0132125c0e780ad0bda067c1c283830b063f6c03680f70be6121c0eb80bb043e07bc2d78d4883df17b410d40bb81ee17b405d8571081e3524132820a833f038c24d85ed093e02640569149028a0eac24b808d039e067c7ed8e81090e0fa40f781d70d7206120cfc0e3229206340c581450756125c148819f01c6126c2f6849f013202b404681cf1d02121c0eb8197008a35240f7c3e906d21fe20cac3691202236c488414d93d62bac6568ab6828b05d40718497093605140ca80e31d02207c2a881f7073e3f6c0e783af0132023424381d703de148426e863f066e3db410f80ad16e217b46a48229032e053422b42299eda0ab436586a1017e17ec46a8a65149a05c452f421b8d42082e46a8a65149a0b3452f419581c605140ca81ef8abe0fb20cac0e3092e0e7c740855103ee044c0c081450316126c7ed81cf075e02641f4861303ca07bc07e8195090e158410d8521095a082c05685ed0ec206120f7c0e3092e05141f4861303de086e071839f0eba3a042a881f703ca158472a41e581c615440e781e483df038c1cf8e810aa207dc0898181018e184c078849b1fb6073c1d78099011a086c6c28d831afe18a424385210c7e07bc1978774843707b406386130c0e364c17282ff1391081610089ec832b24244f18697151d060629c8b150fc905160718e810aa207dc0e7848703ae06540e780e30aa207dc740848703ae060440f849b17b20e7c7ed83af0132125c0468145038a081405685ed032e05342f74205843608146118346840b427c14042038856378a0c0c1cf03020eba0cac68b0329075e2ae84d08347038c2a881cf1fce4014139856f081e3524243855d0999060634581811001065686585628303038c2a881f7073e3f6c24b81cf028a135c31e865f0e821b2c2488eea825b0da407b8181047e03f403c819513922784177812c832b031415d877d1b0106060c08079032a068c1798e288347270455581d715510656183812c8303060447588ab040623c20c0c61b1cad04ce326870c81c7038c0af809912de04cc1c081a281c70654071813301323f6c102818112be1e9c29382f30d650816634835b124d06064b1818112b906560998875013224c45da87b4830f05443da40f38622117a063c0c5018e07b2071c133030e01540ca80f301c6099a079c187065203cc0998099040a08a44938357062231744af42298b9a0d6c438420590ea24c41b086670f6906560c38133013211a40468055022a0d6c3d34187826623f40c38905047e065448984b50f8e1ce47ed838f11e5065609988fd013220740c38b7510da15440e784630a761f6c30b8153097a19b4254418782be21b404c881d02662dd447e41338266015404c892b02660ca408181330652048407983cf00aa1de433387a6826703a4099815f10da0f541e283c707d20d5458b87da826703a43ed8905013225bc46d40998ace026427787eb0266026427780e88267159c340809909de0356099890511b61f6a04cc187013203541028097032a010c9228333023220342a8848d09ce0fac2e28284840b49140c385510451065604c80d524860e6c9228187037a48bc0ca40998936026206ad2450d020ccc0c385670aa2402c2f980d5040a08ba06ac625006e0352117c567248a490c1ce8391030e06f43a582ad0d7238a2114d00b0be5065604b85f28133159c3f58099030e491431281bc8133491403a811f0d020ccc08985f30132025c2b38195063e04cc074872b0e4a241447983dd0bbe1cd4380822f04d5076e43688fd18d21f6a0d1c68d045106563cb890511e60ba441d4163876e10a41f040f3920a1a044a18163079e03ca0b1c9050d0225bc44883c5162e1f2a079c92f06b61f2a05ec499109d015624c805506523f6c111884f0c2615fa02acfdb065212640798055017a058c0ed82a9011902f602a849901e6210c1948fdb003e02341548941125e224452083bf029e1f1436d81dd073e) (ReplayFast.packedGroup 6 0x7240e741e5893e076e1b181da83bb0f6434941db91b6259a0e8c1d111b625f40ebc30d145507461ec8c2683931b743e386d50e620edc7fe8f890fbe0f7c2cb83010c8617ec1aa8a8f14be0c8c0e441cf824207547d780bf014e1d0c0e787310f7a0b0c57d41cf876e3ff41ef830106aa297c06f81c996262b22062c307018a09220e3c8ad018e273a0e2c5f9106d06ee2d488831189030e06389ed01862a5a0c3c293011903460688927126205544af40d18a4e061c43a40a7814e03420d1c3d90a4905460dd899b034627644478ff502e605444f391ff0a861f3c3b68f7713c906ee0a88baf13cd05460dd81c51162266c4f581a313b22e0c4e183d3111e125c4f185310bfe054414883f9061a273490d892882a303c430981511b05071624f888e8377068c4ec8567125227940d189d904a6223a0d1ca7313c9068659d8a90833f125c046419792e60c3450f411b86f61faa080c93b0a2a28aa075c197020203ac40b8fa70f763dc48f3811a832f03ac0cb410181d604044b58c35102d0406479864d077e04044b180eb102e14d40cb8567107e204a0cbc817184a201a075c31f01d61faa080c101102e03ac403845101c6204a075c15f12d6065c07588f2832f1d8c90187fb103503ae075896b0e8e25720bfc93516ea255a0bcc1a1000d047e08f801f0289044e1e48c8b21a616840894163823e007c0748006823f15b41e4821d02c2487c7c9837915960364285811f0eae00742c781bb0aea017c31b83190f560b7a0a6c35d06223dc438d87ad0e461a0c1a8896b051a48ca0a2c513000f1fc443680871192076c18f8535078a479c1868006826314e473b81e31792017c0fc412d8c9a045208cc4ef0379042e1dc83c31219033604c8aca81930324172835d126903261ae86c08183015c7c18042810f038c5654005800a24ac043830d1291021e0438005125605e40718954810f045404380c112920f5409a40c1800a0c344954087926e001449586390f4d0016002823f0532021c060837906fa0f9c08a88530c9a032410e865911ea215430b87dc8193021c0608379022a0c441aa877918ba1e9a060c005047e021c1aa893701d204543ff83b307be04643bc40058182045418880c9010e202c08580c1022a00143bc83c5038e08e2060c7a7010e0de45398936800b021c1aa8005022a0dec1bc844b10a624dc47a87a705860bd436440058f4e021c1aa800501820332002c12d1016021c00289370a5a08ec47a412d86220322066c6530a5a0efc188831f010e0d541be920310aa213c33f40c9810e0d540648955019a2dfa085c00511e903360b9817f02162522064c08706662524064837907a61a2408a8fd7186a1de2064c333129224dc13787a6818303841e881df03a21e9a043c08712aa030411f91ff0faa1ce411e893701d22c4c08a40c1819a021c4aa91ff0f9a1ef4060880b2436051408a40c1829a021c4aa91ff0fa21c2c3e687bd0daa03342a18887051e0f0c19a80fd24061de40e385350fbe3e2434f8f910c0a17f4321830f062a0c4c08a83c7068a05240ee87a701820a8406484ab03fe140c165861d08c103360438955126e007c47a833509320952043c0cd101604b41998949047a04c40438115167e05168d087a6826324dc19989490e4e1de2096c23f019a202c071894901d2045409683d309d2389c3bc40cd8262033411f80f90289033609880f702c6007c47a83c3051e49144a481c9093203f442783ef0f861eec383917b054e045406680870ef1058e00f88f505c624dc160856712921a1c3e687bd003e23d41f7849901f9053600f88f4828b02644a4413181c6212c4a4412d888e08fa08cc7310daa31843d34113947e15da086c27f0bd9035e501874714d902ee29b8463049d029e14d81511506030c4f140539162242c33988fe808716fc861401781c6005c0048b7b07aa010c34591a88087002483584d71001002600b83a10012029c07140098086038c00b849b03e20434029800907ae026424b808d101a0a4c056824510920234149803b09ce19e41d3404381c6005c24d81f100a600241ea83d7092e00dc02180bb101a139c04c808d0cf20da471b8285070902ee07180170742029e2a881cf090e157429084cb1001014e00b839b014e014c05d40a781c615442498465164d014e00b83d507ae026407185510986043408c81f10be6126c25780a709d6071406b838b0702251471d8e351c32345c0298e2481af154400b81f10be612bc27580e30e0a04641eb849b092e401c04c810d014e0f542b08835092e3eec2ab8144802f005c40f80170aa207ec24940bb822620142f940a5818e1c0c06189da81031c7c3a789ca802f073c07180bb073215440fb8e81090e075c24d839f0132125c0408017014a1a2c1ff40a581c6126c1cf8fdb092e02640a2401782be0f1c1e4816b11c6184c07880a51aee054400b40a581e21d745418d7a810300247ed80a51fce073c07180bb073215440fb8e81090e075c0b9849b073e026424b808d025a057c1e383c902d6035c7f98fef00761a840f782850102340206bc0f10c2605ac0468617029a17942d3883501ad04b60048fdb039e038c05d83990aa207dc740848703ae05cc24d839f0132125c09885b1179200ec73b812c8263073c07180bb073215440fb8e81090e075c24d84970d16)))) (q (q (q (ReplayFast.packedGroup 6 0x1eec7b8814d185a22620a6c56723fe22da004c437001105062ee8008827f10c4004407b80f6002209cc407001104ce2178008825710b4004411d8856002208bc5df001102de2ec80088103020405b4057889e3fba021c057008504461df867e821314e473b80370f25041600481f31fde0612080c14f02ee040427c83f082030dc43cc40f5822a0c8c54640e78532001a06cc94d0d1a047c49183bb01b21eec8c5896081b33dc45b1814c81ab1164086407985220f241e983ae80cf01e4004400f8c2606ec6c18067001d02560e281c6803b0254045801c81a706f40c340b984fa17b2053c0090f1a392a044c2ff060a2272040c199010101ae305814f173101a63eb901480bf3524004405381d2001a005c4050011001e06a87db00161a143e687bd000e468c609881d02c6239a005c5470015001e0bc8007120a1ffc40e88fd0b161f6a005c0871191002600581510012014c1e2805f15ce2b94297864480bf0024029805f143e2b940058151176a02644b9405f8012014c572800b044e0542004c06900d60024005815100be145424b8afb16a2242c0828b0280bf01a402f819e80d701ac02f800b02a20224113897c81130c34035c00900be002c080815080130024035800b02a22ed40eb400980d2160c247848d00122b2a035c6dd0f8e017c00591a502a101a6005815100be24945da896680bf017c220805f0c2e469c736405f8b0e017c344800b02a2125c51491e70f9a48e457d405f80160544344805f145e193c24f88c280bf002c0a891e72362193c014400b8016125c02f815f12a201a4186892480d3017c005853b1d0e0524901815f0e56259c328876b01d2087434a83bb12a20d74188832d0a1e1c5202fc053127a125c005c05300160224575400b8172057c05383cb0a72022457f8a2f121e002c14d87e50fc61e0c55b83d3052e18642bc400b82be02245178aff014e45f40e68a9500162adc1e982911f6214c40ba833107f22b3a005c0a722ba022454a80d90172243c0af8a2f22fa0f2c029800b048a0c5c4c0817701f2017c35486e70fa60ae429c81cd00d2366c5c0813f0326063c2448bab1b4e3684185868680d3414c0c0806b00d237e46fa848f061637fa02fcda3030237da005c15f011228bc05c890f014e1aa437286c701f20ae48ae80bf14ca0bac6d1812b20a6017c03b8069130248dc00540b9893e029e0028089814e014c49e815f12a202e43558089063e1cac1e580e7023e03841ac89251ffe034c0bb81090272022c7f587811bed039e3bd85ff0d2a184c0be40b9814e1dec029893d01120c7c39585ff10f643dc34a861310fa20e2044c0a70e1a1dec2ff90130f761f0438b8133077e02e43b580f50112083443f80e681eb014c49e8f7102be254491286aa8173029c09084a6814f029c07a811d017204441f78c9311ee474453f40e78c26045a05cc7bb023a03d4073815f014e143c4618a1723a2193430980b8823b039c0af85391f26023408e830d1451047607385391f26023407a815f023a474418688c2823b039c0e785391f2602348ae80bf02be45f40538613023a1f0c383830d1456281432583c31cca480419e8751141d04761f786770c962a4208bc617234e399207ac0e722ba02fc0af80a701ea045c1e9917d02ea0734298811d07de19dc32591a70e5a2a4208ed15d017e1eec3e1875f071213fc23f4117814e039c0af8a29167e04460e786770c962bea07ac0f514522e0c55840f582e2283c2988ab30c962cfc33b40e78d16039a053c5fb02ea073405391d107a203d40af917d0bfe24245148b8315620f4c1488fb110322d343c48331043a485a07ac0530bfe2b8a073c49f00a6039c1c8915b017e03d457188ff0bfe1af40b88aa71fb6065a07ac53901ce0e440f1839d23520f4c05780f51cd2029c157911f01f738cc3168e6281eb1d040118e6b1c6618ac0fa40e79fae127c0298ae311fe039c74080f7023a0b3455340e780a6127c0ba8ae30bfe23fc29c81cd143e2e0c7348aa70c260a441e884b301b20ebc0f180e71c662d340a08305003a08dc52c40a78bfe1804547405380a6029c07a8151022e044407d8a04822f045c088c1110d86068c0ed849715fd045e088805314ee0bbc0d040f583920442053c11100a607940ed811702a214d424b80f5151e029c1fb411787b2076c35e83b9092e172c04641118346079411f40fb80a6076c1ec85390d7a254c08b86e30222189c53f858b1521014e02981511eca03ea0e7c52d0a622bea07dc0fb03b60f6402981510d7a2b2c23981d081f7076c1ec805302a21af404680fb159214c41b091a70f65014e02981c98a6a076c2c887310daa125c0e740fb83b60f6407d86bd039103ee07d81f1034628bc1d985ca83e3068c4c040fb8766076c0f8815101f63d94046842506c20c441ad872f058a2aca0f8c5350f0e31a44be405383ca014c0f8889b0b16242a0f8c053063e08740e4cc2502a1014e0f281c91186033402941c983b6079447b8053246e1c9c0a8405383ca23dc44d8acb03a207941ec847300a5068e0d18303048a17b444441a383ca068c46a81c914a6297a0d1c1a30393125c0ed41a3839205440d181e503b60f6448483b90d6e1f1c39c86bd03df0f7c1b0808c8393072412b81e5121223842ff80cf003202fc1aa835701be23da0e4c53514a6) (ReplayFast.packedGroup 6 0x1634122814f9dd23a947728d3d1dae009c0958edd1b72053c2458ee6831f33d469b8d2d1f0a353a0b6d12909e904e60b690348183127c2f181a106ee168418f818f027209d413f85a70b4a163412286930bfe3a7c0a68ecd0426123424586eb1b9203047ad41a18342127c0d141a58abe2c8a0d1c48d04ea122c16d825f01d506860c785ff04fe16942d085e3093e0534349837d09ee02860508d5c832f193443941939d2604ac698418f893e00120c3c0df151106162b08092830704ac79b418180be400c0bccf431e5604cc6ae41719a4e392c0b7c12b1ca105366b48f3b02563c820a2cf11027e3d0a0a0cd5d1e2202860958f2a810302040b587e71bc1000e00181ed0c060282089c96f16c1038e24c800681af2ed44ae406d80da22440a283b901ae07b400f892706c20f7c089872f01c63dc48ff895a8227035c0f68145003e0502074c0670349035e002806d11220d8c300806d11220bf4125867480e71614003406d80da205c7ed894f00e621d490d830d124d01ce03688171fb6253c1e9814d00e61922036c06d10ea0c440a681ed01d225dc06b894e81d303a4194800680db01b44a7814d03da143c3dd811280db0ae40a681ed07aa3db442d806d05c1053607480070652047c0a0c927061a253a089cc1310e1015602a811302ee2ed403b4129817e052410a80fe8243480c0708614822705dc4a740d181a21f240b586171bad036676d8ee10256351206ac19f0009031e14782e708e902ce69e812b1dad02260a0894080f33dac007c1d906850006044805300f2000406680b31002003c24d8678801f0df43308759209e20d40908b8905121a74051873f01261ebc2e881bf0cbe125c2c0863d0c1a031c91b8f6b0b56056c1ce800f01e2081c91040c786fa04841158317029a43ba059cc23100101e64008053106a179c7ea80790bde0de41f280d51cd901e60298f6b01b1000604483d300023ec40b78f6b00a6048403c81791b0101e630b807905fe04b472c40799f62031c24b8914800305bc04483d31ed6014c1be803f02520f2414881131596152431f8617000206f4416826520563962000c3c905220f4c31f837d035618bc2728241229e02cc000807882530df401f816f07a63dac30b81710112048469281291b0e05e624b80f082e30df47b580d482df0f4c7b580530796185c91680d99cb20356815830502590226223811f000a05bc17f808907a6047c1be84e91ed624d408f81ed18d2235a064cc351269014e029807b89e22b2a029c17102fa01ec09080530c2e1f2408f80cd015e38f406c80c907a6410427483b1072a092c43b867a80f705c4090805302fa03340dc837d01aa01ec44c88a10e8e218a0b1c16302f105f60b8844681ab1f2406a41799a32347c08e8d1a82e313bc56540eb81d61b020b7c00503060bfc4b6416d825a0c1c3f3416382c639140958e4e82c704cc09f8e4082a30544183830114d9054657a830514b5012616d8299000e3bc416384990091053e0fe85bf008617c437c86ff0a0a438a0a6ccbb02dd05061b188db12c9037e54b80df011a1fb41ec89170d7a17d47fb40df8c722a5a06bc86b0df9035630b8d2480ef035451180df141201dc1e48a3901ae24fc1be8317245a3f744cf8a11073614d490483490f9a28644a3871881af28e406a8a2312c201dc06b88c706d205044cf880116ea193c50c8a3109420ddc05b86791c71050606a8a2301be28244b0807722fa05447b28149142228c487b8531143214a48ef40df81ae231c4b080df0efe050206fca3901aa288c50883d300ee035c463896105fe037c4cf917d22ba0f2c01e80bf09d23db491685b50a5205b46318c15051a206206fc0d70d2e231a06ac0d7118e25840a68a3880ef01dc511896101aa24fc35e80de81ab035403b868a81ab035c4638199147227fc23880ad0936258203bca3901aa28241e189ff01ae231c17b814f127e01dc4b085db0d7e28c40b184a1015a34fa0b1c961094217b206ac16314223ec451c89ff0bb6035c4638305029e24fc03b8e2b01aa34520b1ca39028e27fa0a8c0d7118e25848ae8f65017e12e4518414f947227fc0a78a090bb6035c463830512c20dbc3008a19246e041c4cf414f93fe176c06b88c7060a053c0a38a10829f486c294861702263bb206fc0df133d045e08b866e81bf28e429a8fcd1412053c1838303118e27fc0a88a310bfe2364067835506ae02fc06f8a1882a312944b0414f92c2292c0a0414d94a6050624b8a3081af127c4b0409fa44a252a039c3c5078607b201fc073037217b406b803f0282394a01fc0d7035a00fc04f8379036645f47fa8355205602dc0a6854723a505364c989fd1f4e19348b640d7813e06b401f8379022a17b47fa8617025a035c08b8e60801f03c400740938126394a04fc1b90195024e726811d1c8501ce24d803f837200fc0498007013e01cc08f837921ca185c3e481171e8a16ec74d8ec5048e3ba2039c093000e027c0394093812600fc1aa811f06f2053417b8935077e19340a787c10e2e1a94195825d0cd5053e08f85ea829b0de41af40e982420512049c0e906fd00fe0498355007e225a049c093028a0de445081b303aa3a1c0da85231859024e1bc88a10372027c049864d029a216c901841110b2185c431800b1e29053629a83791142193408f889d1e12)) (q (ReplayFast.packedGroup 6 0x363c0da8d98804f178c018856f0b4616842d285a7002200bc012804d092e013c024805d01fa11b4122804b0dd60144038829f091e1e740138053064a00b472840719d2e363409580708097012c1fd812b1b663634038c77d1a6501762f180310ade168c2d085a50b4e00440178025009a125c027805d0093169c2d28e0b1b7603643be88470092365202ec04f006200bc02684970ade178c2d185a10b4a169c00880250c52014424780531d421df442380491b31014601885a70bc609146e18db302560fec67f86eb04ee40646db80591b99013e018802f009a1694262404d81ce25bc24c801f109d00b600885a10b4617c431485bd000a045407a861f093e0b543084025848a1234245805104ee15ac038802d1a9a3b6c7458dbf1e46049c01282c1029d00b6241848b02ea017402786291ebe3a846b78dcb19be049c0268f4f005a02862678102809f382c633807d1a8a00cc37986b51dd63d8c2678e030532013a02ec483000a125c24f8c31047e133c4044051848a0b6c163805d00a239ec7558ed11d9e0c9414f862914fa0c8c08a4051814202ac02180510f5e3732055cf61069a1ebc70340a18df21bec7f8879f00fa0fec0da8ea080fb382c7ec8ef480bb3ae476d8dbf1e4606d43d2804280b315bc2b990870341014e79e812b1add0146021834d1b3900be2f18175006200442d385a50b423be47808ed518f63a2412283fb0dd61e7401782771a8e04ac77d8eff0916120c2b58f03099e18a4002402f9d5e06d4781848b091e00ba01ec347027100c62d08031106a399a018c06f0d12125c00885a70b42168c018803d0b4e168c20e404988da0a8c0c3403d8d161024222403186863db4345402f9df63abc74483ad1b7900b6012814b222d009e6b88f2502563cfa00dc12b1e6500462d0827f009200b4008801b024e348200dc011005a006c02482750b42122c01382c1057a3b2a013c01b091a09d424582db004e178c01780c1001623c2017c02f092e127c477402f800e126440d40118022006c2b785730dea2002008c02d0036012413a85a7005e049c7078e1d053e00442458e56805f006c0168027009209d413f85a7048a344468983fb0dd63e0c021848b1a4500b600d8031005e00b4246804904ea169c6cf8da1053e00448004031891a16846d5402f804e006c246804904ea09fc2d385a1048a33cc6788cf707f61bac3ce848b036a33e2016c01b091a012413f802d00a600bc2b08db0804f006c24680490b4a009c41180270036012413a85a70b4a16847238e0d1c360a7c008848b1c91009e13f85a51a31006e01385a5003612ec3448027803609fc2d28d4d1e1a16842d2801b1e42006c2d385a51d1615cc2d085a50092006c0138245004a0ff43758f830cb6059c6df848f1e45009e13a8eb31d7209d47588561000a18a475a87ab1d6d006e02482750b4e16842f18245003604ac0138031007a39d475e83fb0de61ad40288ebf1d821584017848f033245546da40518c5200142b08ec0807b00c42f1801b025601242d385a1048a00f402885611e7a196c37c8ff10095014600d80510062009c12280590d6200bc0cc837d02fa01f202cc0050062006c2f1812b0092169c2d085a3048a3fc402e8f391d1e00bc02c81b71bcd01761fd86291d21012e74b83fb1e7500f624785e3003604ac01e88351e8100f6018801b0bc604ac02485a70b4215cc12285610f563a547338dc1053e0fec15e81270dde1c440ee83088063178c00d812b009209d413f85a70b4215cc12280a11d763a341fd86eb1f06196c79687ab1e61006e024827504fe169c2d08573048a006c6958d351aa206e41fd402f8bc613da00dc02f04ea09fc2f1801b006234dc0db84f704fe09d42b08d3a803700bc13f85a70bc61bac00d8d2d036e068c27b401b809209fc2d085e30b1a0914019804b07f6084c883829b1aba0c7c67581b709ee00f424f8497003500c6122827f037a0122017c04904ea09fc2d385a10b46178c122805d006200bc0c98d551a72359c1fe83ad207e1bac67d8f8320fa123c6b5405d9a0e34146818d0900ba00cc1fe83ad0dd633b47c1907d091e342a017c04904ea09fc2d38245096e06ec0c78199015606f469b8d29036200bc09e8d0e81570dec1be80490e7a02ac0608138837b170402e8f83203241f40e581a10986198c67e848f1ad906ee024827504fe169c2d08573048a34ac69a8d5100b206e6375879d036a354c3d58d56836b18a42f882bf0b7e187a0c7c4b70062012413a827f0b4e1634122818f081a1cf43a28f830d460164694805d0b82072c83e8cf1091e34ba0c7c5e308d20304253818f04fe169c69681a38ac234ca0c7c4690bc60304253804904ea09fc2d385a1048a01643758f832032068c0508d37053e017483e8271031d068e13a827f0bc6158427a84c31a76068602e885e829f18a4104404984fe16942f18049091a02cc0a780d90d220df427b414f8bc6169413f8049091a02cc2b080d8816702cc76e40498b4e382c13a827f0b4a16842d185e30b1a09140d0837d0092053c24b808d093e15742b0856903463b646a0812b17fa317c0b68ede83471d740338d14809309d413f85a50b42178c3448048834309d413f85a50b42178c0d08691009303642458048834306842b08e328343169c705827504fe16942d085a30bc6) (ReplayFast.packedGroup 6 0x4d41ce804b079a03840ef833904b1007600e8173010601c402583cd00aa06640028087026a0e7403e87f50b5a42cc11e83e50066227c1c68898803b01cc02583cd004e144c0038215087e0ddc5b4801c80fb144c003804b01c201b40b98071241a01f4042851f0dc208ca042c055000a021c4b58365113101f609a83e50a26001c02580e100da02fc013800501f6033a039c04b0a260d64003407180e2007a025c513000e02f403980270a26001c34480830c26012c7aa82a501b60562038c3d30269012e3098071004e0014043894b12821a3c08585311de2012c7aa407380aa01cc03680d70106001403e861300e601b422a80c7041a0a72039c0e500fa144c0039203109e184c03986891de101ce00282f905ce01cc11e407d80e2243401380050a26001c03e9203109e184c72f849d016d01f60368055176a235a038c3d9003d015600f80550a26001c901808d00e20584318844080e3144c02a80072406023408f86170f9201c202ac05500fa08c202ac05500da009c002894312de1a4c07d801880fb04d402a800507a6258c0a388d306ee08f202ac01f16ce01b4043801f023e0154064892280ab0154043894d00da043c002405580da007c01380050a26001c188835d0a6a18043268111041a015404e837d05150156188835d00da14d432680050c02044408f8087186a083a025c62b0ac9011e02a8e00804f009c2e48047009317b400885e4808f144c24e8006804f009c023827f0181011e5d880268067021c019800505da2f2a019c04b12c5009e2eb8513000e01240608027008e01cc03e83cb006609ec0908513000e480c4278377000a021429184fd0a621e8448b8933017e0f0c079408586ee0d5428980072406213c3e481908067144c003920306aa175c00288590bfe14c4019819080fb011c02480c1004e01f408f806d010e144c00383c5010a22642f688d3013e1eec3e286df0db61c3c12180f7101d027e0028513000e1adc2518858810b011c02480c1004e01f408f837701a101f603680730bae021403e80050c02041a03ec07d11390216002822105ce01f61bb837d02fd01ce44f837701d5011e01380050d1a02ac060802706aa001404380470bf601cc03687df0f763dc400c809f100d01ce2d08513000e0f4407080dd223e077a023c68d0a26001c24c8047000a05ec7344047800a1e444a040278182144c0038085004e09ec023840323f9011e01380c100e6011c34990f706fa01f44ab404786aa011c4ab91770235011e043892301b2011c90a806d020224d206cc0871246042c3c2890c80e7021400286010d1239a2013c08700922264060808506aa175c00280e70d0e1f343de868900e6170c06c82cf0fbe01b4023802681b3144c00280070bfe036442c85a701c501ce289807281cf144c43c8006810b168407380850c1e17dc918801e81cf2fc400f40e5800a088c5a540e3894617a206ec513000e106c14a825881b3144c00280070bfe180442c80e51139030611e801e80931a2441940278a26001c347802707a203847b280490b323c0a00fc513000e126400f40ab844638ca00fc01f000a023404380890156252c0bb82010f9502ae4b780a187723e9425a401f8a26001c00f868d000a020c309884f01423bc417e8087124609bc46b40a1810e252c4a08c431219020e28980e280fb24d41ad88d680e3184c4278e6480b308fc014c02900a60f1435b84270f7500a656580290c36014c1e286b70f821a94003849b00b201c445f90f711760d9c08b4071800e3fd47ed856702e6023410088f080b3001c03880590b0501c646080b70c9a0d74335405d86e2065a014c02900a50166247848d002d014e02c88c50a8e017447c8053120200b445986850f9a1ef48c4891080a7014c45980590e4e2312029c05d11f2001c91b80530119017648880590e8e231202cc0591202001c02e808d1fea05cc100891080bb01642c3890080b3014c066808c80a70f640ca405191ca014453988de80a32b2c4728053117a151c8f38fb500a1014e00385671fea09344494051800e468c8d091891126237491b81ec809f234461a88a6809b05dc7bc404b861a25aa024c0e107a221fc440815703bd010e91b821c807b2f240f34009896e0022019c64b10c500c60058c0e805b001c91b823f22fa05748ae815f078e2b2c24d8e85016e00b43948423005e02b42f6805f0ac23c7c0c18d64805f0f1c1bb8f6d042a0d0c041918e805b001c29c849b0fc6184c353875d1fc6397c2f680111f7617942e1859c804f0374002402580a63c8a008c031002202bc01785e302ea00c42d385a50b42168c12280251e423d7474f8033222e1bac3798f830d6a009c6e4848d091e053479d8f5b04ee3bc48798ecc804f09147788027029a3cec13b8ecd0b82072a013cbfd048a122c2418f5b00863b3413b856b1ad245540508f4c804b00bc01880110b4e16942d085a30bc615bc1228025009e009c03e8ee101b21bac13b90191d56016477b4027809e00c401785a10b4615bc2f185a50b4e0044012802702de349a013c027009e00c4017804d093e16842d1856f0bc616942d38011004a09dc7118e15075a3cfc1a68e050b6200f2013c04f006200bc02684970ade178c2d185a10b4a169c0088025048a012402e80fd08da012c375879d00a2123c01382770efa))) (q (q (ReplayFast.packedGroup 6 0x1840028e6280c300cc039801502ea175c0308071168e05b2030c13f01ad00d605580eb0c8e3802019c03301263d247a98d61026602a4799403381f62b2a006c00d006a039a00bc015018e005c0af868a802f00cc0ba806d039a44a400b809f00e1010607e80410229017e0a98155123d01660a480e080ab005427a404fa2ce0ac2022c3c90c29010e417909e807f06b4008401d8352004200ac07b002a042c0258fef007e01bc0b8401580f600fc00e8043008a022c03980dd002a2002022cb1d17f204fc5f6404380f6022c059401d80de00fc03d801d1a4d00fe0d78010802b116c00a863a803b398c0998e50802300043458acb01160044071841914c1001602485c702e10006565808b000a007c023809f01fe03ec2f684db06fa00fc00e80790172012c082801b000208fa00ec005003e17b41be808b01fe146c28480fb0cf2027c0ba804b04d2007406883c0803b022c002801f0bda0df40258091009215ec33c804721de007477480010eba399a00ec005003e17b41be804b012243bc0608047206a030c0008d7e800b007c002801d00221064030401d809611348744005800a012c021808b003a032406c8045035610e4273401d803a011c11f804306f20df40028be30096013c02c88a6809f176c30b90351d3a3bb412d8d62803b00040458e28800b0154035805f01ea010c045801d00960df41bc919f008e3f441aa856700a614c404e8005009d02760a4915f08861ea446840558116000400f805480d7010c1be837900d640aa03ec64d0b2501ae021837d011600747e8826480bf010c1be808b06f2159c0d580c9009e000430b8ee31c6204b42ed902a809f185c023801d1fa208fc81a804f0bb609447764043808601ac02f807d01c501ae04581c303820624021815b03a605d400f8f7f00d6024a021c08b0382070c0258617003e401c021801c80fb012c04581c3038206240ad81d302ea007c035cf7f003a01f42444045808a20d420b40418a6601aa019c06d039a011c04e804100661fbc0f085b91021031e07280370b623fa48354081928a020205dc865115d02ae304809c81471cec850404180820114055403d80da03241e5873b0079015e0378d2680430084690805702f201bc7aa81331e750276039809d200e011423d8477225e2c8c2b980a30286022c200405780ae00840a0806f0299015e72a804b00ad028e02281430f2605a2010c0210216348409f8e5e8043012c01080a3198a32342d286ec814700845fe848301461b140638fef1e85028e010810b1e35008601080a31a9502a602587af200e034a051cd5d016613540519007033602a2051c0b309922cf45fe80ba8043028c72a80210165037604384831645008601084d50096401c0cd40b380961b12010c0b322563a64130912b1d32437c6cb848d009603746e2812f1bda00842c48f4a8167012c054c08d01161b12051c5d7028a01bc790408f9e4e3d040958d72804b18a4012401b8166006c00381410c52023a04fc5c30091025e00382b0812735847a4813f1e31023e796808f1e2501c67288071023a04cc6a640719aca04ac78f401b9e32006c6b0400780de0244430800700e2394c09f8d1c80e3024c241807117ea03dc032845b1001024e430809280ab015477140918e820122047c12b1abd00fe8368453008a070a008c011007e028c04b802380961042008c011007e028c047808b008e024408081031002116c26f81bf0096120c1398023013e38a4248885d0151040e045837d015e21340df807d0f35040608084ad09b2040c0d984210212041c32a922d0ee1042604581b308ad040e04f81010a12022c3458082820306cc047808b0202056c41541018116027c24181d3015303dc72e4091802200fc05180618116024a008c03f014600442f285c70cf2022c798403f807e040c045806100ca02440808092807f022c01f80a9006e06fc08484df1001042e2e380488213022c72640a9808e007c0544107867e185a081c107008e040c01f8e34820f114c0458047020600ec794844d1f0e19a479741038076019421e80a88203139c2e286ac81ff027c02486791051013e02788ba8187030c328809481f7012433c88028087137c22b40058086001207bc1a5000903d608c800481e7061400240eb833e0012073c109000902ee05d800481cb04c400240e3a3660012070c3b50009037623e800481b71af400240d989f6001206bc4c5000903463be8004819f0ffc00240c9a2fa0012063c4cf000903068ae8004817b46a400240ab9cee001204fc549000902762ac8004811713bc002408989da0012043c54b0009021625080048107158c002407d8abe0012039c55d000901c62ad800480db14e4002405f8a6e001202aced7027e34f2025c4970009011e24f80048067475c0024027944217fc51340238916190200fc49b0009007622e805e800f12ec002c01f0462001400e80550332044a002c08300e601c402583cd004e144c003803301c2001410a8b2b01fe20542fd81650c42022c10c90cf093a01540cc802709ee0602002c04706aa00740418071000a098c04485ff0a623bc433a8023100e186c1084047803a1a32019c01d0d260074002806d010601c402580271c6603ec13180cf0252048a00ec01d026a08f41f2803300aa00142898047000d00ce11e8513000e) (ReplayFast.packedGroup 6 0xf2404b90d4801b2e2c001400b800a000c1ea809b1eda001400187bf02be02d41ea800907920fa413c800307921bc4156808703162b2a004c00302be184c22280951b0500160cc801f0105000e000800500ee18e40008005009601dc004800313320164000864b004e30443e08767144201e425f40098002012c002807700122854510815300f21302004c0090b160452004c3750fda0312002c01f000a01b4004868b0179002600b8054800b000c00281ed0012000c0f6802d0161002600189e113ea0dd404088cf18250016001800b000a0dd4004801b0d9a1b3c3de8733018a0092004c08500110016005800313c2066400f80048013000c005800906ea29cc4f680a113e90026001800b13c227744ed85ff0c9630443e086cf0ea61a941b4801f0011002e03580508007000c0068375018a1ccc367868b003e01cc023400580ce1a2c01b80051a4e17b4024800b01520634086857b0b66209c032400d8006022c5da804b15d9002e00280691a4d000e0058375000619cc54f853500fd002e5da8af48007000c5ba811480070dd41e280030ce602fc1f180078e621b54044804b01f9000e1ba83c50a6a00641ef4001803e000c01f80eb0b36000401b80490b92012c2f6824500ce000c0058011000e0032008c067003a05dc026807d03d5002e0858e51021600a2003c03f0192030468980111c39000e00f80330002001c0f48067001600dc2f6809f0092012c2e48003015e349a001c06703320084001802f006a15dc011816b137e097c0488d00806f02dc01b400b816e002c01bc0371cc5002e0258fef007601c4005802b13b500ee4ee850f00561122005c00b00e2276a01bc0b700de394a019c00101d6007c00ac0b7002a012c7298e5d013e008472b86291c510006003830d01aa00fc000843b13c1009616189f48037011c0b98024801b019c00d800d004b1a2c002401b8d16349a003c007003e012c00d800104d9006e0ea807b0036009401d8d88804b006c01281d5014e00da012c1d500f602ec6c4401b83aa027401d80330145001e00f804b000e00cc04640078036001c04e8bb501162bb200dc0670049001e0038001011a019c0f4801b1a3e02dc012c0fd014a1b5c367804c8037001c0228001011a019c68a81d50bda042c04f80490b9244943a085771a42023c02e846500a6085c140835506ee010400d806f004901161e4804f00c201243a090ef008a09ec2f6406182c61234049400780020f240ea80830186031c0278007042e02ac03040078002075406183c905620ab4003904c809f3fcc02740c781720112051c08d00ce01bc6c080c31a3902761ec868b013a1b7c1198173003e001204ec6d30e5e027405180fc815f043405740238bfe25a2005c02300150026004800a808f03a40054043808e010a034c04700d100f6023803c818b2ea400540c3808e1c4a05fc151001502ee062800a8167011c7f4406780ce002a056c047213d025602380948157011c3b24087810e1d6a054c0470b61029e445800a814b2d44005407f80fe002a051c4d3001502763a1800a812704940054091808e2eca047c0471719022e327800a811308d40054083808e02b2040c2fb001501f607c800a80f7011c078405d810e124a029c04701d900c602380ee805b0bfc005402b860e002a006c047007e003480a402980de3932010c00700de3952008c047015a028c0178c0c8017007c565800b00de002c00284d509ae011c11f80b70022012c000808d1eb217b47f783691e0e09fc047400b810e011c11f800b0106142407f80b71e91002e0238011009600040468053047e002c29880b70052017445a802d11f5002e023804b000e014c11f800b00421d7405b802b1e1e19e478b402b8022012c06c8fef0b5e00aa010c0470096014c005802121d23c42008c0470022240c03d804b00a608fc2ff864b0cee1f043e187670ebe007c018407b808e004402580530a56240a018c0470096014c298823f0bfe00c203cc01f001501ce0b9800480e3002c06b406b802e007c02a4011808e08fc0258053096a1f1c39c83b9002207ba028c68b019d0046066804707b2036c11f8071114a151c008805107720bf429f4011808e0f6406d8071114a01ac02383d901b601c400888a480e3011c11f8363009623640294011808e0f6406d8363047e151c8f382250f9e1f541c3871d0e720d4c1a8837302e608b44538011123501ae3b488ac802f011c00b40198f6600646ba87310c8617ec05f86d502760ad2015c047000200ac0238001206a185c0b58df080cb0e04040406181e6029a019c0010065016e00080ea807f000406d403b808e029405d8052806f011c02980f10afa037a01acb75006a27d44f685ff063e01f430b8e650e82458442b40358ca6054c18f861700021e2a019c0150195005e044801680470dd41f187350e661d5436786a50013019c05b81a7001219c200ec5b70341001601d801d008e008c0028e01033202b401a803304e606640568245014e122c03285b31cc6388c7198e151cd6016c6c44035833200740238023000a00d401b8765014d00d601a8e00803b011c0028e01003a00ec0cc80ad04fe00d201dc005002203aa00ec005003a03ac0028047003a02b413f83691c7d00d671f819d1bb100ce01f82790159008e002803b004500160198015006a)) (q (ReplayFast.packedGroup 3 0xfc003801f016e0d8c33740078002268c1db80070b21001602d8003803e019c0018057003e019c68e8003803e06640418003000a03240608137007a3db405683770026018c0048283042a012c01840098172003a002c001000a01dc00580090332010c0068355006e012405c857b068e2ed44cb400d8002001403b800b001206640418003001a265c3258377006e076471e400d8002001403b8075078a1202005c001000a2ed44d1400980020664021800500ee0c7c1b8805f0ca2185c6f78de1069637c405b8c6913450016002800302be000c0258034800b012c00187bf02be02d40cc8005001602cc01c800d0012) (ReplayFast.packedGroup 1 0x56580010132000c0754001800e007c00180050002289c00a8938800f000c075803f000e00ac7fe87330d4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26835 : (runProg 6 (evenMask 217) (s26835,get4 s26835 0) p26835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h27 h44 h60 h62 h63 h64 h80 h88 h91 h103 h104 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s26835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5203,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6334 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 Z2749 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z164,(R Z4655 u106 106),Z164,Z164⟩,⟨(R Z1036 u88 88),Z5434,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1975,Z6536,Z1975,Z1975⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7506 u88 88),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z329,Z4850,Z329,Z329⟩,⟨Z1218,(R Z5769 u106 106),Z1218,Z1218⟩,⟨(R u45 Z2305 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3512,(R Z7726 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z539,(R Z5017 u120 120),Z539,Z539⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z6112 u16 16) u80 80),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u113 Z2515 113),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4194,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5259,Z927,Z927⟩,⟨(R u103 Z1808 103),Z6390,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2829 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z186,Z4746,Z186,Z186⟩,⟨Z1111,(R Z5499 u120 120),Z1111,Z1111⟩,⟨(R u104 Z2067 104),Z6578,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3325,(R Z7563 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z353,Z4906,Z353,Z353⟩,⟨Z1316,Z5978,Z1316,Z1316⟩,⟨(R u109 Z2328 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3578,(R Z7762 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z579,Z5068,Z579,Z579⟩,⟨(R u93 Z1492 93),(R Z6164 u59 59),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2549 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4333,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z986 u91 91),Z5316,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u104 Z1850 104),(R Z6444 u59 59),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2942,(R (R Z7444 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z255,Z4771,Z255,Z255⟩,⟨Z1158,(R Z5577 u120 120),Z1158,Z1158⟩,⟨(R Z2162 u44 44),(R (R Z6648 u44 44) u59 59),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3384,(R Z7604 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z440 65),Z4932,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z6016,Z1354,Z1354⟩,⟨(R u45 Z2386 45),(R Z6824 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3635,(R (R Z7796 u59 59) u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z616 u80 80),Z5104,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1508 29),Z6218,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2591 49),(R Z7143 u59 59),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4516,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1005,(R Z5375 u106 106),Z1005,Z1005⟩,⟨(R Z1894 u39 39),(R Z6478 u88 88),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7476 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z287,Z4803,Z287,Z287⟩,⟨Z1202,(R Z5643 u120 120),Z1202,Z1202⟩,⟨Z2236,(R Z6700 u64 64),Z2236,Z2236⟩,⟨Z3462,(R (R Z7659 u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z497,Z4973,Z497,Z497⟩,⟨(R u27 Z1419 27),Z6062,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u104 Z2478 104),(R (R Z6868 u44 44) u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3677,(R (R Z7851 u59 59) u64 64),Z3677,Z3677⟩⟩,⟨⟨(R Z719 u80 80),(R Z5144 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z6296 u16 16) u80 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩,⟨Z2651,Z7245,Z2651,Z2651⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5215 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1735,Z1735⟩,⟨Z2757,(R (R Z7398 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z172,(R Z4694 u120 120),Z172,Z172⟩,⟨(R Z1040 u88 88),Z5455,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6548,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R Z7521 u64 64),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3311 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u103 Z333 103),Z4859,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1222,(R (R Z5798 u106 106) u120 120),Z1222,Z1222⟩,⟨(R u109 Z2314 109),Z6759,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3536,(R Z7734 u44 44),Z3536,Z3536⟩⟩,⟨⟨Z547,(R Z5025 u120 120),Z547,Z547⟩,⟨(R u29 Z1470 29),(R Z6122 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4231,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z933,Z5268,Z933,Z933⟩,⟨Z1818,Z6410,Z1818,Z1818⟩,⟨Z2844,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z190,Z4753,Z190,Z190⟩,⟨Z1139,Z5533,Z1139,Z1139⟩,⟨Z2083,Z6586,Z2083,Z2083⟩,⟨Z3337,(R Z7575 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z365,Z4911,Z365,Z365⟩,⟨Z1327,Z5988,Z1327,Z1327⟩,⟨(R u45 Z2333 45),Z6793,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3594,(R Z7776 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z593,Z5083,Z593,Z593⟩,⟨(R u93 Z1496 93),Z6178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3827⟩⟩,⟨⟨⟨Z87,Z4351,Z87,Z87⟩,⟨Z991,(R Z5323 u120 120),Z991,Z991⟩,⟨(R u104 Z1855 104),(R Z6450 u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u60 Z2950 60),(R (R Z7449 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z264,Z4779,Z264,Z264⟩,⟨(R Z1169 u31 31),Z5608,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2217,Z6660,Z2217,Z2217⟩,⟨Z3397,(R Z7622 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z459,(R Z4945 u106 106),Z459,Z459⟩,⟨Z1358,(R Z6028 u64 64),Z1358,Z1358⟩,⟨(R u109 Z2409 109),(R Z6841 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3644,(R (R Z7822 u44 44) u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5111 u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),Z6238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2605 113),(R Z7166 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4535,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1009,(R Z5386 u120 120),Z1009,Z1009⟩,⟨Z1924,Z6494,Z1924,Z1924⟩,⟨(R u60 Z3067 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z293,(R Z4809 u120 120),Z293,Z293⟩,⟨Z1206,Z5712,Z1206,Z1206⟩,⟨Z2240,(R (R Z6716 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3467,(R (R Z7670 u44 44) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z507 u106 106),Z4981,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z6076 u44 44),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u49 Z2497 49),(R Z6877 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3712⟩,⟨⟨Z724,Z5152,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R (R Z6304 u16 16) u80 80) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2677 u120 120),(R Z7263 u59 59),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,(R Z5228 u106 106),Z906,Z906⟩,⟨(R Z1760 u106 106),Z6358,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2783 u120 120),(R (R Z7405 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z176,Z4735,Z176,Z176⟩,⟨(R u93 Z1070 93),(R Z5466 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2022 103),Z6556,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z7535,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z340,(R Z4869 u106 106),Z340,Z340⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5853 u120 120),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u109 Z2318 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3547,(R Z7749 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z560,(R Z5047 u120 120),Z560,Z560⟩,⟨(R u93 Z1484 93),(R Z6142 u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2524 49),(R (R Z6975 u44 44) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4258,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u27 Z953 27),(R Z5278 u106 106),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1834,(R Z6422 u44 44),Z1834,Z1834⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R (R Z7431 u16 16) u80 80) u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z4758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),Z5542,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6596 u59 59),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3352,(R Z7590 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z380,Z4921,Z380,Z380⟩,⟨Z1336,Z5996,Z1336,Z1336⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6803,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3615,(R (R Z7780 u44 44) u59 59),Z3615,Z3615⟩⟩,⟨⟨Z601,Z5091,Z601,Z601⟩,⟨Z1500,Z6190,Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4388,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R Z5336 u120 120),Z995,Z995⟩,⟨Z1859,(R Z6458 u88 88),Z1859,Z1859⟩,⟨(R u60 Z2962 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z270,Z4786,Z270,Z270⟩,⟨Z1187,(R Z5618 u106 106),Z1187,Z1187⟩,⟨Z2222,(R Z6672 u64 64),Z2222,Z2222⟩,⟨Z3437,(R Z7631 u64 64),Z3437,Z3437⟩⟩,⟨⟨Z472,Z4955,Z472,Z472⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),Z6038,(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u109 Z2421 109),Z6851,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3653,(R (R Z7830 u44 44) u59 59),Z3653,Z3653⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5120 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),Z6256,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2615 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4556,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1019,(R Z5408 u120 120),Z1019,Z1019⟩,⟨(R Z1945 u40 40),Z6510,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7489 u88 88),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z297,(R Z4819 u106 106),Z297,Z297⟩,⟨Z1210,(R Z5721 u120 120),Z1210,Z1210⟩,⟨Z2277,Z6734,Z2277,Z2277⟩,⟨Z3493,(R (R Z7681 u64 64) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R Z511 u106 106),(R Z4987 u120 120),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1429 60),Z6086,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2507 113),(R Z6882 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3733⟩,⟨⟨Z767,(R Z5161 u120 120),Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6314 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2682 49),Z7280,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4163 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z922,(R Z5240 u106 106),Z922,Z922⟩,⟨Z1765,(R Z6374 u44 44),Z1765,Z1765⟩,⟨Z2787,(R (R Z7412 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z182,Z4740,Z182,Z182⟩,⟨Z1091,Z5476,Z1091,Z1091⟩,⟨(R u104 (R u103 Z2060 103) 104),(R Z6564 u59 59),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z3319,(R Z7547 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4885 u106 106) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1287 93),Z5962,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2323 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3570,(R (R Z7753 u44 44) u64 64),Z3570,Z3570⟩⟩,⟨⟨Z565,Z5062,Z565,Z565⟩,⟨(R u93 Z1488 93),Z6150,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2529 49),(R Z7033 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4316,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R (R Z5294 u106 106) u120 120),Z972,Z972⟩,⟨(R u104 Z1845 104),Z6430,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2928 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4764 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1148,Z5554,Z1148,Z1148⟩,⟨(R Z2157 u44 44),(R Z6636 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3368,(R Z7596 u64 64),Z3368,Z3368⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4926,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,Z6008,Z1347,Z1347⟩,⟨(R u109 Z2359 109),Z6815,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3619,Z7788,Z3619,Z3619⟩⟩,⟨⟨Z611,Z5096,Z611,Z611⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6208 u44 44),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2578 49),(R (R Z7111 u44 44) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4443 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1000,Z5363,Z1000,Z1000⟩,⟨(R u104 Z1863 104),(R Z6470 u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z281,(R Z4795 u120 120),Z281,Z281⟩,⟨(R Z1196 u88 88),(R Z5633 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2229,Z6680,Z2229,Z2229⟩,⟨Z3455,(R Z7647 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z486,(R Z4962 u120 120),Z486,Z486⟩,⟨(R u27 Z1415 27),Z6052,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u104 Z2466 104),(R Z6855 u64 64),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3671,(R (R Z7842 u59 59) u64 64),Z3671,Z3671⟩⟩,⟨⟨(R Z694 u16 16),Z5138,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,Z6270,Z1606,Z1606⟩,⟨(R u60 Z2645 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3975⟩⟩,⟨⟨⟨Z159,(R Z4595 u106 106),Z159,Z159⟩,⟨Z1029,Z5422,Z1029,Z1029⟩,⟨(R u104 Z1962 104),(R Z6528 u59 59),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7498,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z308,Z4829,Z308,Z308⟩,⟨Z1214,(R Z5743 u120 120),Z1214,Z1214⟩,⟨(R u45 Z2297 45),Z6744,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3500,(R Z7696 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u27 Z522 27),Z5007,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1451,(R Z6094 u59 59),Z1451,Z1451⟩,⟨(R u113 Z2511 113),(R Z6910 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨(R Z774 u80 80),(R Z5183 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2731,(R (R Z7298 u16 16) u80 80),Z2731,Z2731⟩,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4087,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5204 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z6336 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2750,(R (R Z7342 u64 64) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z165,(R (R Z4659 u106 106) u120 120),Z165,Z165⟩,⟨(R Z1037 u88 88),(R Z5436 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R Z6542 u44 44),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z7509 u88 88),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),(R Z4852 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1219,(R (R Z5770 u106 106) u120 120),Z1219,Z1219⟩,⟨(R u45 Z2306 45),Z6750,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3527,(R Z7729 u64 64),Z3527,Z3527⟩⟩,⟨⟨Z542,(R Z5022 u106 106),Z542,Z542⟩,⟨(R (R Z1463 u91 91) u124 124),Z6114,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u113 Z2516 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z930,(R Z5261 u106 106),Z930,Z930⟩,⟨(R u103 Z1809 103),(R Z6394 u59 59),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z187,(R Z4747 u120 120),Z187,Z187⟩,⟨Z1114,(R Z5514 u106 106),Z1114,Z1114⟩,⟨(R u104 Z2069 104),Z6580,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3328,(R Z7567 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z354,Z4907,Z354,Z354⟩,⟨Z1321,Z5980,Z1321,Z1321⟩,⟨Z2329,(R (R Z6789 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3589,(R Z7765 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5069 u120 120),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1493 93),Z6170,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2550 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4334,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z988 u91 91),Z5317,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u104 Z1851 104),(R Z6446 u64 64),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2946,(R (R (R Z7446 u16 16) u44 44) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z261,Z4774,Z261,Z261⟩,⟨Z1160,(R Z5601 u106 106),Z1160,Z1160⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨Z3385,(R Z7614 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z441 65),(R Z4933 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,Z6020,Z1355,Z1355⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6826 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3639,(R Z7818 u44 44),Z3639,Z3639⟩⟩,⟨⟨(R Z617 u80 80),Z5105,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6222,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2602 113),(R Z7144 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4527 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1006,Z5377,Z1006,Z1006⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6484 u88 88),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z288,Z4804,Z288,Z288⟩,⟨Z1203,Z5708,Z1203,Z1203⟩,⟨Z2237,(R Z6704 u59 59),Z2237,Z2237⟩,⟨Z3463,(R (R Z7667 u44 44) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z499,Z4974,Z499,Z499⟩,⟨(R u60 (R u27 Z1420 27) 60),Z6066,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R Z2484 u80 80),Z6871,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3707⟩,⟨⟨(R Z720 u80 80),Z5148,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z6298 u16 16) u80 80),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩,⟨Z2670,(R Z7250 u44 44),Z2670,Z2670⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5217,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1736,Z1736⟩,⟨Z2770,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z173,(R Z4696 u120 120),Z173,Z173⟩,⟨(R Z1041 u88 88),Z5459,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6550,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R Z7530 u64 64),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127),(R (R (R (R Z3312 u120 120) u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z334,(R Z4861 u106 106),Z334,Z334⟩,⟨Z1223,(R Z5803 u120 120),Z1223,Z1223⟩,⟨(R u109 Z2315 109),Z6760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3540,(R Z7739 u59 59),Z3540,Z3540⟩⟩,⟨⟨Z551,(R Z5037 u106 106),Z551,Z551⟩,⟨(R u29 Z1471 29),Z6130,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2521 113),(R Z6952 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4235,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,(R Z5270 u106 106),Z934,Z934⟩,⟨Z1821,Z6412,Z1821,Z1821⟩,⟨Z2847,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z191,Z4754,Z191,Z191⟩,⟨Z1140,(R Z5535 u106 106),Z1140,Z1140⟩,⟨(R u45 Z2084 45),Z6588,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3339,(R (R Z7577 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z374 u16 16),Z4912,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1329,Z5990,Z1329,Z1329⟩,⟨(R u45 Z2334 45),Z6797,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3596,(R Z7777 u44 44),Z3596,Z3596⟩⟩,⟨⟨Z594,(R Z5084 u120 120),Z594,Z594⟩,⟨(R u93 Z1497 93),Z6182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R Z4354 u120 120),Z88,Z88⟩,⟨Z992,Z5329,Z992,Z992⟩,⟨(R u104 Z1856 104),(R Z6452 u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z265,(R Z4780 u120 120),Z265,Z265⟩,⟨(R Z1170 u31 31),(R Z5610 u106 106),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2218,Z6662,Z2218,Z2218⟩,⟨Z3417,Z7623,Z3417,Z3417⟩⟩,⟨⟨Z460,Z4947,Z460,Z460⟩,⟨Z1359,Z6030,Z1359,Z1359⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6843,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3645,(R Z7824 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5116,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1529 93),(R Z6246 u88 88),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2612 113),(R Z7169 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1014,(R Z5398 u106 106),Z1014,Z1014⟩,⟨Z1934,Z6496,Z1934,Z1934⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z294,Z4815,Z294,Z294⟩,⟨Z1207,(R Z5713 u120 120),Z1207,Z1207⟩,⟨Z2241,Z6726,Z2241,Z2241⟩,⟨Z3488,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z508 u106 106),Z4982,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1425,Z6078,Z1425,Z1425⟩,⟨(R u49 Z2498 49),Z6878,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3715⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R Z5153 u120 120),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R Z1655 u80 80),(R (R Z6306 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2678 u124 124),(R Z7272 u44 44),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4151,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,Z5230,Z907,Z907⟩,⟨Z1761,Z6362,Z1761,Z1761⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7406 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z178,Z4736,Z178,Z178⟩,⟨(R u93 Z1076 93),Z5468,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2029 103),Z6558,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),Z7536,(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4871,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5954,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u109 Z2320 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3550,(R Z7750 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R Z561 u91 91),Z5057,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1485 93),(R Z6144 u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2525 49),(R Z6977 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4276,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z954 27),Z5280,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6424 u44 44),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z218,Z4759,Z218,Z218⟩,⟨(R Z1145 u88 88),(R Z5544 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2133 u106 106),(R Z6600 u64 64),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3353,Z7592,Z3353,Z3353⟩⟩,⟨⟨(R u104 Z383 104),Z4922,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1343,(R Z6002 u44 44),Z1343,Z1343⟩,⟨(R u45 Z2338 45),(R Z6805 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3616,(R (R Z7781 u44 44) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z605,Z5092,Z605,Z605⟩,⟨(R u29 Z1501 29),Z6194,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),(R Z7094 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4407 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z996,Z5342,Z996,Z996⟩,⟨Z1860,(R Z6460 u88 88),Z1860,Z1860⟩,⟨(R u62 Z2965 62),(R (R (R Z7468 u16 16) u44 44) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z275,Z4788,Z275,Z275⟩,⟨Z1192,Z5619,Z1192,Z1192⟩,⟨Z2223,Z6674,Z2223,Z2223⟩,⟨Z3451,(R Z7637 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z475,Z4956,Z475,Z475⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R Z6042 u16 16) u80 80),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6852,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3654,(R (R (R Z7832 u44 44) u59 59) u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5121,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z6258,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3885⟩⟩,⟨⟨⟨Z139,(R Z4563 u106 106),Z139,Z139⟩,⟨Z1023,Z5418,Z1023,Z1023⟩,⟨(R Z1946 u40 40),Z6512,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7490,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z298,Z4821,Z298,Z298⟩,⟨Z1211,(R Z5733 u106 106),Z1211,Z1211⟩,⟨Z2286,Z6735,Z2286,Z2286⟩,⟨Z3495,(R (R Z7684 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z512,Z5002,Z512,Z512⟩,⟨(R u60 Z1431 60),Z6088,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2508 113),(R (R Z6883 u59 59) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3735⟩,⟨⟨(R Z771 u80 80),(R Z5173 u106 106),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6316 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2705 u61 61),(R Z7291 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z923,Z5242,Z923,Z923⟩,⟨(R Z1788 u39 39),Z6378,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u63 Z2796 63),(R (R Z7413 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z183,Z4741,Z183,Z183⟩,⟨Z1095,(R Z5477 u120 120),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z6568 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z3320,(R Z7549 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u103 Z345 103),Z4889,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z5964,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2324 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3572,Z7754,Z3572,Z3572⟩⟩,⟨⟨Z567,Z5063,Z567,Z567⟩,⟨(R u93 Z1489 93),Z6154,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2530 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4319,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z983 u91 91),(R Z5303 u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1847,Z6434,Z1847,Z1847⟩,⟨(R u113 Z2933 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4768,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1149,(R Z5555 u120 120),Z1149,Z1149⟩,⟨(R Z2158 u44 44),(R Z6638 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3373,(R Z7598 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z406,Z4927,Z406,Z406⟩,⟨Z1348,Z6010,Z1348,Z1348⟩,⟨(R u109 Z2364 109),(R Z6817 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3620,(R Z7790 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z612 u80 80),Z5097,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),Z6210,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2579 49),(R (R Z7117 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4449,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1001,(R Z5366 u106 106),Z1001,Z1001⟩,⟨Z1864,(R Z6472 u88 88),Z1864,Z1864⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R (R Z7472 u16 16) u44 44) u59 59) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z284,Z4799,Z284,Z284⟩,⟨(R Z1197 u88 88),(R (R Z5634 u106 106) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2230,Z6692,Z2230,Z2230⟩,⟨Z3456,(R (R Z7651 u64 64) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z488,Z4968,Z488,Z488⟩,⟨(R u27 Z1416 27),(R Z6054 u88 88),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u104 Z2469 104),(R Z6863 u44 44),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3672,(R Z7845 u64 64),Z3672,Z3672⟩⟩,⟨⟨(R Z695 u16 16),Z5139,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1627 u16 16) u31 31),Z6272,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u60 Z2646 60),(R Z7208 u44 44),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3979⟩⟩,⟨⟨⟨Z160,Z4603,Z160,Z160⟩,⟨Z1030,Z5426,Z1030,Z1030⟩,⟨(R u104 Z1963 104),(R Z6530 u64 64),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7500 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z321,(R Z4831 u106 106),Z321,Z321⟩,⟨Z1215,(R Z5754 u106 106),Z1215,Z1215⟩,⟨(R u45 Z2298 45),Z6745,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3501,(R Z7704 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u27 Z524 27),(R Z5008 u120 120),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1453,Z6102,Z1453,Z1453⟩,⟨(R u113 Z2512 113),Z6912,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨Z776,Z5193,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6328 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2734,(R (R (R Z7300 u16 16) u44 44) u80 80),Z2734,Z2734⟩,Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4095 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5212,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z6340 u16 16) u80 80),Z1723,Z1723⟩,⟨(R u62 Z2752 62),(R Z7369 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z166,Z4675,Z166,Z166⟩,⟨(R Z1038 u88 88),Z5438,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R Z6544 u44 44),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R Z7511 u64 64) u88 88),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z331,Z4854,Z331,Z331⟩,⟨Z1220,(R Z5779 u120 120),Z1220,Z1220⟩,⟨(R (R u45 Z2312 45) u61 61),Z6751,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3528,(R Z7731 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z543,Z5023,Z543,Z543⟩,⟨(R (R Z1464 u91 91) u124 124),Z6118,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u113 Z2517 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z931,Z5263,Z931,Z931⟩,⟨(R u103 Z1810 103),(R Z6402 u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z188,Z4751,Z188,Z188⟩,⟨Z1117,Z5516,Z1117,Z1117⟩,⟨(R u104 Z2071 104),Z6582,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3333,(R (R Z7571 u44 44) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z356,Z4908,Z356,Z356⟩,⟨Z1322,(R Z5982 u88 88),Z1322,Z1322⟩,⟨(R u45 Z2330 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3591,(R Z7767 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5075,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1494 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2551 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4336,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,Z5318,Z989,Z989⟩,⟨Z1852,(R Z6448 u64 64),Z1852,Z1852⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7447 u16 16) u80 80),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z262,Z4775,Z262,Z262⟩,⟨Z1161,Z5603,Z1161,Z1161⟩,⟨(R (R Z2210 u44 44) u59 59),Z6656,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3394,(R Z7615 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z446 65),Z4939,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R Z6024 u59 59),Z1356,Z1356⟩,⟨(R u45 Z2395 45),(R (R Z6828 u64 64) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3641,(R Z7820 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z618,(R Z5108 u106 106),Z618,Z618⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6232 u64 64),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2603 113),(R Z7153 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4531,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1007,(R Z5378 u120 120),Z1007,Z1007⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6488 u59 59) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z7480 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z289,(R Z4806 u106 106),Z289,Z289⟩,⟨Z1204,(R Z5710 u106 106),Z1204,Z1204⟩,⟨Z2238,(R Z6708 u64 64),Z2238,Z2238⟩,⟨Z3464,(R (R Z7668 u44 44) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z502,(R Z4975 u120 120),Z502,Z502⟩,⟨(R u27 Z1421 27),Z6068,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u49 Z2490 49),(R Z6873 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩,⟨⟨(R Z721 u80 80),(R Z5150 u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1639,(R (R Z6300 u16 16) u80 80),Z1639,Z1639⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7258 u44 44),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R Z5218 u120 120),Z883,Z883⟩,⟨Z1737,Z6350,Z1737,Z1737⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7401 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z174,Z4733,Z174,Z174⟩,⟨Z1042,(R Z5460 u120 120),Z1042,Z1042⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6552,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7532 u44 44),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u103 Z335 103),Z4863,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1224,(R Z5807 u120 120),Z1224,Z1224⟩,⟨(R u109 Z2316 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3545,(R Z7740 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z556,(R (R Z5038 u106 106) u120 120),Z556,Z556⟩,⟨(R u29 Z1477 29),Z6134,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2522,(R Z6958 u64 64),Z2522,Z2522⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z5272,Z936,Z936⟩,⟨Z1822,Z6414,Z1822,Z1822⟩,⟨Z2853,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z192,Z4755,Z192,Z192⟩,⟨(R Z1142 u88 88),Z5537,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),Z6590,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3341,Z7582,Z3341,Z3341⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4916,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1330,Z5992,Z1330,Z1330⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6799 u44 44),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3613,(R Z7778 u44 44),Z3613,Z3613⟩⟩,⟨⟨Z599,Z5088,Z599,Z599⟩,⟨(R u93 Z1498 93),Z6184,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4356 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z993,Z5330,Z993,Z993⟩,⟨(R u104 Z1857 104),(R Z6454 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z267,Z4784,Z267,Z267⟩,⟨(R Z1172 u31 31),Z5612,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2219,(R Z6666 u59 59),Z2219,Z2219⟩,⟨Z3433,(R Z7626 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z466,(R Z4948 u120 120),Z466,Z466⟩,⟨(R u27 Z1368 27),Z6034,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u109 Z2412 109),(R Z6847 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3649,(R (R Z7826 u44 44) u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5117,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1531 93),(R Z6248 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2613 113),(R (R Z7172 u59 59) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4539 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1017,(R (R Z5399 u106 106) u120 120),Z1017,Z1017⟩,⟨Z1943,Z6500,Z1943,Z1943⟩,⟨(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z295,Z4816,Z295,Z295⟩,⟨Z1208,(R Z5718 u106 106),Z1208,Z1208⟩,⟨Z2273,Z6731,Z2273,Z2273⟩,⟨Z3489,(R Z7675 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R Z509 u106 106),(R Z4984 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1426 60),Z6080,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2505 49),(R Z6879 u59 59),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3719⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5158 u106 106),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6310 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7273 u44 44),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5236,Z920,Z920⟩,⟨(R Z1762 u106 106),Z6366,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2785 u126 126),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z179,Z4737,Z179,Z179⟩,⟨(R u93 Z1077 93),(R Z5469 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6560,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z3317,(R Z7537 u59 59),Z3317,Z3317⟩⟩,⟨⟨(R u103 Z342 103),(R Z4872 u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5956,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u109 Z2321 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3563,(R Z7751 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R Z562 u91 91),Z5058,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1486 93),Z6146,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2526 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4278,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z959,(R Z5281 u120 120),Z959,Z959⟩,⟨(R (R Z1840 u40 40) u44 44),Z6426,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2893,(R (R Z7435 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z221 65),(R Z4761 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,Z5546,Z1146,Z1146⟩,⟨Z2146,(R Z6630 u44 44),Z2146,Z2146⟩,⟨Z3357,Z7593,Z3357,Z3357⟩⟩,⟨⟨(R u104 Z386 104),Z4923,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1344,(R Z6004 u44 44),Z1344,Z1344⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6809,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3617,Z7784,Z3617,Z3617⟩⟩,⟨⟨Z606,Z5093,Z606,Z606⟩,⟨(R u29 Z1502 29),Z6198,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,Z7098,Z2575,Z2575⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4408 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z998,(R Z5345 u106 106),Z998,Z998⟩,⟨(R u104 Z1861 104),(R (R Z6466 u44 44) u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z7469 u16 16) u44 44) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z276,Z4789,Z276,Z276⟩,⟨Z1193,Z5620,Z1193,Z1193⟩,⟨Z2224,Z6676,Z2224,Z2224⟩,⟨Z3452,(R (R Z7642 u64 64) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z478,Z4957,Z478,Z478⟩,⟨Z1413,Z6046,Z1413,Z1413⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6853,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3656,(R Z7836 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z671,Z5122,Z671,Z671⟩,⟨(R u93 Z1582 93),Z6260,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2617 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3886⟩⟩,⟨⟨⟨Z141,(R Z4575 u120 120),Z141,Z141⟩,⟨Z1024,Z5420,Z1024,Z1024⟩,⟨(R Z1948 u40 40),Z6518,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7492,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z299,(R Z4822 u120 120),Z299,Z299⟩,⟨Z1212,(R (R Z5734 u106 106) u120 120),Z1212,Z1212⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6741 u44 44),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3496,(R (R Z7686 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u27 Z515 27),Z5003,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u60 Z1432 60),Z6090,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2509 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3737⟩,⟨⟨(R Z772 u80 80),(R (R Z5174 u106 106) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4035 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4171,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R Z5243 u120 120),Z924,Z924⟩,⟨Z1789,Z6382,Z1789,Z1789⟩,⟨(R u63 Z2805 63),(R (R (R Z7416 u16 16) u44 44) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z184,Z4742,Z184,Z184⟩,⟨Z1107,(R Z5489 u106 106),Z1107,Z1107⟩,⟨(R u104 (R u103 Z2063 103) 104),(R Z6574 u44 44),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z3321,Z7554,Z3321,Z3321⟩⟩,⟨⟨(R u103 Z346 103),(R Z4894 u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1304 u91 91),(R (R Z5970 u16 16) u80 80),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2325 109),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3575,Z7756,Z3575,Z3575⟩⟩,⟨⟨Z568,Z5064,Z568,Z568⟩,⟨(R u93 Z1490 93),Z6156,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2531 49),(R Z7067 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4331,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z984 u91 91),Z5313,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1848,Z6436,Z1848,Z1848⟩,⟨(R u113 Z2934 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z244,Z4769,Z244,Z244⟩,⟨Z1154,(R Z5567 u106 106),Z1154,Z1154⟩,⟨(R Z2159 u44 44),(R Z6640 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3375,Z7600,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z408 1),Z4928,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z6012,Z1349,Z1349⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R Z6822 u44 44) u88 88),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3632,(R Z7793 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z613 u80 80),(R Z5098 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1506 29),Z6212,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2587 49),(R Z7127 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4451,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1002,Z5368,Z1002,Z1002⟩,⟨Z1868,(R Z6474 u88 88),Z1868,Z1868⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z285,Z4800,Z285,Z285⟩,⟨(R Z1198 u88 88),Z5638,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2231,(R Z6696 u59 59),Z2231,Z2231⟩,⟨Z3458,(R (R Z7653 u44 44) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z491,Z4970,Z491,Z491⟩,⟨(R u60 (R u27 Z1417 27) 60),(R Z6056 u88 88),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u104 Z2472 104),(R Z6864 u44 44),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3674,(R Z7847 u64 64),Z3674,Z3674⟩⟩,⟨⟨Z696,(R Z5141 u106 106),Z696,Z696⟩,⟨(R (R Z1628 u31 31) u64 64),(R Z6288 u59 59),(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩,⟨Z2647,(R Z7220 u44 44),Z2647,Z2647⟩,Z3983⟩⟩,⟨⟨⟨Z162,(R Z4607 u120 120),Z162,Z162⟩,⟨Z1031,(R Z5427 u120 120),Z1031,Z1031⟩,⟨(R u104 Z1966 104),(R Z6532 u64 64),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7501 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),Z4833,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1216,Z5756,Z1216,Z1216⟩,⟨(R u45 Z2301 45),(R Z6746 u59 59),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3505,(R (R Z7716 u44 44) u59 59),Z3505,Z3505⟩⟩,⟨⟨Z525,(R Z5014 u106 106),Z525,Z525⟩,⟨Z1456,Z6106,Z1456,Z1456⟩,⟨(R u113 Z2513 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5195,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6330 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u62 Z2743 62),(R (R Z7302 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4103,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5213,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,(R (R (R Z6344 u16 16) u59 59) u80 80),Z1725,Z1725⟩,⟨(R u62 Z2754 62),(R Z7394 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z167,(R Z4693 u120 120),Z167,Z167⟩,⟨Z1039,(R Z5439 u120 120),Z1039,Z1039⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6546,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7516,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z332,(R Z4855 u120 120),Z332,Z332⟩,⟨Z1221,(R Z5797 u106 106),Z1221,Z1221⟩,⟨(R u109 Z2313 109),Z6755,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3531,(R (R Z7732 u59 59) u64 64),Z3531,Z3531⟩⟩,⟨⟨Z545,Z5024,Z545,Z545⟩,⟨(R u29 Z1469 29),Z6120,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4227 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R Z5264 u120 120),Z932,Z932⟩,⟨Z1815,(R Z6404 u88 88),Z1815,Z1815⟩,⟨Z2841,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z189,Z4752,Z189,Z189⟩,⟨Z1119,Z5532,Z1119,Z1119⟩,⟨(R (R u104 Z2082 104) u120 120),Z6584,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3335,(R Z7572 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z359,Z4910,Z359,Z359⟩,⟨Z1323,(R Z5984 u88 88),Z1323,Z1323⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3593,(R (R Z7768 u59 59) u64 64),Z3593,Z3593⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5081 u106 106),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1495 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2552 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4343 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z990,Z5322,Z990,Z990⟩,⟨Z1853,(R Z6449 u88 88),Z1853,Z1853⟩,⟨(R u60 Z2949 60),(R (R Z7448 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z263,(R Z4777 u106 106),Z263,Z263⟩,⟨Z1167,(R Z5604 u120 120),Z1167,Z1167⟩,⟨(R (R Z2212 u44 44) u59 59),Z6658,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3395,Z7620,Z3395,Z3395⟩⟩,⟨⟨Z455,Z4943,Z455,Z455⟩,⟨Z1357,(R Z6026 u64 64),Z1357,Z1357⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6838 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3642,(R (R Z7821 u44 44) u59 59),Z3642,Z3642⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5110,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2604 113),(R (R Z7157 u44 44) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4534,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1008,Z5385,Z1008,Z1008⟩,⟨(R u109 Z1917 109),(R (R Z6490 u64 64) u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R (R Z7481 u16 16) u59 59) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z290,Z4808,Z290,Z290⟩,⟨Z1205,Z5711,Z1205,Z1205⟩,⟨Z2239,(R (R Z6712 u59 59) u64 64),Z2239,Z2239⟩,⟨Z3465,(R (R Z7669 u44 44) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z506,Z4980,Z506,Z506⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z6074 u44 44),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u49 Z2491 49),Z6875,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3710⟩,⟨⟨Z722,Z5151,Z722,Z722⟩,⟨Z1645,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1645,Z1645⟩,⟨(R (R Z2676 u120 120) u124 124),Z7260,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z5225,Z894,Z894⟩,⟨(R Z1759 u106 106),(R Z6354 u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7404 u16 16) u44 44) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z175,Z4734,Z175,Z175⟩,⟨(R u29 Z1044 29),Z5464,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6554,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z7534,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4864 u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1254,(R (R Z5843 u106 106) u120 120),Z1254,Z1254⟩,⟨(R u109 Z2317 109),Z6766,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3546,(R Z7748 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R Z559 u91 91),Z5042,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z6136,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u49 Z2523 49),(R Z6970 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z941 27),(R Z5273 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1828,Z6416,Z1828,Z1828⟩,⟨(R Z2862 u64 64),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z193,Z4757,Z193,Z193⟩,⟨(R Z1143 u88 88),(R Z5538 u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),Z6592,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3351,(R Z7587 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4917 u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1335,Z5994,Z1335,Z1335⟩,⟨(R u45 Z2336 45),Z6802,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3614,(R Z7779 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z600,Z5089,Z600,Z600⟩,⟨(R u93 Z1499 93),(R Z6186 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7080 u16 16) u59 59) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4384,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z994,Z5335,Z994,Z994⟩,⟨Z1858,(R Z6456 u88 88),Z1858,Z1858⟩,⟨(R u60 Z2961 60),(R (R Z7455 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z268,Z4785,Z268,Z268⟩,⟨(R Z1173 u31 31),(R Z5613 u120 120),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2220,(R Z6668 u59 59),Z2220,Z2220⟩,⟨Z3434,(R Z7629 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z471,Z4952,Z471,Z471⟩,⟨(R (R u27 Z1381 27) u31 31),Z6036,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6849 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3651,(R (R Z7829 u44 44) u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5118,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1532 93),Z6254,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4555,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1018,Z5403,Z1018,Z1018⟩,⟨Z1944,(R Z6508 u44 44),Z1944,Z1944⟩,⟨(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u64 64)⟩⟩,⟨⟨Z296,Z4817,Z296,Z296⟩,⟨Z1209,Z5720,Z1209,Z1209⟩,⟨Z2275,(R (R Z6733 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3491,(R (R Z7677 u64 64) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R Z510 u106 106),Z4986,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 Z1428 60),Z6082,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2506 113),(R Z6880 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3722⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z5160,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6312 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7275 u44 44),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z5237,Z921,Z921⟩,⟨(R Z1763 u106 106),Z6368,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z181,Z4738,Z181,Z181⟩,⟨(R u93 Z1082 93),(R Z5474 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z6562 u59 59),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z3318,(R Z7538 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z343,(R Z4884 u106 106),Z343,Z343⟩,⟨(R u93 Z1286 93),Z5958,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2322 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3566,(R (R Z7752 u44 44) u59 59),Z3566,Z3566⟩⟩,⟨⟨(R Z563 u91 91),Z5060,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1487 93),Z6148,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2528 49),(R Z7017 u44 44),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4314,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z968,(R Z5293 u106 106),Z968,Z968⟩,⟨(R (R Z1844 u40 40) u44 44),Z6428,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2921 113),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),(R Z5547 u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2156,(R Z6632 u44 44),Z2156,Z2156⟩,⟨Z3359,(R Z7595 u59 59),Z3359,Z3359⟩⟩,⟨⟨(R u104 Z392 104),Z4924,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1345,Z6006,Z1345,Z1345⟩,⟨(R u109 Z2357 109),(R Z6811 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3618,(R Z7786 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z607,(R Z5095 u106 106),Z607,Z607⟩,⟨(R u29 Z1503 29),Z6200,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),(R Z7106 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4432,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z999,Z5347,Z999,Z999⟩,⟨(R u104 Z1862 104),(R (R Z6468 u44 44) u88 88),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R (R Z7470 u16 16) u44 44) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z277,Z4794,Z277,Z277⟩,⟨(R Z1195 u88 88),(R Z5621 u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2225,Z6678,Z2225,Z2225⟩,⟨Z3454,(R (R Z7645 u44 44) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z483,Z4961,Z483,Z483⟩,⟨(R u27 Z1414 27),Z6050,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6854 u59 59),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3668,(R Z7841 u64 64),Z3668,Z3668⟩⟩,⟨⟨(R Z693 u16 16),(R Z5123 u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),(R Z6268 u44 44),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R (R Z7199 u16 16) u80 80),Z2628,Z2628⟩,Z3922⟩⟩,⟨⟨⟨Z158,(R Z4576 u120 120),Z158,Z158⟩,⟨Z1025,Z5421,Z1025,Z1025⟩,⟨(R u104 Z1951 104),Z6520,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7495,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z300,Z4828,Z300,Z300⟩,⟨Z1213,Z5738,Z1213,Z1213⟩,⟨(R (R Z2294 u106 106) u124 124),Z6743,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3498,(R (R (R Z7687 u59 59) u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u27 Z518 27),(R Z5005 u106 106),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1450,Z6092,Z1450,Z1450⟩,⟨(R u113 Z2510 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3741⟩,⟨⟨(R Z773 u80 80),Z5178,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2714 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4175 u120 120),Z35,Z35⟩,⟨Z926,Z5258,Z926,Z926⟩,⟨(R Z1791 u39 39),Z6386,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2810 u39 39),(R (R Z7417 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z185,(R Z4744 u106 106),Z185,Z185⟩,⟨Z1108,(R (R Z5490 u106 106) u120 120),Z1108,Z1108⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z6576 u44 44),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z3323,(R Z7560 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z347,Z4904,Z347,Z347⟩,⟨Z1307,Z5974,Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3577,(R Z7758 u64 64),Z3577,Z3577⟩⟩,⟨⟨Z573,(R Z5066 u106 106),Z573,Z573⟩,⟨(R u93 Z1491 93),Z6160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2532 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z985,Z5314,Z985,Z985⟩,⟨(R u104 Z1849 104),Z6440,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2939 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z247,Z4770,Z247,Z247⟩,⟨Z1155,Z5572,Z1155,Z1155⟩,⟨(R Z2160 u44 44),(R Z6644 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3382,Z7601,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z434 65),(R Z4930 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z6014,Z1352,Z1352⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6823 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3633,(R Z7795 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z614 u80 80),Z5102,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6214,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2588 49),(R Z7136 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4515,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1004,Z5373,Z1004,Z1004⟩,⟨(R u45 Z1879 45),(R Z6476 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7474 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z286,Z4802,Z286,Z286⟩,⟨(R Z1199 u88 88),(R Z5639 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2235,(R Z6698 u64 64),Z2235,Z2235⟩,⟨Z3460,(R Z7655 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z496,(R Z4972 u106 106),Z496,Z496⟩,⟨(R u27 Z1418 27),Z6058,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u104 Z2475 104),(R Z6865 u44 44),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3675,(R Z7850 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R Z718 u80 80),Z5143,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z6294 u16 16) u80 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u60 Z2648 60),(R (R Z7231 u44 44) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3986⟩⟩,⟨⟨⟨Z163,(R Z4651 u106 106),Z163,Z163⟩,⟨Z1035,Z5433,Z1035,Z1035⟩,⟨Z1969,Z6534,Z1969,Z1969⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7505 u44 44) u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z328,Z4849,Z328,Z328⟩,⟨Z1217,(R Z5757 u120 120),Z1217,Z1217⟩,⟨(R u45 Z2303 45),(R Z6747 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3506,(R (R Z7717 u44 44) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u27 Z531 27),Z5016,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z6110 u16 16) u80 80),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u113 Z2514 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6332 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u62 Z2748 62),(R (R Z7303 u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26835 ok26835)
