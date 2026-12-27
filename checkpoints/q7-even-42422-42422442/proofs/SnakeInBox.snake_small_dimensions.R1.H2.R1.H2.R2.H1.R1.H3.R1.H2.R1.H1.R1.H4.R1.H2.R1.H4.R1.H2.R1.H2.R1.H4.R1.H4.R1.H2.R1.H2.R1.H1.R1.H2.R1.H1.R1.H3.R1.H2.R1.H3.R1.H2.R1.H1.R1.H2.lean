import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s24446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878285499884830736) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 819738700300075032) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502109321) (lf 138001997414448) (lf 119310502109321) (lf 119310502109321)) (lf 9298240007368016167084)) (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333661712) (lf 123158724870216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704738771093) (lf 6789140486433576091660) (lf 134704738771093) (lf 134704738771093)) (lf 7986913385)) (node (node (lf 3288473615) (lf 1080976073842098252) (lf 3288473615) (lf 3288473615)) (node (lf 3825655861) (lf 9298059828740921819182) (lf 3825655861) (lf 3825655861)) (node (lf 8389402717) (lf 17181098006) (lf 8389402717) (lf 8389402717)) (lf 3375389)) (node (node (lf 48932092846103) (lf 9297978747454954586128) (lf 48932092846103) (lf 48932092846103)) (node (lf 12819292335) (lf 9298239982621621616704) (lf 12819292335) (lf 12819292335)) (node (lf 16443547813) (lf 9002983986652628320312) (lf 16443547813) (lf 16443547813)) (lf 3391821))) (node (node (node (lf 1204359) (lf 954870333050617872) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 918817892102406168) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285601153036) (lf 1130531062973005892) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 132507192058031)) (node (node (lf 900803498022609030) (lf 864786796906020910) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 93089501971846011145191444) (lf 8264925065921484406828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16577667223) (lf 127552744914956) (lf 16577667223) (lf 16577667223)) (lf 2056427)) (node (node (lf 945853788350218387) (lf 1135039055815114819) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105565532897432) (lf 864790089736650804) (lf 105565532897432) (lf 105565532897432)) (node (lf 794719) (lf 134151425392676) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 119309428007063) (lf 9298077826646756917264) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 1080987063388209230) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 17181474884) (lf 15638257831) (lf 15638257831)) (lf 3473755))) (node (node (node (lf 2483200005) (lf 864774695835664408) (lf 2483200005) (lf 2483200005)) (node (lf 26941189349415) (lf 109962706092076) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322848423038629232654) (lf 1130537661385048152) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 141303419363565)) (node (node (lf 5167751181) (lf 900819985864613942) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424759956) (lf 7822320301741961707564) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 17181032462) (lf 6510288969) (lf 6510288969)) (lf 210014640652350)) (node (node (lf 954862087250813074) (lf 95667175669776) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466539) (lf 7822284278442500816950) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 12348489776) (lf 1925349) (lf 1925349)) (lf 3506485)) (node (node (lf 1556622) (lf 116558433779736) (lf 1556622) (lf 1556622)) (node (lf 8412634141899923931268) (lf 1130531059214909452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108541542600) (lf 134154915053656) (lf 128108541542600) (lf 128108541542600)) (lf 3342697))) (node (node (node (lf 4764803079) (lf 1135014318682636312) (lf 4764803079) (lf 4764803079)) (node (lf 1071952929991475342) (lf 123157382692916) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327403610133) (lf 91268592222216) (lf 64327403610133) (lf 64327403610133)) (lf 8389566517)) (node (node (lf 43433863536647) (lf 1135012667535679552) (lf 43433863536647) (lf 43433863536647)) (node (lf 135802102669479) (lf 7527091332868290822190) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 127553281785876) (lf 761939) (lf 761939)) (lf 3260675)) (node (node (lf 12282175639) (lf 8855211853688846254096) (lf 12282175639) (lf 12282175639)) (node (lf 12953559213) (lf 7822320312737077985344) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 1108016358136594480) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 1400995) (lf 7379481339386699038744) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 1130504672546062372) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722466349) (lf 8781695132953935151192) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)))) (node (node (node (node (lf 548869) (lf 783715955024183312) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 7379562404179991855128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 138004682096688) (lf 972888033719779464) (lf 972888033719779464)) (lf 9298240007367613317292)) (node (node (lf 9740205138888510980100) (lf 16913031292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 138552156323916) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 828739301008605196) (lf 134704470204565) (lf 134704470204565)) (lf 7986815033)) (node (node (lf 3288473609) (lf 131948912164931) (lf 3288473609) (lf 3288473609)) (node (lf 35737953542169) (lf 8855355985369596788782) (lf 35737953542169) (lf 35737953542169)) (node (lf 761941) (lf 972867685371478052) (lf 761941) (lf 761941)) (lf 3490077)) (node (node (lf 31337759285257) (lf 7822284257551779889168) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543153) (lf 8265096218100487585864) (lf 4362543153) (lf 4362543153)) (node (lf 7986815079) (lf 9003074058645175894072) (lf 7986815079) (lf 7986815079)) (lf 3408207))) (node (node (node (lf 1335435) (lf 1134986279256612880) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 954846689524039704) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 16845946950) (lf 130305886871693) (lf 130305886871693)) (lf 131957436268718)) (node (node (lf 9597722763) (lf 954858784151855150) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740197) (lf 7822230229749414133804) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577519767) (lf 8707836057283482812428) (lf 16577519767) (lf 16577519767)) (lf 1711436585126035516)) (node (node (lf 46732801155093) (lf 6420151563962208682000) (lf 46732801155093) (lf 46732801155093)) (node (lf 499755) (lf 7822320306140008218676) (lf 499755) (lf 499755)) (node (lf 141302345474265) (lf 1153055656032239652) (lf 141302345474265) (lf 141302345474265)) (lf 3408175)) (node (node (lf 119309428007049) (lf 8855391997673941401616) (lf 119309428007049) (lf 119309428007049)) (node (lf 1613893) (lf 1130494775062216712) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 129755660517446) (lf 16577781959) (lf 16577781959)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 918817891968114712) (lf 10000343173) (lf 10000343173)) (node (lf 25841409253391) (lf 131952938975276) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644899552838074382) (lf 1130538761970434152) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507124990184)) (node (node (lf 95117487743109) (lf 900827140743299136) (lf 95117487743109) (lf 95117487743109)) (node (lf 1499191) (lf 7822338316140471222316) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1153011674492731412) (lf 15101272277) (lf 15101272277)) (lf 141304224686305)) (node (node (lf 10256632912558071889926) (lf 112159850332176) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1548349) (lf 900819986267308086) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 13288128560) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 794649) (lf 6641602569237720039448) (lf 794649) (lf 794649)) (node (lf 43435608825863) (lf 1130493676355878932) (lf 43435608825863) (lf 43435608825863)) (node (lf 7449976939) (lf 130857453863016) (lf 7449976939) (lf 7449976939)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 12080930868) (lf 2617434119) (lf 2617434119)) (node (lf 26941189365777) (lf 12214452278) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 107761266884616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664461493)) (node (node (lf 96216999387275) (lf 954873077803057219) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802505322663) (lf 9297978763947629002798) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 9003056024455457079316) (lf 680011) (lf 680011)) (lf 3547567)) (node (node (lf 1237127) (lf 7527055287578597376016) (lf 1237127) (lf 1237127)) (node (lf 16980091053) (lf 918839882334961728) (lf 16980091053) (lf 16980091053)) (node (lf 7315693637) (lf 107764488110136) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 10773348927598900822020) (lf 8264925054926368129048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 1130522264732368932) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091627) (lf 8781713147352444665944) (lf 139104396091627) (lf 139104396091627)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 864770297587589136) (lf 548883) (lf 548883)) (node (lf 3154485291) (lf 8265006119719660945432) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 16845832248) (lf 1663051) (lf 1663051)) (lf 62129856700463)) (node (node (lf 110510650499207) (lf 107213927071788) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308953267) (lf 123159530176596) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1071933684510490636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7852466233)) (node (node (lf 9731948680) (lf 1008922877850550356) (lf 9731948680) (lf 9731948680)) (node (lf 11511056563710617616408) (lf 1135002771931119662) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 15101305045) (lf 108862657576996) (lf 15101305045) (lf 15101305045)) (lf 3195173)) (node (node (lf 5973155865) (lf 900799095546380304) (lf 5973155865) (lf 5973155865)) (node (lf 106115624304824) (lf 9298239987019668127816) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 108864805060676) (lf 7449927751) (lf 7449927751)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 774708756306296856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 8855392002071987912728) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 16846094424) (lf 130306960629901) (lf 130306960629901)) (lf 62129856946281)) (node (node (lf 13624270987) (lf 819754099167117364) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447573) (lf 7527091331768779194412) (lf 103916265447573) (lf 103916265447573)) (node (lf 135254427353238) (lf 90169483231246) (lf 135254427353238) (lf 135254427353238)) (lf 141304224719037)) (node (node (lf 117108257235091) (lf 7379382255796850196496) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414164371881738282) (lf 1080962874132250676) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 17181712604) (lf 108862791794726) (lf 17181712604) (lf 17181712604)) (lf 3211569)) (node (node (lf 972878684850667656) (lf 9298239956233342550032) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 97926681115941660810297348) (lf 1130533257969762312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 17181491270) (lf 1908841) (lf 1908841)) (lf 3195235))) (node (node (node (lf 11074117765) (lf 954852741401444376) (lf 11074117765) (lf 11074117765)) (node (lf 91277957880799342247591950) (lf 112161863598126) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1745107) (lf 140754334695542) (lf 1745107) (lf 1745107)) (lf 7986913395)) (node (node (lf 774698310208405636) (lf 954868685058244672) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424767508503) (lf 8855446056262632734764) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101272217) (lf 7969822183543728963604) (lf 15101272217) (lf 15101272217)) (lf 141304157569248)) (node (node (lf 1252030384833748998) (lf 138548129792016) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 8389140541) (lf 9298059833138968330294) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 15972810800) (lf 1990891) (lf 1990891)) (lf 3440955)) (node (node (lf 4362280977) (lf 7527046284777389129752) (lf 4362280977) (lf 4362280977)) (node (lf 15503794375) (lf 1130537656821645332) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 130857722298476) (lf 15772246187) (lf 15772246187)) (lf 3482023))) (node (node (node (lf 10134560903) (lf 13423108168) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 112163071557696) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311307530437) (lf 129751499767816) (lf 119311307530437) (lf 119311307530437)) (lf 1135041812513849524)) (node (node (lf 11745222795) (lf 1135017065582231619) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 7822284274044454305838) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1071939182068629526) (lf 2056413) (lf 2056413)) (lf 3293449)) (node (node (lf 13745439023113) (lf 7822230214356251344912) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592303) (lf 9298077853035035983936) (lf 4362592303) (lf 4362592303)) (node (lf 15906709733) (lf 9002902921859335503928) (lf 15906709733) (lf 15906709733)) (lf 3227975)) (node (node (lf 1026915284114751620) (lf 7084360455804573614104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 1130538757407031332) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132507057823949) (lf 1153056760107286632) (lf 132507057823949) (lf 132507057823949)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 918841536031588368) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 7822320290746845429784) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1130537659237564472) (lf 1679437) (lf 1679437)) (lf 7449927727)) (node (node (lf 684626317392527492) (lf 1080958479508570156) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31339638464533) (lf 138553498501216) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667283) (lf 1153029266142167052) (lf 16577667283) (lf 16577667283)) (lf 1693418338057388088)) (node (node (lf 10134659219) (lf 1135023662652096579) (lf 10134659219) (lf 10134659219)) (node (lf 106115288703129) (lf 7084369478396991160372) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353237) (lf 118758262374436) (lf 16980353237) (lf 16980353237)) (lf 3211559)) (node (node (lf 101715094462613) (lf 918813494055895056) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 8855392030659290234956) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 129755526299716) (lf 6912794663) (lf 6912794663)) (lf 3211609))) (node (node (node (lf 2483101701) (lf 810737553325326360) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674252) (lf 95669054717996) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464460) (lf 16846323828) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1657386792662171752)) (node (node (lf 5167489035) (lf 1008905283517022260) (lf 5167489035) (lf 5167489035)) (node (lf 134702859460757) (lf 864785691690139692) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 140747018207246) (lf 6510288981) (lf 6510288981)) (lf 9445872513900345000124)) (node (node (lf 117110136316053) (lf 8264825971336519286800) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056381) (lf 9298239976024551850036) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 130853024677926) (lf 876647) (lf 876647)) (lf 3326257)) (node (node (lf 12819030159) (lf 105563317338136) (lf 12819030159) (lf 12819030159)) (node (lf 117111747289221) (lf 140754333794312) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282160193960349040712) (lf 9076870049835984470086) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3211625))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971431) (lf 138550143057966) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 7969660047360073564168) (lf 1744981) (lf 1744981)) (lf 16577880243)) (node (node (lf 918828891447050372) (lf 1008913531800387648) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855638) (lf 810743595673223214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307448473) (lf 108861583835156) (lf 119311307448473) (lf 119311307448473)) (lf 141303352131776)) (node (node (lf 10268893319) (lf 7527046280379342618640) (lf 10268893319) (lf 10268893319)) (node (lf 499757) (lf 8855446061760190873654) (lf 499757) (lf 499757)) (node (lf 1990819) (lf 1062968266563715120) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 319523) (lf 8855211858086892765208) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 1130533258909286422) (lf 1646665) (lf 1646665)) (node (lf 59930564993069) (lf 17181818990) (lf 59930564993069) (lf 59930564993069)) (lf 3424633))) (node (node (node (lf 11208351879) (lf 1335374) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446929) (lf 138551351017536) (lf 62126769446929) (lf 62126769446929)) (node (lf 134705007239381) (lf 666609713886167052) (lf 134705007239381) (lf 134705007239381)) (lf 974963)) (node (node (lf 1140973581) (lf 954875276826345539) (lf 1140973581) (lf 1140973581)) (node (lf 9076653868811560468630) (lf 900815588220796974) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453719142602) (lf 118757322850326) (lf 137453719142602) (lf 137453719142602)) (lf 3277077)) (node (node (lf 3825410071) (lf 7379517363785671557136) (lf 3825410071) (lf 3825410071)) (node (lf 516143) (lf 1135012667535769664) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 134152767569976) (lf 16443613413) (lf 16443613413)) (lf 3375433)) (node (node (lf 10846928735012479320070) (lf 8855247886883911794712) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 128107668906183) (lf 16845684774) (lf 128107668906183) (lf 128107668906183)) (lf 132507057627309) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 13087408144) (lf 90117) (lf 90117)) (node (lf 127005338427527) (lf 8264961083723387158552) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 2056240) (lf 128106595131529) (lf 128106595131529)) (lf 8855504637150434525356)) (node (node (lf 40133852274697) (lf 16107462768) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 138551887888456) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 90169349013516) (lf 134705007206597) (lf 134705007206597)) (lf 7986913369)) (node (node (lf 1140957193) (lf 1135019264605519939) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 918829986730311726) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 91270471270436) (lf 794717) (lf 794717)) (lf 3391773)) (node (node (lf 1677893641) (lf 7379562399781945344016) (lf 1677893641) (lf 1677893641)) (node (lf 1564855) (lf 7822338331533634011208) (lf 1564855) (lf 1564855)) (node (lf 15369543845) (lf 9076770962947600744504) (lf 15369543845) (lf 15369543845)) (lf 3457357))) (node (node (node (lf 1335431) (lf 1080953530431176720) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 7822338305145354944536) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 1130537660042870852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 131957436268774)) (node (node (lf 900803498022609028) (lf 864786790463569966) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 93091568025198314593337380) (lf 7084360466799689891884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577618119) (lf 129751768203276) (lf 16577618119) (lf 16577618119)) (lf 2072701)) (node (node (lf 1220629) (lf 1135039060579942512) (lf 1220629) (lf 1220629)) (node (lf 105565532881048) (lf 8265006135112823734324) (lf 105565532881048) (lf 105565532881048)) (node (lf 778319) (lf 135250937036836) (lf 778319) (lf 778319)) (lf 3391789)) (node (node (lf 101715094446217) (lf 954842291477528592) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 1135030259721961550) (lf 1630403) (lf 1630403)) (node (lf 16577847527) (lf 8707836088069808390212) (lf 16577847527) (lf 16577847527)) (lf 3490139))) (node (node (node (lf 4630683653) (lf 878307490654584856) (lf 4630683653) (lf 4630683653)) (node (lf 26941189316623) (lf 112161729380396) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920480632667160590) (lf 1130538760896692312) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 141303419363561)) (node (node (lf 95117487743115) (lf 100060793167926) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002839869819446395028) (lf 8265042159511796252716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 1153052356020912142) (lf 6510288921) (lf 6510288921)) (lf 210014640521278)) (node (node (lf 7822230218758660702340) (lf 100065222246416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 8265006136212335362102) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1062950674377408560) (lf 1990885) (lf 1990885)) (lf 3522869)) (node (node (lf 12751913102) (lf 123155503644696) (lf 12751913102) (lf 12751913102)) (node (lf 8412670170696942895236) (lf 1130533258238197772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957033582792) (lf 135254426697816) (lf 131957033582792) (lf 131957033582792)) (lf 3195245))) (node (node (node (lf 1543626759) (lf 11544059948) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664260750) (lf 138550545711156) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 9127198728) (lf 64327135043605) (lf 64327135043605)) (lf 7852433461)) (node (node (lf 9961448974183116652550) (lf 918844280247222339) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669463) (lf 819750794927980590) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 129752305074196) (lf 761931) (lf 761931)) (lf 3449251)) (node (node (lf 12282159251) (lf 9297933711458680799248) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 8265042170506912530496) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 140753461166128) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 1466531) (lf 7527055291976643887128) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 1130511269615927332) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930162339885) (lf 9003056061838852423768) (lf 59930162339885) (lf 59930162339885)) (lf 3375485)))) (node (node (node (node (lf 155655) (lf 819744752043212816) (lf 155655) (lf 155655)) (node (lf 1035927981061849222) (lf 7527136356769936703512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 138005084799024) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1957999)) (node (node (lf 9740205143286557491204) (lf 864785697394393132) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148170899) (lf 14227767374) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 882782497342357516) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986683961)) (node (node (lf 79724190736521) (lf 131954482479182) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543157) (lf 9298077843139431333934) (lf 4362543157) (lf 4362543157)) (node (lf 8389369933) (lf 101166076067876) (lf 8389369933) (lf 8389369933)) (lf 3178785)) (node (node (lf 48929945329673) (lf 8265006115321614434320) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806208975238779568176) (lf 8855392028460266979400) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274567) (lf 9003083065844430651448) (lf 7047274567) (lf 7047274567)) (lf 3457359))) (node (node (node (lf 1597579) (lf 1135014318145765392) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1008889885857792024) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 1130533262130511942) (lf 130306960629957) (lf 130306960629957)) (lf 131957436235950)) (node (node (lf 11476770955) (lf 1008901984982138926) (lf 11476770955) (lf 11476770955)) (node (lf 101716973740181) (lf 9297969755648862617644) (lf 101716973740181) (lf 101716973740181)) (node (lf 135254427451590) (lf 9076770938758344933388) (lf 135254427451590) (lf 135254427451590)) (lf 14020088509751603462204)) (node (node (lf 5704687637) (lf 6641512492847125954576) (lf 5704687637) (lf 5704687637)) (node (lf 516147) (lf 8265042163909842763828) (lf 516147) (lf 516147)) (node (lf 140752589652184) (lf 140748628820006) (lf 140752589652184) (lf 140752589652184)) (lf 3457327)) (node (node (lf 828746454143238280) (lf 9298113855443775946768) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412161093) (lf 1130504670667014152) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 130855172161606) (lf 16577781927) (lf 16577781927)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 918841536568459288) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 1130534364192292972) (lf 1728595) (lf 1728595)) (lf 140753663541484)) (node (node (lf 112709673787525) (lf 918839882200670272) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796967) (lf 8265060173910305767468) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 9932505108) (lf 14564368585) (lf 14564368585)) (lf 141304224686273)) (node (node (lf 1252013892092182534) (lf 9664315408) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 4362575925) (lf 7822320307239519846454) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 14496235568) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 532497) (lf 6715389545532692463640) (lf 532497) (lf 532497)) (node (lf 98531217785703672605851654) (lf 1130504671472320532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 134155988795496) (lf 16040960235) (lf 16040960235)) (lf 3375473))) (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 123157516910646) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974708232082422267924) (lf 108860778528776) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664330421)) (node (node (lf 9731956871) (lf 1008916280780783688) (lf 9731956871) (lf 9731956871)) (node (lf 135802505322647) (lf 7379562416274619760686) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154291384394) (lf 9003083046053221351444) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3383707)) (node (node (lf 1499287) (lf 9297942718657935556624) (lf 1499287) (lf 1499287)) (node (lf 1135012671898681516) (lf 7822338327135587500096) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7315693605) (lf 108863999754296) (lf 7315693605) (lf 7315693605)) (lf 3342661)) (node (node (lf 99517413499013) (lf 8855220865286147522584) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1130533259848810532) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507057873101) (lf 9003083083436616695896) (lf 132507057873101) (lf 132507057873101)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780748316999696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 8855301930079440338968) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 1130522266074546232) (lf 5302231115) (lf 5302231115)) (lf 7449960495)) (node (node (lf 84122371432581) (lf 954857684640227372) (lf 84122371432581) (lf 84122371432581)) (node (lf 8929043885775664726162) (lf 131955623329876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 101164465455116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7047159865)) (node (node (lf 9731932296) (lf 1080980466318344259) (lf 9731932296) (lf 9731932296)) (node (lf 106115288719541) (lf 9298113871936450363438) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 7969885242734605287460) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 48932092846089) (lf 7822320286348798918672) (lf 48932092846089) (lf 48932092846089)) (node (lf 140750441922748) (lf 1008918473160114252) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927719) (lf 9076689904751377694788) (lf 7449927719) (lf 7449927719)) (lf 3391829))) (node (node (node (lf 1089541) (lf 878296495538143256) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 8855446045267516456984) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464516) (lf 16846225512) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 62129856946225)) (node (node (lf 13624500363) (lf 864790095440904244) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 8264961094718503436332) (lf 101716973625493) (lf 101716973625493)) (node (lf 135254024700054) (lf 91268994875406) (lf 135254024700054) (lf 135254024700054)) (lf 141304224653533)) (node (node (lf 117110136283283) (lf 7526956208386795044880) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 8855392017465150701620) (lf 1564861) (lf 1564861)) (node (lf 17181712600) (lf 118758396592166) (lf 17181712600) (lf 17181712600)) (lf 3244337)) (node (node (lf 972878684850651272) (lf 95667712540696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681115943859833552900) (lf 1130534357481406472) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584161895) (lf 8560262136579375169606) (lf 7584161895) (lf 7584161895)) (lf 3309923))) (node (node (node (lf 13221601413) (lf 954846689523949592) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 11677581358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14295916691) (lf 76974940848136) (lf 14295916691) (lf 14295916691)) (lf 16577896691)) (node (node (lf 918813498284261508) (lf 954868679756505152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 9298167914032467279916) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564270233) (lf 9002839851673342902292) (lf 14564270233) (lf 14564270233)) (lf 141304157569216)) (node (node (lf 1252030384766599174) (lf 6420241635954756255760) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4094074925) (lf 8265060179407863906358) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 16509747248) (lf 1925315) (lf 1925315)) (lf 3473723)) (node (node (lf 6510092305) (lf 774702704026288152) (lf 6510092305) (lf 6510092305)) (node (lf 13490512007) (lf 140754333892628) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 135255768875116) (lf 1941613) (lf 1941613)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605713) (lf 116561118134336) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771155) (lf 135249057988616) (lf 134704738771155) (lf 134704738771155)) (lf 1103514964915290292)) (node (node (lf 11745222791) (lf 1135017070347386952) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 8265006131814288850990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 101165136543766) (lf 1728715) (lf 1728715)) (lf 3326217)) (node (node (lf 31337759301653) (lf 8855247882485865283600) (lf 31337759301653) (lf 31337759301653)) (node (lf 532543) (lf 954868679756595264) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 118759604551736) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 1026919682161262724) (lf 7379508360984463310872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119310502125765) (lf 140754334023716) (lf 119310502125765) (lf 119310502125765)) (lf 132507057823917) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 89619861979152) (lf 1335429) (lf 1335429)) (node (lf 8633859947400709554314) (lf 8265042148516679974936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1130538758749208632) (lf 59928551661581) (lf 59928551661581)) (lf 7449731119)) (node (node (lf 7379382255801213173892) (lf 1080971124496269356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 64325255864357) (lf 138554572243056) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352151) (lf 8560181039900245147660) (lf 14564352151) (lf 14564352151)) (lf 1693417238545760312)) (node (node (lf 14161191059) (lf 1135023667417153620) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 8264961099116549947444) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353229) (lf 127554355527716) (lf 16980353229) (lf 16980353229)) (lf 3227943)) (node (node (lf 119307280507029) (lf 7822338300747308433424) (lf 119307280507029) (lf 119307280507029)) (node (lf 581699) (lf 8855446073854818779212) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 130855037943876) (lf 16040927463) (lf 16040927463)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 819744752580083736) (lf 4630585349) (lf 4630585349)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 16846340214) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1657386792662171696)) (node (node (lf 3020038157) (lf 1135006073083625524) (lf 3020038157) (lf 3020038157)) (node (lf 134702322458773) (lf 7822284272944942678060) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 101164599672846) (lf 5973385289) (lf 5973385289)) (lf 9445872513899808129212)) (node (node (lf 117110136283269) (lf 8855121781696298680336) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 7379562420672666271798) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 135251071254566) (lf 843843) (lf 843843)) (lf 3375413)) (node (node (lf 12751913102) (lf 109961363914776) (lf 12751913102) (lf 12751913102)) (node (lf 125907840311429) (lf 1130493675819008012) (lf 125907840311429) (lf 125907840311429)) (node (lf 132506789404873) (lf 127557845188696) (lf 132506789404873) (lf 132506789404873)) (lf 3228009))) (node (node (node (lf 1105927) (lf 1080947480969371672) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 105565196386356) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 6789077433839769534472) (lf 64327135158341) (lf 64327135158341)) (lf 2007157)) (node (node (lf 918828891648401540) (lf 1080969474624847936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104703966975552176150) (lf 8855247898978539700270) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622395033) (lf 8560181044298291658772) (lf 123709622395033) (lf 123709622395033)) (lf 3187075)) (node (node (lf 12282175639) (lf 774698305979777040) (lf 12282175639) (lf 12282175639)) (node (lf 8389107757) (lf 9298167919530025418806) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 1071975465952673840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375425)) (node (node (lf 417827) (lf 9297933715856727310360) (lf 417827) (lf 417827)) (node (lf 48933166964805) (lf 1130534358420930582) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129722662989) (lf 17181868148) (lf 62129722662989) (lf 62129722662989)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (node (lf 11216124826914795126800) (lf 112163608428616) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510599237781) (lf 81373255860236) (lf 121510599237781) (lf 121510599237781)) (lf 7986896951)) (node (node (lf 26939175854093) (lf 954875284275494988) (lf 26939175854093) (lf 26939175854093)) (node (lf 1515577) (lf 7822320302841473335342) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 127553416003606) (lf 1810525) (lf 1810525)) (lf 3162391)) (node (node (lf 5972893719) (lf 7527091316375616405520) (lf 5972893719) (lf 5972893719)) (node (lf 12953575607) (lf 8265096213702441074752) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 135252279214136) (lf 15906676933) (lf 15906676933)) (lf 3408201)) (node (node (lf 10847144907794593103878) (lf 7084369463003828371480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 1130533259983028262) (lf 119310502125705) (lf 119310502125705)) (lf 139104127590573) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 774708755769425936) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 8855256894083166552088) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906121) (lf 138003205521456) (lf 128107668906121) (lf 128107668906121)) (lf 9298240007368015970476)) (node (node (lf 9739988966106397196292) (lf 16107724912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691421747) (lf 116561923440716) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 7969732107153134878732) (lf 121510330671253) (lf 121510330671253)) (lf 7986913337)) (node (node (lf 26939175837705) (lf 1135019269370642508) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362543159) (lf 7822338317239982850094) (lf 4362543159) (lf 4362543159)) (node (lf 6241820749) (lf 828752495148138532) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 3825410069) (lf 7527136352371890192400) (lf 3825410069) (lf 3825410069)) (node (lf 1564847) (lf 1008916274136858696) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 9003056044246666379320) (lf 1892455) (lf 1892455)) (lf 3490125))) (node (node (node (lf 1597575) (lf 1080943082922860560) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 8855355973274968883224) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1130538759554515012) (lf 130305886871749) (lf 130305886871749)) (lf 1080995317913796782)) (node (node (lf 1138699) (lf 900827139535339566) (lf 1138699) (lf 1138699)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14161600663) (lf 134149814779916) (lf 14161600663) (lf 14161600663)) (lf 1711436585663037532)) (node (node (lf 3556974613) (lf 83572547584016) (lf 3556974613) (lf 3556974613)) (node (lf 516157) (lf 8855301945472603127860) (lf 516157) (lf 516157)) (node (lf 1843297) (lf 17181212708) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 119307280490633) (lf 1080943082922950672) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 1130481580922486792) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 118760544075846) (lf 16040911047) (lf 16040911047)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 900803493190197272) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060967) (lf 116559775957036) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879339945998) (lf 1130533264412213352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 141303419347177)) (node (node (lf 112709673787531) (lf 954863182198366262) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857884217955877012) (lf 8855337969871575646252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 6789077440436839301140) (lf 5973286937) (lf 5973286937)) (lf 210014103650366)) (node (node (lf 954862087250813060) (lf 105562780467216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056363) (lf 8855301946572114755638) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 1098979471933243440) (lf 1876163) (lf 1876163)) (lf 3359031)) (node (node (lf 204817) (lf 138548666662936) (lf 204817) (lf 204817)) (node (lf 8412670172895966150788) (lf 1130537656284774412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957033566408) (lf 17181638744) (lf 131957033566408) (lf 131957033566408)) (lf 3309933))) (node (node (node (lf 2617368583) (lf 13087637548) (lf 2617368583) (lf 2617368583)) (node (lf 1071961176664227982) (lf 105565330604086) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726248130400632900) (lf 101164197019656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 81605370723237347941498886) (lf 109956397858883) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135801968418983) (lf 7822239238048180518958) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 135249863294996) (lf 778323) (lf 778323)) (lf 3482023)) (node (node (lf 1237139) (lf 6641611572038928285712) (lf 1237139) (lf 1237139)) (node (lf 12685058221) (lf 8855337980866691924032) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 140753863868464) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 1351717) (lf 783709903281045528) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1130512369127571492) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792233005) (lf 9076843038133824847960) (lf 68726792233005) (lf 68726792233005)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 819734301515366416) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 864774696573861912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874296258696) (lf 1130511270958104632) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7584211023)) (node (node (lf 9740205143287027277830) (lf 900827139401121836) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308936883) (lf 15033172046) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 9395634188) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852597337)) (node (node (lf 79724123619464) (lf 138546787237955) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 954858784151945262) (lf 3825639449) (lf 3825639449)) (node (lf 761933) (lf 8707691955289546227748) (lf 761933) (lf 761933)) (lf 3277089)) (node (node (lf 3825410057) (lf 8855301925681393827856) (lf 3825410057) (lf 3825410057)) (node (lf 141300197744825) (lf 9298113886230101524552) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 1153052358839484472) (lf 7047274535) (lf 7047274535)) (lf 3490127))) (node (node (node (lf 1335443) (lf 10939990040) (lf 1335443) (lf 1335443)) (node (lf 90671650296583557193433100) (lf 1080947480969461784) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793800333) (lf 1130534361642156102) (lf 121509793800333) (lf 121509793800333)) (lf 131407344877742)) (node (node (lf 13624254603) (lf 1135002771931029550) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025331) (lf 7084369473998944649260) (lf 134702591025331) (lf 134702591025331)) (node (lf 118761350283414) (lf 9003074034455920082956) (lf 118761350283414) (lf 118761350283414)) (lf 141304224719085)) (node (node (lf 83418980840614172431630340) (lf 6715299469142098378768) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516139) (lf 9298059832039456702516) (lf 516139) (lf 516139)) (node (lf 15101296856) (lf 9002839861568947552294) (lf 15101296856) (lf 15101296856)) (lf 3522863)) (node (node (lf 972861642219094152) (lf 8855446040869469945872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 97926090784102505085681668) (lf 16845438984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15503777959) (lf 134153707094086) (lf 15503777959) (lf 15503777959)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 83568118751256) (lf 13221568645) (lf 13221568645)) (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 7718215763) (lf 1130537662727225452) (lf 7718215763) (lf 7718215763)) (lf 140753663541480)) (node (node (lf 112711552868493) (lf 105564055650368) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339772698647) (lf 9298077842039919706156) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368537) (lf 1071938082557001748) (lf 14564368537) (lf 14564368537)) (lf 141304224555201)) (node (node (lf 1252030384833749010) (lf 116557896908816) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 4362575917) (lf 8265042165009354391606) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 15570108464) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 794641) (lf 7084324427007554584600) (lf 794641) (lf 794641)) (node (lf 12027736542807803314182) (lf 16845537300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906726091) (lf 135255500439656) (lf 15906726091) (lf 15906726091)) (lf 3408241))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 131953610063926) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726246480931749908) (lf 118756383326216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1135041812513980628)) (node (node (lf 96216999387271) (lf 1080973869248479299) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968320663) (lf 7527136368864564609070) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1153055654958497812) (lf 1810643) (lf 1810643)) (lf 3178761)) (node (node (lf 1253401) (lf 7084360451406527102992) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 7969885253729721565240) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 125905692565637) (lf 9297942723055982067736) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1130534359360454692) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507057873069) (lf 9076897081329353392216) (lf 132507057873069) (lf 132507057873069)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 864770297789153296) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 9298023787849274884120) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 1130533261190987832) (lf 13758980235) (lf 13758980235)) (lf 61030076637231)) (node (node (lf 110510650499205) (lf 954870334929666092) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 138552693194836) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 8707691942095406694412) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1693418338862825528)) (node (node (lf 1204243) (lf 1080980471888609364) (lf 1204243) (lf 1204243)) (node (lf 101717107974297) (lf 8855446057362144362542) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 8560181053094384680996) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 84628054252196339615170568) (lf 8265042144118633463824) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 140750441922744) (lf 1080976068271784012) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986798663) (lf 118760409858116) (lf 7986798663) (lf 7986798663)) (lf 3424597))) (node (node (node (lf 872488965) (lf 783715955561054232) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 9298167903037351002136) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 990904631520952460) (lf 16846258284) (lf 990904631520952460) (lf 990904631520952460)) (lf 62129856913457)) (node (node (lf 909820592747806859) (lf 954862087988478004) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702591025317) (lf 7379562415175108132908) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1153012773601722382) (lf 1777753) (lf 1777753)) (lf 141304224653501)) (node (node (lf 99516071190661) (lf 684626313432203280) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548467) (lf 8855446060660679245876) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 127554489745446) (lf 843877) (lf 843877)) (lf 3260721)) (node (node (lf 172045) (lf 98966247473176) (lf 172045) (lf 172045)) (node (lf 117111747322053) (lf 1130537656016338952) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258185) (lf 9002983994349209714758) (lf 7047258185) (lf 7047258185)) (lf 3342691))) (node (node (node (lf 11074183301) (lf 954870333587488792) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 123156980039726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1990867) (lf 78074452492296) (lf 1990867) (lf 1990867)) (lf 16443662547)) (node (node (lf 7527046280383705464964) (lf 954870336271843392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 7084360467899201519662) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622493385) (lf 107762072190996) (lf 123709622493385) (lf 123709622493385)) (lf 141304157438144)) (node (node (lf 10268893331) (lf 6715389541134645952528) (lf 10268893331) (lf 10268893331)) (node (lf 499765) (lf 8855355989767643299894) (lf 499765) (lf 499765)) (node (lf 1925283) (lf 2097200) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 1297089473536000016) (lf 7822194189957278826520) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 15503777927) (lf 1130493676490096662) (lf 15503777927) (lf 15503777927)) (node (lf 62129722712141) (lf 17181802604) (lf 62129722712141) (lf 62129722712141)) (lf 3375481))) (node (node (node (lf 13355786375) (lf 13691543628) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 17180983304) (lf 119311307530389) (lf 119311307530389)) (lf 1135041811574325428)) (node (node (lf 783705509597364358) (lf 112155421147203) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 8855301942174068244526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 7969822184643240591382) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 48929945346069) (lf 9297969740255699828752) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228309039) (lf 1008911876090347584) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 127555697705016) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 8412526040113556504708) (lf 7527082313574408159256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 1130504672680280102) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091597) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 79170072240144) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855337958876459368472) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153092) (lf 16845930564) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 110620845065368920025317422)) (node (node (lf 900799099506311300) (lf 1135014320024813612) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864341) (lf 7084333445201925619756) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577667271) (lf 9076689873965052117004) (lf 16577667271) (lf 16577667271)) (lf 2072827)) (node (node (lf 12013723795) (lf 1135030264486920288) (lf 12013723795) (lf 12013723795)) (node (lf 864792845495992472) (lf 8855256909476329340980) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1135030266232471756) (lf 129753378816036) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3260711)) (node (node (lf 101715094462601) (lf 8265060158517142978576) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 9298167931624653324364) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 134153572876356) (lf 16577798375) (lf 16577798375)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 819738699561877528) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 100067101294636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028197523471) (lf 2097403) (lf 61028197523471) (lf 61028197523471)) (lf 1657386792662138928)) (node (node (lf 5167521805) (lf 864791194952532022) (lf 5167521805) (lf 5167521805)) (node (lf 6936804533563976614036) (lf 8265006130714777223212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 118756785979406) (lf 48933972287513) (lf 48933972287513)) (lf 9335178535360133824700)) (node (node (lf 810731505810817156) (lf 9297843639466133225488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564843) (lf 7527136373262611120182) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 17181229094) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 1228942) (lf 112160387203096) (lf 1228942) (lf 1228942)) (node (lf 8412670172896167502018) (lf 137998104920076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992019110461640) (lf 129756868477016) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260777))) (node (node (node (lf 1543577607) (lf 1134996726496591896) (lf 1543577607) (lf 1543577607)) (node (lf 855780147877691534) (lf 12080234548) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 82472499068936) (lf 64327403610181) (lf 64327403610181)) (lf 68727329415253)) (node (node (lf 1171471) (lf 1080969471201927232) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 7084369475098456277038) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627771322520) (lf 9076689878363098628116) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195139)) (node (node (lf 1253527) (lf 7822194185559232315408) (lf 1253527) (lf 1253527)) (node (lf 1024061) (lf 7527172407557188288576) (lf 1024061) (lf 1024061)) (node (lf 1876069) (lf 1071986461069115440) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 1351843) (lf 6715398552731947221016) (lf 1351843) (lf 1351843)) (node (lf 57729259987013) (lf 1130494776941264932) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 17181884534) (lf 68727060930637) (lf 68727060930637)) (lf 3539321))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (node (lf 91882494649641645491191824) (lf 13422411848) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 134704738771141) (lf 1153002877862707212) (lf 134704738771141) (lf 134704738771141)) (lf 974903)) (node (node (lf 1140973577) (lf 1008918479804039244) (lf 1140973577) (lf 1140973577)) (node (lf 35737953558581) (lf 8265042160611307880494) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 129752439291926) (lf 6510321749) (lf 6510321749)) (lf 3277079)) (node (node (lf 31337759301641) (lf 819734302253563920) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953575599) (lf 8855446067257749012544) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 17181376568) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 10847144912192639614982) (lf 7379517368183718068248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 1130537658029604902) (lf 128106595147913) (lf 128106595147913)) (lf 139104127393965) (lf 734170311808974864))))) (node (node (node (node (node (lf 286725) (lf 878296495001272336) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 9297978751853001097240) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044953874296258756) (lf 138004547862576) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 9298226494919463764140)) (node (node (lf 79791760533807327459983364) (lf 16912769148) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7717969971) (lf 123158993305676) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206549) (lf 747674507178983436) (lf 134705007206549) (lf 134705007206549)) (lf 7986815065)) (node (node (lf 3288473613) (lf 116553870327875) (lf 3288473613) (lf 3288473613)) (node (lf 3825655833) (lf 8265060175009817395246) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 11006246948) (lf 8389369941) (lf 8389369941)) (lf 3473693)) (node (node (lf 5972893717) (lf 864770298527350800) (lf 5972893717) (lf 5972893717)) (node (lf 1581121) (lf 1080973869248528456) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 9076843020541638803512) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 1204363) (lf 1134996725959720976) (lf 1204363) (lf 1204363)) (node (lf 59926672416805) (lf 9298077831044803428376) (lf 59926672416805) (lf 59926672416805)) (node (lf 112713566560397) (lf 140754334285892) (lf 112713566560397) (lf 112713566560397)) (lf 1080995317913796782)) (node (node (lf 1006739467) (lf 95662746656814) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025196665124454420) (lf 810742496161595436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16577618071) (lf 17181016076) (lf 16577618071) (lf 16577618071)) (lf 1711436585662906428)) (node (node (lf 5704458261) (lf 6346364587667236257808) (lf 5704458261) (lf 5704458261)) (node (lf 499763) (lf 9298023803242437673012) (lf 499763) (lf 499763)) (node (lf 1585320401457348696) (lf 8707836070477622345764) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359023)) (node (node (lf 119309428007061) (lf 1134986279256702992) (lf 119309428007061) (lf 119309428007061)) (node (lf 1728707) (lf 1130485978969063432) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 127556637229126) (lf 16040911015) (lf 16040911015)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 900827138058944536) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 123156845821996) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339913230) (lf 1130537662458789992) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1153054011731837160)) (node (node (lf 112711552835723) (lf 1135007169977540662) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857885867424645268) (lf 918828887218683948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691792317210304249880) (lf 90169885884436) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1720439936224313406)) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 1126004373065187498) (lf 7527172402059630149686) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876131) (lf 13153894448) (lf 1876131) (lf 1876131)) (lf 3408183)) (node (node (lf 532505) (lf 6420241640352802766872) (lf 532505) (lf 532505)) (node (lf 1630279) (lf 16845488142) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 129757942218856) (lf 1925227) (lf 1925227)) (lf 3244399))) (node (node (node (lf 4764852231) (lf 11678277678) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 109963377180726) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762089264516544363790356) (lf 7969822176946659196936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576181)) (node (node (lf 9731956875) (lf 109964249645128) (lf 9731956875) (lf 9731956875)) (node (lf 135801968418967) (lf 8264961095818015064110) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 17181081620) (lf 778315) (lf 778315)) (lf 3514795)) (node (node (lf 12282159239) (lf 7084333429808762830864) (lf 12282159239) (lf 12282159239)) (node (lf 16980091061) (lf 9298059838636526469184) (lf 16980091061) (lf 16980091061)) (node (lf 7852630117) (lf 7305793459875714990136) (lf 7852630117) (lf 7852630117)) (lf 3195205)) (node (node (lf 10773348923200854310916) (lf 7822203197156533583896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 16845668388) (lf 57730333745221) (lf 57730333745221)) (node (lf 110016382146554406048989228) (lf 1153049062452035672) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 878301992559493136) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 1130512370469748792) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 7584210991)) (node (node (lf 9740205143287027277828) (lf 918841537910636588) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12282388627) (lf 16107044942) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 972854491231944716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852597305)) (node (node (lf 9731948684) (lf 138551552344142) (lf 9731948684) (lf 9731948684)) (node (lf 4362543129) (lf 1008901980485697582) (lf 4362543129) (lf 4362543129)) (node (lf 1024093) (lf 107763145932836) (lf 1024093) (lf 1024093)) (lf 3178789)) (node (node (lf 5972893705) (lf 9298023783451228373008) (lf 5972893705) (lf 5972893705)) (node (lf 141300197728441) (lf 9298167929425630068808) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986864231) (lf 9076897063737167347768) (lf 7986864231) (lf 7986864231)) (lf 3539279))) (node (node (node (lf 1597587) (lf 13087473688) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 1134990677303214104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 140754334302278) (lf 130305886822541) (lf 130305886822541)) (lf 1974385)) (node (node (lf 11476787339) (lf 1135014320159031342) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447589) (lf 7379517379178834346028) (lf 103916265447589) (lf 103916265447589)) (node (lf 135254427451542) (lf 1153051256375050252) (lf 135254427451542) (lf 135254427451542)) (lf 141304224719069)) (node (node (lf 99516071190675) (lf 7084234350616960499728) (lf 99516071190675) (lf 99516071190675)) (node (lf 417835) (lf 8855355988668131672116) (lf 417835) (lf 417835)) (node (lf 140752589652184) (lf 107763280150566) (lf 140752589652184) (lf 140752589652184)) (lf 3178801)) (node (node (lf 972878684850667668) (lf 9298167898639304491024) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681079912863791333380) (lf 1130522262853320712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 135253218738246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162467))) (node (node (node (lf 10000375941) (lf 107212584894488) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169894) (lf 109962840309806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933395) (lf 1130538762775740532) (lf 5704933395) (lf 5704933395)) (lf 140753663525096)) (node (node (lf 112711552835717) (lf 105558351306816) (lf 112711552835717) (lf 112711552835717)) (node (lf 65424767508519) (lf 1008900880974069804) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 101165002326036) (lf 15101272265) (lf 15101272265)) (lf 141303419248833)) (node (node (lf 10256632912558071889926) (lf 123154966773776) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 532541) (lf 8855337975369133785142) (lf 532541) (lf 532541)) (node (lf 1892515) (lf 15838576688) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 794689) (lf 7379472332187444281368) (lf 794689) (lf 794689)) (node (lf 12027736546106338197510) (lf 1130531059751780372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 17181769832) (lf 16040943787) (lf 16040943787)) (lf 3457393))) (node (node (node (lf 9597689991) (lf 13422362659) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 109964048269376) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400518164) (lf 127552476479496) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1135041812513980596)) (node (node (lf 11745239183) (lf 1080973874818842696) (lf 11745239183) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 864786791201767470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 90170020102166) (lf 1810635) (lf 1810635)) (lf 3211529)) (node (node (lf 1677910037) (lf 7527082309176361648144) (lf 1677910037) (lf 1677910037)) (node (lf 4362592311) (lf 8855355995265201438784) (lf 4362592311) (lf 4362592311)) (node (lf 6778560549) (lf 8560181064089500958776) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 810742502000967812) (lf 6715425574329711493144) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532535098123534404) (lf 1130537657895387172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 139104127639725) (lf 9076897090125446414440) (lf 139104127639725) (lf 139104127639725)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 878307490117713936) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 900803493592891416) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 1130534360702631992) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449927759)) (node (node (lf 110511187435657) (lf 1008913530458210348) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140480991253) (lf 131956428636256) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564352199) (lf 107761535320076) (lf 14564352199) (lf 14564352199)) (lf 1693418338862694456)) (node (node (lf 1543675923) (lf 1135023665269669972) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719513) (lf 9298167915131978907694) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832804045) (lf 9002902910864219226148) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 84122774184073) (lf 9298059812248247402512) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441906360) (lf 8265096220299510841420) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986798631) (lf 127556503011396) (lf 7986798631) (lf 7986798631)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 878297595049787416) (lf 1409359877) (lf 1409359877)) (node (lf 1062944631225090188) (lf 9298239960631389061144) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062962225558880396) (lf 16846274670) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129722695729)) (node (node (lf 1155085) (lf 954870335466537012) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 7527136367765052981292) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 9529851918) (lf 53332287332425) (lf 53332287332425)) (lf 9445872513900345131196)) (node (node (lf 117108257235077) (lf 7822104113566684741648) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548459) (lf 9298167918430513791028) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 129753513033766) (lf 827459) (lf 827459)) (lf 3309873)) (node (node (lf 1279072875734794252) (lf 100065759117336) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 117111478853765) (lf 1130538755527983112) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584161865) (lf 9003056051943247773766) (lf 7584161865) (lf 7584161865)) (lf 3178857))) (node (node (node (lf 13221666949) (lf 1008895936929988632) (lf 13221666949) (lf 13221666949)) (node (lf 96218744414351) (lf 131953073193006) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 6789068426640514777096) (lf 1728659) (lf 1728659)) (lf 16577880275)) (node (node (lf 918828891648401546) (lf 1008911880586788928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855654) (lf 7527082325669036064814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622493337) (lf 1153029266679037972) (lf 123709622493337) (lf 123709622493337)) (lf 1157563658807279808)) (node (node (lf 10268893331) (lf 7084324422609508073488) (lf 10268893331) (lf 10268893331)) (node (lf 8389107765) (lf 1008906378532208694) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 1044953867785797680) (lf 1990851) (lf 1990851)) (lf 3522875)) (node (node (lf 303139) (lf 8264916047727113371672) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 16845553686) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792478797) (lf 135255903092846) (lf 68726792478797) (lf 68726792478797)) (lf 3408249))) (node (node (node (lf 10134610055) (lf 13691805772) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672337) (lf 131954281152576) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704470319301) (lf 78074720927756) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 1187857) (lf 112163272900684) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 9298023799943902789678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 107762206408726) (lf 2056395) (lf 2056395)) (lf 3195157)) (node (node (lf 1677910025) (lf 7084369458605781860368) (lf 1677910025) (lf 1677910025)) (node (lf 516151) (lf 1080969471202017344) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 129754720993336) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 1368103) (lf 8264952076524132401176) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 1130512369261789222) (lf 110514274869385) (lf 110514274869385)) (lf 139104396091565) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 954842291477438480) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 9298059816646293913624) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249052438445024641036) (lf 1130522266879852612) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 132507192090799)) (node (node (lf 900803497552822404) (lf 819750794189783086) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64324987297813) (lf 7527055302971760164908) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564253847) (lf 118756651761676) (lf 14564253847) (lf 14564253847)) (lf 2056435)) (node (node (lf 14161207443) (lf 1135039058432458864) (lf 14161207443) (lf 14161207443)) (node (lf 101717040857240) (lf 7379562419573154644020) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338127) (lf 130852890460196) (lf 6510338127) (lf 6510338127)) (lf 3309863)) (node (node (lf 119307280507017) (lf 8855355968876922372112) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 9298239989218691383372) (lf 680003) (lf 680003)) (node (lf 15638257863) (lf 135253084520516) (lf 15638257863) (lf 15638257863)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 864780748853870616) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 105564659515436) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339946054) (lf 1130533263338471512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 132507192107241)) (node (node (lf 42334217707533) (lf 864791188510081078) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 9298023798844391161900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 135249460641806) (lf 5973385241) (lf 5973385241)) (lf 210014640652382)) (node (node (lf 954846693886673028) (lf 94567664025616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056383) (lf 864791189248278582) (lf 2056383) (lf 2056383)) (node (lf 1892581) (lf 1153052357631524902) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 1556630) (lf 10201186328) (lf 1556630) (lf 1556630)) (node (lf 7822338331541218279556) (lf 16845471756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131957033582820) (lf 130856380121176) (lf 131957033582820) (lf 131957033582820)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 1134990677303123992) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 116560312827956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 90169080578056) (lf 48933972254741) (lf 48933972254741)) (lf 8389566549)) (node (node (lf 43433863553039) (lf 1135012670153392192) (lf 43433863553039) (lf 43433863553039)) (node (lf 101717107859607) (lf 7379517380278345973806) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 118757188632596) (lf 778333) (lf 778333)) (lf 3219847)) (node (node (lf 10268893319) (lf 8264916043329066860560) (lf 10268893319) (lf 10268893319)) (node (lf 12953559221) (lf 900825483825446976) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 140753326932016) (lf 7315726437) (lf 7315726437)) (lf 3440961)) (node (node (lf 1368227) (lf 7084333434206809341976) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 137999715532836) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 8707908156658962727000) (lf 68727060930605) (lf 68727060930605)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (node (lf 11216124835161333678096) (lf 116561655005256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 119311307415701) (lf 675616913140924428) (lf 119311307415701) (lf 119311307415701)) (lf 135805928259766)) (node (node (lf 26939175854089) (lf 1080976068271767619) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339772813337) (lf 8855337970971087274030) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321741) (lf 135249997512726) (lf 6510321741) (lf 6510321741)) (lf 3424537)) (node (node (lf 48929945346057) (lf 8855256889685120040976) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 9298167925027583557696) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 8560262128882793775160) (lf 16443547845) (lf 16443547845)) (lf 3375437)) (node (node (lf 88859811120685952352403462) (lf 7527091320773662916632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107668906181) (lf 138001057775664) (lf 128107668906181) (lf 128107668906181)) (lf 9298240007368016167116) (lf 684626312694005776))))))
set_option maxRecDepth 524288 in
private def p24446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x68c6638f57822e3c9a7aac3dd073216e431786311a3e3cec7a9c1d903fa3cac0fd82c91a4608fc2d18e410aa218927a8c03b075d3d3e2a8862c9e9b126c27c40099d521eda003c07d1a0601fc688859900ee32c400080070012090c7a5c1fb1e773cec3904f49831e02327a3c1091a0d3d1612281fa9e8715443364f41873215b422e83b09e7f023479ec6f31e771d643bb83cc9e730a740964eb787460fdc75b4f378102384279ac4cd1e6711442574f3188be0ec2797c39900d60f747918f25029d3cb62bf847d1d71385e1d08e169e570b5478e4f298d261a3468582b71a4100d601c803519053c9e1cd83cd02963c9678887729e4716541e64f21833e0bde038809e85eb0bd419d82f69de3011c0858ef080c7018c0a5449188a2124278fc5730b813c760ec8f168e37076412181fb01c61c6c78dc7d30de93c660ec81fb1d9a022a78bc58d00d207f278ac1d9022e05cc16681fd1e27053c38e8f118f921bf2787c40501410b1e03d83d685870b1c19a82c29cb714442964b278102396a555c15d095d2a8e5558b2706b62a8a555c35106960d345554675823204f2338c51109aa14b2304c6750a8619c2302c6090a821812786c5151e171b2429847258fa21c92784c6d30a653c1e10882528fcb094c3f287e70e513c16329857f0cdd3c0e31686489e030ccc0e04eff8a2a1b4a77ec2c506393bee1c082ee9df31e043f387889def06440c38cce9deb1d643e04d799af2372c6dd86911ae935e66bc8dc10d1e35ca6bcc6930d1a35e2779c6531c813b6e08c814298ef3b6c63b8107196d3bc605480d49ddf1a7436a4eed8ca619ca775cd4f1aa218c46a64ee98bfa1b42716ce2d09f13b9e2d5820c9dcb0df473547638742144428983c48eaf1fec19887630ead3b8e16c8ee18fea1d263ed87489dbf14fc3124edd8cfe0bb425646bb839a1aea76dc10101f2323276cc0a901a53b5e0f08215006137b616781fc9b1f008c2ad43cb87360f2a6c1cd8f0d1e1a346c14d8f9b1e1a4c6f64e8f833e3a3a6bfc6850d0635fa76ac057027d3b4e0ef85a70ab53b460ec817705aa0214767c1fd1d9b18ac37649759d9a25d432f89709d9b198433189aa8e23022438887e10ddd1cce3e987329d9716e40fd8ec98c561eda763c7df0e5d3b0e75a8ec301113b163b68ec38fbe1bb2760cc390d0230ea75fcc1905322f4275ec4651d771fa43cac7db0f293ae61d084011d6f01341e146578ab61a7c32b84f89d6b0e6c3b683cc9d670ffc2de4eb18b3616fa757c37107153ab63f487d98d2e1b8e37187d88d4b14043524eab87320eba754c7df0ed9079e0eb81e69d4f072c0e28a129d4b071c4c64ea380e2026a750c925061e251274fc10302123232662c18302ee0634662462784ba189a74ec59b0b79195634f865509f13a6e33586b89d33046409f4e97837e0e143144e95882613fc20f40db82ba070a06bc0d7002e036a70cc3831c313a4e28b83b508693a461ad85e50d5113f627e84b70a4d380628585dd1c011aee0e281cb14210e5e28d86ba828b18346ec4141828200640a2439583ba012c2c082b503e5028e1cb833307290286051801501413a3e03880a09d1b015c1df46df80261b7c36e4e8b9bfa1e9a37fc7db0dfd3a262ba83bc9d0f077c16f820a890715940f3447788ee120c27c4e858b42082a148c291068d3a0e14482f09d03015c0a14e7f9cfe35cc6ba86871af539fe73f8dbb0d16373273fc6930d12370a73ec57b08560f1273dc58300b20f0273cc7a50ed139de3f087109ceb167c737c3a307ad38461d18e6e8f1738443c54e738b96188a738c7870fc539be2d683d69cdb16ac1054137826204dc0184e6b8426098a734c5170919399e0ef85ad041939961b183928f0f1fc43c346f98f921be2731c6530cd91d0e28984348dd31ba43a14e618a2a0d9c72fc69d0d7539763f087669cb716b410546e58dca1e2a391c7e70e4539666ff87a89caf1da43d287149cab0d8471947998ece1f843cc4e538e7e1f6c3824e5182ba06c2727c7670fc21ee2726c66106ae1a9a725c5cb0c011f2e3e5863a8fdf1fbc3f8873a9c93084c12f45c58a7e19fa2e1c5c30a7e1712723c54b0aa2188a722c53f0a82188a704c5231c11390e37387ec9c83168c33f47cb8fde1fc43e54e3f8b36170a24ac13b077212523e7c6e50f9d38961ac8e249c7b37f43f14e3b8a46183435f4e3986c20e42717c3551c5d38de18c8df89c6b07840f183469c67084c11c4415882a13e2718c69d06d217f435e46eb8dd61d1416c4e2f8a1e198435347038fce1c0a70fce1f071538b608f81be8e7b1f9c39e4e2b874a0e9c27c4e29850a0a92067c0cf03d608ea713c07f07ad389628785df0d51388e1448e2184260d941a34e1f9bfe1d7270ec1c7039624c270dc50f0d4d38660ad81be9c2f15fc1e14e158e1e18ae3ef87168c5318a42a4862a8ec31ba43b0472d8dd21cb2709c60f0cfa1b023d7c60d0a4619f435f46db8db61ebc29e4e118fa21fda707c6c51c1b094c705c7f70e571f443954e098c1a1b12703c2530f961c9e3f887269c0b04640184e0388a2123a700c63b0d521f346ffc7e70fc937f63f887ee9bf71fbc3fb86eb0dca1f8c3c586a909c7138c2224df986be0e426fbc365046937d629e87b70fbe1eba6f9c7ef0fe21d6a373c6e70e1118f613786110c79) (q (ReplayFast.packedGroup 6 0x157419a84050806346468787398ad21ce468e40e581ca251e78d87708e731a2c6928d230c8a3eaa19acd0b0b8216842ce8d031a460b3c4a3833484fb342c688839b0e7209f46778947080a100c68c8d0f1a0e320c7d48fa69f5716742df4fa7905e20b4348868b1a4a348469185730ca616747d585bf0ab61da431786450b8e1e9468e87c50452106c2f34f9d83be16847d3820a928f3e744a3809313753eb63428d209f5700fc1d783b10836116415c8d1c9f53065c7a3c1b5198d09f66858d11073601ac13e8d03090f16647cc408d8b3a023219acd0b1a0e0e24533833514dd09f6688806b0e72320c685839b03be16847cb820b0412343c164827d080a34647a38cc7080a34647cb8d0f0b42320c348868b1a42348c69285730ca6121c2df86451a0e347421d82290836290c109823684fb3e5c687803f0b42077c104823f0736170c2e0862f0ae2347420d83af0ed21e9439b8d0704520e2413e47398e7234427d3c2ed01193e96035839b0d22348469285730b7e190c68f8591079a1dcc3e486fd02a13e7e3428d228e73011c68587391a06076403685991f3e33bc7ce84051a321a2c3488d231a4a34842ce85730b7e18bc3218d071a3e0e241228fa383f609fc763cec70e2d3e767908f9d1a32348c348859d1e3e34827d0ce411a3d3e7e681859900da342c1cd8f99859a37b219ac37b05de0cd41c84739808e077c2d0820b0e7233bc1768d231f3a10147cc4f9d9e423e663458d188e7316840ef820b04120e0411f806b1f32101468c86911a4215cc2df8d0707120e6c317827f0e721d643bb83cd1f3716447ba4f99828e251c08581ba9f2f16847cac4031f053d1e021845f022e0ec40a787650fbe1bea008cf4700213e4e16681fc8bb30e8402985d88a7711fc240853b1a1d3e467ad808f83b2023a7c7c5c90bcd3e3615b81409f1716fc2e1857508113e2608b814e9ed70e6c16a8f231f023d6e7ad87749e9303f465845d9885e0f02216c42d0bb13cf62ba8f6a8947128c27c4eed8b320e6c1648ded9e763e0229bc4631a41004668d85370021159e0c58d1c8a7715b469045378a6e37b429a8d1100c2159c29d4ec39ce6347a29dc5370aba14ea29bcd1d0ad2343c1d085370b3e3bb229bc5371a21159e2ce8ec31e9114de0308d1d0ad2343c2b38d210aba3e2468c8537031e000229bc5370a6a3cf27c4c3a107fe11f435883c3198e014c7c3c1b519053dbe0bf85951edd3e160ef820a87eb167c1fa8f838aea17027b7c06107360f343b687730fbe1f2437686fd010e19e6002814e8023346c00886791bdb167c2b8853a811f165c6f6408d8d16348a000c08d0002023a7b5c3f50b793da6170820a9db70e6401d83b08cf3346c33c80108d630e847b746799a2201843588d0303b2166476d8f8103f60b247b58f771e92167469286451ed219e27b5c0611ed6022276dc0611d8b0e6c79d46b18ae2168429dc18b0b7d0fe67a185fe8573194c356866c8317191469240119a36347476283f91a320044681805f0572342c0c586ef0fc21d9c29d8e7507ea343c1cc803b07620ebc7a0845f090a116420d8d21198e348c64182b705aa013c67781991db519e668f858f848a341a242c3990b1d062e1d18be7011a02240c58033007600d46638d0f07ea15d41e183c108a212142ecc42709f114ee02f81d90dde1bc43f087a50ece1c7c0fe853b0b2e348c73a83f51a1e163e01d83b11e82117c3588d21056e331a15cc3f91a32017c0c9808d0de21e9438f805f0d16349469182b9059a12a467742b983b207f40fc8593047e347c3218628802334741fc8d190b3e077c15c8d0b1d0e33bc105820900ba05fc16482e1047e023469186ef0de21bb43f087a50fbe1ec43b387370df6053c008800f000a167c3418d211a4a15cc78f85bf07ea341c31786431a1e09ec68f83af0bb2163c33c42b983be0ae45934eed87ea0f5a358c03b07623d0422c8d210ae63bb215cc2c907f234640c981df0b3e0e8c34586911a4a348c69082ed05ca0ba42b9865319de156c02e808d0dda1f7c37d814f0ca62f9c08b8cc7090e128c27c85d1068e0ae4358866e890f121c357866c9edb07642cb82d503f90fe62cf83a307f20f5a33cc6790a793b1668d8d111d8a346c0308f7701121bc43d2871f1eda0b247c08d030b423e0c2c88d1f1a4a190c72285be9f07018468d8ec39eee3b0a7b7c0571edd3d9e29e86431ecd3e060ec859903f93db60308f7701121bcc3ac877707363c8c7b68d229eff16847434f7d88b211fc1d88d0e9edb34947b68f7b0b22347c3218e469ef70e6c1e64f77806600ec01b8f769ef302340448171006600ec7bbccc71a1e11fc1d085751edf0ffc1e14ecf83b205f41668ecf01193b1668880611a323dbc6858f771a06077c2d08e87041633bc170817f1a4602347628f649eef34646888061031e3dac0464f759a3e3dce3218d249ee3090c0fd4f6f80c20e6c0c9868b0d2202346928d231a421bcc2ce85730eb21ddc1e685911a3e190c2df4f6d8736390468f859107993dae2cc839b1e793d266888d1900c2348c7b2876d0fbe1bb47a44f698b3207641cd8e410aa218941e6823f0eea3d6c0fd4f678b92347a7b2c39b1e453bf61c18efc9ec70054012857f08fa0f0a7b0ce5d0edd3d7e3ac87769ebb120415b81429eb71e9438f4f5982da) (ReplayFast.packedGroup 6 0x5f468783a10aea3acc3178109010a1bbc37886ed0fc21e943ef86f70e6e1bec00783c30d62014c64182070592083411f818b1e8e09ea103ccef198e045c6858c5f02fa053a007c45908fe11f46638d210007045c79c40019a36003c00182ab00f632c403a8c5f00fe33bc0408d0300b6341c1588d1902fe03fc103800105aa1bbc3788d230fc21e943b3871f01fa14d42c984851a3e343c7b982588563341c07f8f790de21e9438f80fd0b2e127469142ab80fe01d40408c5f00b601ec6588d031a1633bc0be82cd040e341a12cc59f1e79081e0ec80ff0486000476681f88007003c68d8d11000601cc681806f1962341c121859900e233bc02d8101040e34640bd86f4840f341c6588cef048616640ec84051d8a07fc16482d51a4604b62ce85c10a8619fa072c11702ea117c021812c800f14ec75c8d0e8007346c0078c5f0006340c688859901ca001c683414b86ca0b12003c0771962016c07f80fd0e2e1f7c3768007011103f60ec8f7081cb317c67781770006344468185990736016c1e6876d0fbe1bb46838c5f010f042400040058aea15cc29b8d0e8007317c002805b004601f403c848700fa33bc36e8d1900f232c400285a11a22016c01180fd02fe2f9c043814b0006331c767831f0642081c15582b106fa08fc1a382591a3e10f407283ca9d9f0b241708f6f1a451b7603e8cef02ee00147bb8079196201f467785a11a22016c01180fd010f0e6c5f380870de61d643bb8f230796348c68f82e1063e0c84103835f06fa09641a382ab0296331a243ccb119de168462f8d11090e3e2c07e8cef18be32c42438d1902da168436e82c9040e08fc7cd86f48dbb33bc7b78d2305c2081c1c281ba829700dc0a5448782da3ddc0d38cc701fa052e08b814b010d0016688800500e6340c2cc8d0b00e233bc1cd805b1f3100166858d1100b6317c36e8ecf1a32064c0028d03090e33bc03b8cb101fa34442cc8c5f0736016c79f400598be01e465880fd1a22317c36e8ecf1a3201f46778d0b0326016c7ac80051e4e164478c4f599a22317c36e8ecf1a3201e46588d0b0326016c04386f30eb21ddc1e58f199a3e16847b98f8a9d9f342c02d8ecf00fa01dc6818cb11eee06342cc8f189d9f3ddc685805b19de3b3c7ac8d029d9f05f47674f599a1633bc0be8f770736016c00a802100f232c407e80870dde3d643f08767027e14ec7be43cb8b2210f41e54f59998e045c02d814b8dda1f7c37d814a8dbb057c36e4f199e32090c68346dd98be344467786dd1eb1121e1cd84869eb334446858cef00b6317c6f68d0300f2341c0888389128a3d261bf81ba8dbb06c40b68d0b00b63ddc36e8d031d9f022c76680109bdb166476746dd80f23d22008c2cd1f01003e68d801118be3d040074033834a012404d400f801e03dc0088c5f1bda346c0088c5f001e1b7407b819d03523d6404e840300653d660088c5f1a36003c36e819d035203dc02680338066343a36ec0f70dba37b67ac80988e73194c33f46dd9a223d7c20284030dba065c6858d191a1e331c7ce8d030b3201b422f804307360f343b787e10ece1ce41d846dd9a1634447af8cef0dba1014035816d07363d8468185991bd93d866858cef1a2234642d08fa50dbb0b2416686dc8e73157439c4f5f81ee02747acc0471906041c683400f8022317c68d800f1e830e8c2cf83fd07ad3a160ef8b268ee7065c04f46dd9a0619d60ef8e848923012404c427d81d200c2007cd110022317c68d827d001e05b42488cef1efe340c36e8405080634646878675013201240c38cc68ceb1664036816d073602540c38cc7079a1dbc3f087670ee6320c01f8f411a420adc33a477380da042c6838cb104863ed236ec16d1ecd1246248840502f63462248c16d013e01241d6c16f198d003e68d801118be09f4688800f080a100c68c8d0f0ee600cc0ce80990092011c6638c8308be24dc24884510ae6123428b84ab1266167420d85670b7d00ce68c801118be34441cd8cef00d63ebc0ec8599079a1dbc3f087670dba3d6404c80330092011c6638c83022e117c00980b907593d660358f588ee7346c0088c5f1a2209f400784031a1e101468c80971f621dcc6838f7f1a0616640368c83007e0e6c7af831f1f520adc69083cd1ec23d027afc06d05c63d7c69182451eca347c3b787e10ece3d046908d250ae6190c75847739a36004462f8d1104fa003c2018d0f1f62320c01f8095012e101468c839b19de01ac7d78599079a1dbc3b987e10f921d9c37e8f411a4206d466382b7063e0b240a7811502793ebe68d8d0303be16847d74fb19a2209f40078097080a042c6838cb100ce3ec4681859904861bd46778fb59ebe0c847d9c37f03813d7e2cc81d905920b8c0ff8d230e423d7c7b246f580ce0e6c1e68f270ee200343e986f501c53ec60ef85a11d0e3ebe10582e10961003e0078cef033a3d9e04f8049008e3ea27a3c2291a39003e0078d030b3201b47b38c831e8e027c0248fa99f0e331a7a3c1a31e8d3e9e1d083c29ecf011c7ac809e801f170c1cd81df0b423a1c10585c11e3e33bc16482e10aba15c4690806b1a46347432885951e461dbc3b987e10f921ec437e814f001e3d9c692427d9a1609f47d38fa89f5718fc68e4fa982da027c0248185198d3e9e20281911a313c6e04783358942348a13ecd0b04fa))) (q (ReplayFast.packedGroup 6 0x343c2b183d90b1216e4340862f0c6e18d46928d211a3a347c12cc5790b9607e635685fe83171bcc77a85b882eb00041f2876d0fbe1bb404340058c6e16e2001c11702ea053a000cd1b0006167c1d1800107b2001417a8c5e8023068c00840059a36000c2cf83a300020f640028484806b3b34042400583f2001402f8d1b00060e8c00083d917ce0b5469182b11a320fa40bf8d0f0aea09643178d070316005403d83c3078232c428b80ff0486128c2138425190600d468e808504521bc413d87a50e6d09f61ec8e6e83f307e468341fd88ea13e20fccd1b0006167c1d1800107b207e4691827d1a3207f4242ce2719dd07f600281d900be165c0fe871d0f921bf438b87df0dda121213ec00503b2017c0fc8d230b2e07f4001849f19de05dc68d8f770e2e1f7c376800500be09f20fcc003000a017c0ec84a919de0ac468c818b00f632c412181f90e2e1c743ef87c90dda1bf4002805f090b000c0bf818b00f632c407f86790109001668d80030b3e0e8c00083d9000a340a1ebc0691e290f2e28b848e8793167c188c3a305eb01d41eb42b1893a000a0c5c00300020f6473a8d1a800b02041eb40038006016c688839b1a36062c62f807100e601bc6778d03196207642cc82b10b36167468f8d23049a10f416a80048563341c0c58c5f1a36000468883d90b8215c468e85c3000601bc65880731a06016c7ba82430b320e6c21e82b10f8e1f4c3b883ce856310f42e486330c39062e001805b1a22000468d83e307be34646878f77001e331c0c585850b42166c2ce8d031a3e348c0ec8d07048a02340fd8cef0e2e01dc3ef8cb10dda03fc158418b83163442155c7e10f8509f60848084800b07fc7ad83ce8007344400083d91a36000c0028d1907c60f6c1558c5f1a1e340c0268f9503b201b42cc809f0b3616740b6819d0346347c6918cef198e045c16a814f0dfa1f2438e858f03fd00161cd800107b2346c683827d0352170c019809f0c5e331c02680471a1e320c00285850b42166c2ce8d031a3e348c0ec824500da19f40ff87190fc21f0c2b382e5845215a420d8f8e800b00041ec8d1b0b8618bc2e0855d0ae23474114841b000a1da43d287c50bce17247ba427d9a0e000468d8c5f00c20f7c7bb8d0f001e331c13e85850b42166c6818d1f03b209140fd87170fbe1bb408482b183060212046c06102e2045c046427d98be062e68d800107b20f7c0c5420d9d8e09ea046c2d51e263e02001cd110006342c68c8d1b011a00041ec8d1b1a320f6c0c5cf831a1d054e0ec8fa28007000c6884033834a0046024809e801f15d410640058aea343c2ae800500860eca001cd1b001e15cc69080031a1612847cf400f801e062c62f8003033e340c6858d070b3201b40ec839b00020f6468d80111962090c0fd87210e2e1d643ef87770e5e00cc1e485bd0b36347c047c43d079d00ce07b80fb0136011c6414011801e062c62f8003033e340c6858d0700020f6468d8be7002204640248033011e1c5c3ef872f05ca16f42a6854f006202c47a6847b1a4a14a426e408f80da3c6a008c00f0316317c001819f1a06342c683806d00020f6468d8cc70942348c167808f0e2e1f7c397874b002203dc17285bd071206142a5859b0622347c3428295048a3494690866f04fe1ab43198d1c8023026c0238f86801b042c7c34003801e062c62f8d031a16341c2cc806d073600041ec8d1b19de0b3400887190e2e1c743f087df0f921d9c37b874b0dfa09f42ae85750ae615c46878d211a3a000c663803301ee0ac4658871b001a054a158c10b190605e41c4803f08360c4433183b2800715cc69085751a1e05cc0028043000509f60078d0300da342c6838cef00221c743e486fd0e2e1f7c39787210eb21ddc0c58c5f0b320e6c00083d91a360ac417a8f15079e331c0d28049006603dc13e8cb1048610f41e48e9d1a3d09f6166800107b2346c17285bd0a9a153c2cd81791a3e053c122811504fa2772158c00f1a0601b46858d0719de004438b87df0e5e00041ec8d1b0b3a16f41588cb1048604041e4c62f071209fa158ccef1a16003c0c58c5f00020f6468d8d031a0e01b400887170fbe1cbc2ce85bd05ca00cc15842e58c5e03dc0858c83071209fc140824504523eac68f42b1801e340c0368d0b19de166478a8cc68317340c6858d0700da00041ec8d1b07be343c2e183a10aea18bc2e0859b0b3a347c6918245011e1c5c3ef872f03160f0c1c4805304fe0414641400f9a1600041ec8d1b03be16841558d19001e018403580670792317c6778cb11e4217041048f1f0092011c683857104ae348466382c31906347411b829d04522a9a155c0011a360f8c1ed8c5f1f2e343a007cd0b1a360aac0078d1b0b42077c104820b070206ea007cd1b1a16003c155c4a11a460aac2b98fac8557346c2d0800107b21702106c47f0d61081e3f8874d0661062e0c58d0a801f346c2d08d0b00020f640078d231e3e3eb20c5c47d1f59003e6838d1b0b42077c685800107b2003c7cb85c10412082c78f8d0f0ae2095c1728d211a3a062c0248047198e0b0c6418237000a0a7420d8229154a2aa428b843a8317346c2b88d1d1a4215146838d0b00020f6404e809f021603a40d28c83046e00c466382c304520484002829d08a62aa2007ccef1a3616840ef8d0b00020f6462f83df1eee) (q (ReplayFast.packedGroup 6 0x106400685130d1e1a0468e8cef1a16348c24c84f9084e320c0a48d031a0e09fe000858b073608a4083827f0e321c8438b87e10eb21f7c3e187770e5e179c1e7827b0c2a08fc3168d1e84ff000478e82c90e7105260398596811f000c0038d11011e340c0a48d0b03f233bc7b58d2304fe1f7c3db8d07057300042c5861d0b72347c31785a31ea619ec15bc7590e4109fe000858b1d6907e604281a50092000408c8f5d06690526000858b07361a2469184a119de3cec1e1408f810a000c0d280491a220004039808f19de052468585970066348c20086811a1e348424082b7063e050c16481151e5d05260018007000234442c5868f0d1234846918d25090214ec3ba87a50f7e021c68e80051a0d023e00086f705da342a006c0491d31001e04280010aba158c00340038002344466381490de2340c00683e10d0e1a346918d210ca6018c00083e10b160e6c16482e319de000c79283cc80c700047208d1f1a0e07642c5839b048a3d2a006c6f11a06052468880011a3207e41ec83dd1a1e16dc6838001010a3cb46908d250d02348c66384a119de045c00682c905710036000858b0e721c8438b871d0eb21f7c3e487770e5e1bf439b8cc7022e02140d480010b16018c07b827f070e0c743a58d1f011e0034658408f8736023a3a5cf2d1c82150c32c8eb9058a13241b386d480c7021402681a9013601bc0318cb08e7307640fd8737847e091468f871f8b463d3c72042b99e263c720fcc085029234640d486f11a06331c68881f919de0ae469089bb0802343c23184cb13810ae615c8d068cf700042c584878f82121a15ccf6b1a46045c000858b010a3cb43298d0f0ac6010c15c82c91f4218760ec8736857300042b18f6b1a46162c1cd8f1d0c3a1c647aa87e11a3a1d9c2bc8d250762116415c41f99a3200040fc83359a421a0419a41f9998e021468c86fb1a1e010c00081d90b160e6c1e6876f0eea1f843d287b10ece1c7c3df8f81010a1bec68784a11a4619ec0fc4737848a18d4765471b9d9216e20fcc1f91a4918763db87df0c391bee02684011e411bc60a48001010a01cc2cb8d230de202140a480731a2200040d486fb07b20f7404f804d1a1d1bee0a48cc7000234442c586f71eae33ba37bc001010a01cc2cb8d230d0234840d481df1a222f9c16f820504160c7c19085a706be0ab41be8d1f068e095c658843d0cfa280237ac0b101e905260a482f487e71a4c68c41499a160004688808502920f746878f2d07e505266858001029233bc176c68906690ba604c801701e90b460ef82ed1cd905266858cc71a22021437b8d0300e6331c08b8d0b010a000468386f71a06077c17489bb0802343c2b182d11a4616ac37a820b0f920b2437e814885d3331c68580010dee340c3448d2309a600046858d07071229bc0ef85ab04160ba4266868f072238dc69083630c111bde000858b073602147b583c30d1e348c38c87211a421f843ac8f2d0ece1f04687856300863d541d88d1d08b2021c69242d185a23cba37ac0010b161ef4243c4870b711bc63438d188b2f077c2cb46ef8fce1e4a2e3c3990ac63cc217ac2f51a3107e600083990ac60ebc29e85b90832171c31785d51a3a15e40fc468587320ec21e1c1d90b1a3e4a0bac07d03be0bb47734085810a341a043c5790571021662f80850786021c677800102ea344423ac4a90b1d021e00081751a221a14681847507da05fc04380010b1a076437887a50e3e3c740fd8f2b059209146918d1f0d1a3bcc69046ed8b1e000236ec0010d1a1ce469042f585ea00020bac00107da0e6c2c58061079a063c0ba46858002077c59382e10b1f1a1c69143c38002021417ac6931a150ac60ec8f44810b0bd468c8c5f00020ac41ec83eb1a1e163c24e849f1a4633bc0bb847507460f0c6638037022e00042c481091da2021468186ed03be2c9c3ef82c90c3b1bec0a743c3800211fc02b83c30afe1ac22c7c00105ea346429a8d0a87e71a3c69042b185ea346462f800107e6331c01b858f1a1611d424e849f1a4633bc0b8811701161bc437682b10f4a1f7c438871f0df63cac0a78d0305922c9a23ac05f0d0a077c68142b18dde1bcc3f087590ece1f0415843f385ea346462f861d1a16127c6778177093e33bc02e8001093a348c2c481a713761a041f984cb1a42349468782b70ac611d430485b90d5a18dc68e46b18d023482158c00107e60ac468784190732158c7a8468580be01746818cef05be2c9a33cc58d01f9187617a858f9a32000429ac49d0a69159e2b185870c6a16e217acd1918be3444030800107ca162c1cd85670b1e340c30e8d0b079a1dd43b681750f4a1f7c38f86ed1f020b2418f817719de128469186811a420adc663803705e918762c78d0318be3444030800107ca162c1cd861d19de12846918f9107991876030800107ca04246f6458f9a22159c62f806100020f942c5839b03be163c68583cd0eea1e9439b861d19de01f416f820b064208142d38387047e042468f863504fd18760008d110b160e6c62f83e500c20f340bb81748b2f16ac7b4458f9a22317c030800107ca162c1cd83cd031a05d22b3cc5f00c200041f2858b073605b40ba83cc8a77000429bc58b1ef514d63448d22890f000431786370c6a3b0c68e448580ae3a6223ac03b0f7e1e9437882f582120222158c00107e6) (ReplayFast.packedGroup 6 0x2a408943c184a61cac1e047b580f6018a3d9c6e507f51ec602881f08f37160c3cd478d80aa1e323d6c07d1d0d1eae02a8581057607ca3d2c05305d91e8e2b2803c8f43160c02c82de8317162c1f280390aca062a3cfc5510a8219ca3cec5650b0e18d43a6803c8f3701647d3418b8316022224bc49709f11e4e23f83ac8913015c24442b18b260ac23c6c5770f0b0acc0f9478380fe39d23c0c56f1d551df614482f28eef15d41ff85c08eeb0a5418d4771833e3a8a3b6c04b01391da67558e4f0b7100f601e822503cd1d9e202804b1e411d662c081f28eab14fc7374753819a10da0abc15702411d46038819d013d1d3e2bb81f08e9b39dc3dc85b88e9715bc0f38e570d090f3e2d085771f0a08240f983cf03e11d162c181f28e7f0d841c88739867a08e239bc7570d81045e2c181f081cb01c40ce80988027010c1cc81170026039221dc0751e8110de21b84ef087511ee2fc864883fb11ec0fe472185120af238bc5ab04111c3609080308e1315242ff45cf8b9e02ac10d46fd86fe0e4a37cce451d611bde28984328de7011c08746f182660482376c073013d1b862ce85c08dbb01cc04e46bd8a2614b2244c4891c2d1ade35b856300861ee472e86848cf3019433c46b98b1a07ea35bc5630b711ac62bd827c8d5f170c33dc6cf0145004e37c80128c3b16ac76e455f8b1a1872002c55f00090b9631982e489071a046bf41d783ae120a30ac69d1d3517662ba8eb2892b145c24a41e983ae07a21d9c399076507fe0ec81fe83f707640fd400d87ce00321e6c7ad0799171e3d687aa8b6b1eb43c645978f5a1e122c7c7590de514f63d287748a771f443c145358fa21df2275c7db0e7d0f163f383c4877f1f9c1df44dd8fce1e021f9c7f107e512663f88744890f1f2438644758f6a14f2213c7b30a79105e3cf84ea87f71e8427543f38f3613aa1e6c7a309d50f163ce84ea86631d4419843c18ea60cc21dfc74f0661004e3708012877b132472d43b183523c3a1d7c06d1f010b1e1d182c6872f1a741cb43ad87423a321c6c3a11cf90cd61d08e888437078410d420983be082217ac3a5082d07d60ee81f483e707740f941f183ba07c2102c1df04090bb61d083be85bf0e841e242d18d3a1ae215cc69d0d6d0a4e0f1829283df07740f742ad8d3a1af213fc35d1c3509f61d083c0846f0e841de414980fa3dfa042c0811ccd001e1d08e7a8007146c718400180023444001806d1a06077c0338cb1010a001c0388149046e342c16f80ef040908f618f835f064108de13f800682930004688800300da340c042800700e20b4469181490132011c6418d0702d6041c33e8942841711442554149800e02140ce827f1a15023e0aa80308003001c000849f1a31000600384750001001e042808f00e633bc003806b1a2216b473780010292342c0428cef000e01ac68883fb07e5001e0a48085011e01cc00180070b5a09f20fcc237066e08f20a4c20b010a052468c808f00e633bc03581f91a21082e04281491a32023c039800303f316b41fd8e6e8293021404781490dd9023e6778d03011e01a400180010b1a0764042820b07b20fdc687856303f2341c30e8f171a3e1c842d28759090d07e66778d03011e01a400181f91a320b2416a8d230b521b7212cc5a91cdd082e034800303f2346404280751cde00042d4858e83f302140348003000212740d48d2303f21a04690816f0a76331a0fcc08500d2000c24e8d2305aa06a40008f1d0e3a1f2437e814f022a045c66380491eba1ac2047c0011a160fcc6778d031a16000403485350005001e00382f4801b010c2e34007810a000c000800d093a348c2c4808f1a3e001c681861d1a0d023e1fd807500c71694737400787f601d47084003810a0004688800700060f841ee8d191a1e3cb419a4003800e344404280010572342c0018d190d0e1a346918d2102920b8c32980631a05000e68380070572342c0fc8cc7001a0004688858b073602141768d230d0234946908f2d1a1e010c0018d030c3a3ad468f87df0eca1edc1d780050b72106468e862f04b1000e00382b91a1607e4663808500021a046908f2d1a1e010c692800d00e2000c0b68d1107362f9c0ef808f05be1dbc190831f040a082c3f0838d071e0ab42a5854d0a7e15243b3834707620ebc10c8459083219b420b86af1e990bb625080068573001c13fc0010d260bb468c4007800633bc00383ac80130cec1998efc800f341c042804919de000c0b68d1100022f9c00383d907c20f742da85b71a32343c1d08f2d08fe348475c83bf09ba1a3c340853f0a8215ec20c85131a16348c68e81490932340c27c842704fe320a003ccef1a2200040048d031ed6348c15c855d0ac2158c0038d211a1e346424486531e5219ca15ccd1100023dac691858b07360f343ba87a50f7e0ae2004c085000605b400080091a16052469186810d0e348468c853b89023e32004c0011a22162c3498d19011e002400680010d1e1a240028d211a46349468e8481010d14de2bd85d8879f0e0471143c38e120cc43d68754811f000429b8d10801b021400085610ac634847968d0e800734440428001000634641f086930d0e1a346858d231a4205243298d031dda018a001c0031a2202140008be7034a001c04783d907ba16dc68783a11e5a11fc75c8e8d1a42137429f85410af6)))) (q (q (ReplayFast.packedGroup 6 0x3f1e7e38a749fc707947f14faf9f5e29d27fac3751c253fce2a685530c453f7e1b281eb1fbd3fc600f82049fdf0f746354fed85120bba7c9cf9304653fae0df807703813fa602380989fcf19b415f4249859609227f2c5ab00f208227f1c12305791cde2ce867e859f186c5d0424986ea0b3c124873685d301bc1744fe18d8e186c5ba4fdf808e08ca7eec26304ba169c6adc0731f09355e6ad8d570c6235627edc01504093f660b481bc9faf0d443534fd58cfa2aca125c24b0d813f4e0ae81ae9fa317e40fc43978bea0e5a6f6c5231bd93f3e0d081be9f7b04e414582d69f47106c6b442d385a6093a047c159011d0cbe037809c85af0554764424b865e092c16b4e2185163882079c0f31f7921c632f84bf10e1165e74885971f453f360a382da9f9719b41614fc9817a14ec7894fc7861e0c145014fc5860a29aa7d5c5171f553f0e1da84369f47142c2f28fa29f833dac0df4fbf84da09e458a4fbd81e200c27ddc0b1015210d27dcc25f1f72098a3a7c0510e9d3ee603c8f84851b0a341a34fb787420e8c203423b84760b127dac1bf038201dc07a4fb180a60b7a7d7c26d14a93eb603982049f570ed4219421b815e086a7d4c1eb03f10aa615483469f4b0acc0fc4fa3817e3c4a7d0c383068d1c96392822e9e4b1774792423b868208ea7c7c2130469187e30f86210ab51a561bb86948d4b14843524ef38a2a14b23a5c3791de503f6022874a80cb019407e4781808a1e027b2c5a31f1d360e2bb81f280d701ac7b24d819b061a0434486871b01045e02c81169cbf0d8c72f4f9f86fe3d427cec4d70a5d0b4e6fe86c105a6081a7cdc33d066608d27ccc26f1d5d39963658e649f2f056c1c182ee9cdb097c13180a91cd93d8e1a88d1c885717e411c432b8bfa0e5a16ec425085613e216dc2dd06560b6a35cc05f0d710fe62bc83f88e373d8c73741fb8e3607ea2afc56307ce157a72bc56f1cad3e5606685fe9caf011472b41e7808a15bc0f34f938bf2034a6c7c0251b1d395e7558e5703cd3e46095812712553e3e2e586410c493e3672c86a89f1701447c54f838ae23e0a7c5c57d046207c2388c56f008a1c440f34e7b8a1e39ea7c4c7a31ee609ea106c245041a0ac27c3c63511dd3e0e32285be9f0310142e04f7f8466181201ac05f006a0ac26bfc5711afe180a7bec0c113b1062e030818a9ef301b42af4f778c82168c7394ed38b963b4a170c2e10cfd3dd62a486068f8b1f1473c8eaa9ee739dc3984f7180ba05c47c4474d8e9a075a30ac6c705a6093a2f8c51906ce18522f5c5eb0be2156a7b7c1e103be09727b5c16502d200c27b4c5210a060f127b3c451099612327b0c21904c53d7e1d083a508653d7633386690ab53d6e1c18f5982d606fa7abc54b0a7e19ca7aac38302b606ea7a9c15d03793d460ae81be9e9f0de430d8e0e9e970e0c0b381ba9e8f16ec1e884069963073440947ef9b2e31bc1ef8da6854f173417a422f869a099c1174265850a32c43f782a684c3099419e8260845f08441174f458bea10ca7a0c5151d8d3cfe33086631719397e28a8e5e9e7b186c70686c69e77012404e4f3986c63cc636683929e5f01e41024f2b818208ba6fdc60d1bf63822794c57d03e11cb6129872d08893c9e1be8e369cbf1b3472f4f258a161aa2791c67d050a1d5c3614f1d8d9e14c278dcead04fd3c5634b8d0f0d85390e78a8e43036d3c6618c80a2996314846584f17842209ac1174f158bca142c3554e918a163a42789c41308413c3e1b9860d0f97148c3e547dd89ca11a2374c6e90fb917ce1b9838a8bdb17cc2f6855a9c371f2c31d84e71c361f3277ec521198d3bd633e86969c9f0da47274eed81923bb2779c60f0d893bb606180309dcf15ec7d34e1f9c3e1a9a76ec2851da3199475948718a0e1a5c43886a6887313cc21c4ecf8b2e1072766c41308393b2e1428eb386ae3aca727c5151c9d1a5633e86c31a1e1a52764c45302413b1e268852c9c9f1b247274ec58d9214ca761c7e31c993ad6119857d03e53ace15284eb0fd21a9a758c35d0a1e174c3544ea386c2341a74ec45109591d0628787409d3713442994e8d8a2a3a26268852e9d0f104c2224e7d8a16177473dc35d0d5139b603c80309ccf197c3308b288483090416b4e4f8bee397a554c511155139163f685c70a4d1a96663865f0fe637fc3524e41860e19f4663865f097e34423f8c06f0fe138c62fc8e27819a08e2711c5071c991f2e3e586c49c3713742104e17870a2c9a3c5c78b087d38462918e058826348a3a0c28506ae199409582a50e8213ac37387e9036e1aac05b85d3047137b630d86c49a33346421f4d7f8a9216f2692c7f31bfe3932547ca8f0c36295a691c6c50f161112690c0b7036d347e33e865f0a460ddc3618e3d04fd3476283865f0d4d346e32f827e9a331e2c3634d118d2e343e37187f4879b0f343fc4d0b8f2a1192683c37d072511ce23984f89a0737f46634cef8a46331e1bb8cb18cfa1b0a641c285040d317e1a9850501822f9e09581b6964f03bc0e04aa9899214ba3c7c0ef04c51cb6396878e90e31b8c3f447f18096027a3f3c5a90621165e2cb87ec8fc30bd427c47df8fd614ec21047db8466085c2ff47d3891e122c3e8c0570d611f261bd87c7862637e23e1c5e5195d00f62b7803c8f8315dc3dfc04b03e11ef603b8e048f6f) (q (ReplayFast.packedGroup 6 0x2bfa84dd09b0f35431620d8eaaa18711f43364bb9984e0f7c5dc50c186720cfc34e90bf87221b4a39bc69f0e6d42c685f8c30989f12043364c1ba162306c3478c4ea1631a2485850bf87ce3072859cc250d123032621d0b3188542f661483dd183942ee61d86891821310e6218c12a1732fe40368c288d0f1a243438c12a16f1a8434f81dd0742160c2ad50b5847e18b2002c0050d1e3132859c6930d0e306a858c6811831310e3448c429c2b16640328e1503cd42a61b190a8990b089c6424f739ee60a024cfd0b1136217944cf50b18bc2177c4d041fb8b1a07ea857c37f037d1dce03880490ee511862308a5e8f8b01bc04d42e5883600fc3e282e4a15b319c0bd8c5a9efb3df451250178042405a855c0cd03f13f061bf8fc0a1531b341684e038a2213247014fd78a1e149c72c827e9d5b3ab47eb50a784ea0e2a1cbc3630d960e5a852c52521471b64195475784221d5c3a55095869e425216bc13105ad37b61bc8dec9f3b14447ce4e6d80720002682cd051cd909961bb82649e470ddc79150a186ee2b72840c3a303be420284fc2bf09120af284ac3592129055e0978156a11b15d4846509d8afe0b7a84dc47d058116b62d6855a9f6310bc7d8423b84760bb284cc5e51945425e08d813ea10f07748435009a0123b6284ac35d157d328667081b51941114e26090948517114c1455095898624c2849c3eb1b2942462fb8e68a11f0e9c2ab854d0cfe12aa846c0531f4d422e1d385570a9a422633f84b2a10f078411a50858f3610da0abc45702ad420e1368a9ea10316b42f5477d9e5e1c5c3be43ad800e08dc1d6857f05853d0e2bc8f430c0d41fe2b98577057d41f62ba8fa68477016411d507b851a19b20bac17509551bc6065803085170a2c3784f758a8e155430341578516055a23cc53f1ee911ce23c84729f47073c0e689449aef3e8c6bb50798af608da7d8c57b1f611db619d833305891c360d1819d0e190abe03a876c85530abc1545077839a25da83ac1ad056606c2839c9b7060a26e2838c4c3098226ea837c525039e1aec0e4892e84770d94029805704753fb61a08337058901e60ae84d3095901de03b80791fd941b64b4826712b1418e49f9062a0cb01d40885063949a419451f493fa0c624fa835c54b0a7e19b27f3c1dd03c615642a38fe69a13323c1158d08a0d312e44e0494189862502833c4c109722d82832c2691289250625c8a0e927f24fc4a0506384e609b451c5061860a24b282fc34d06a2258a824c30712ed24fe133893ea05b1d2c71e8f249d6719847594e9f850a413a32cc5810cdd0b9e173865898c740b48248b2298a73a7c629810718c5040e649810318c9416e0e588d6a00f005c8035057833a06fa149c1f30042150c14950558096026232cc11d0cb20a4a826c52301be41325f3c35517cd414e77c8e8697cf14245f34fbf8cfa29aa761d0551d860e147a886ba9d87415482b905b20aa2bcc7df905286af0d5c7614ba187162e843ad505d83962dfa82dc27920a541661c28f509c0b148c3068e04a0af072c5be4e0b9fea343c34c42519c16094282acf9f038a270a0afc15f00de06c25d0cdfd174134ae1268d2aa0930e1c82442a586960a92829c629059e358a828c3510d510d5e1ab814c8caf16a432b50398a7e40e2827c21106a60efa826c61b1d0d412e72585cb1dbd0cae1b4832aa09340b418789f6a08f14645bd504586d20d1a821c19f037d4106013802101e940fe17f82d886630dd464142a186620a82813d03f204e2c8a81fc30b06022d0a81ec3850a9e15543118d04a077153c2aa862282a32d5c0a6c2850495002e0a8800b029940e62a0862ca06f18a46b14fbf9f7e09c45be502182564082167c2cf162a40d63068b0e859f183c1675033808e034a818c37f205f0d841c9424b8cfa092a816c30b061a2842815c12b0cc60a92814c59f0ab5095632d8254a04f0c1458d4ffb87063fea275c37f1cc90cc62758330852f0a5c1164fe59eaa056c7f28f969f933f243f5432d851e0d1a151c23500a2360a12ac1e50545094612a832d04a13b46287812b1da1409676c82328e8b01643a250238ae619ba810ce5305493ace2878eb2a03f08e411a80510eb1407624c86d8a0370df4732501986e63822688cb7b16ea2d0c25f8cef0cfa344280bc015027d4056015801d01a139a61b3866b0a320ab21dcc3b9027639a2809c04d086d3bee77d804b057940462bb8573058519d60398674a01f0ed4734500d8af21802682c1e103be097a644cd431a0a08ac6444efb857a3ff40f8425784ae3bea0b3c4510996145c1da848a82c7059c0b18030a0173e1403e825c9a071f8c2918d02851b1a7c1465009809e01441614f8584c609742d38f84a00f005407a46538ca61714336500588a2124c24784cb0a6d400e22b84f88f633ff43d882bca0031f8c68e4fff8cfa21c27fec2bd0b020b02396c37901be186c29184130e593e861448fa09e7b148c79e4e0d809204fa24cc51b0bea0ab2169c3790e4e0b4a125c3751bfa126412582068fbb183c1bc8e0d0e95094e1bc860f04a51c1638087051bfa1e543ee86c49fc73f8c1164ffb82d6070a6fcc37f1bf138de1bf8e369fcb3f941794ff989ea13c42464ba19bda2e827fbc52316e91f6627286ef08d11d7e33e87d90ebd386e13883790c1e386a691c5231a45) (ReplayFast.packedGroup 6 0x16f22c7c3eb1fdd16166fe8dec8aef143c7678e7a8adb0e140df4561812e10222a4c65f1fad14e62948e2a891f0d7c1c944759b1e03d2215c53f0a92180a032c0650a72179a1eaca5f024e26d2170c07300210abe32481f91589045e2e58edf0bfd031e0228684806f14548544005806e30c400290b70e8a045c60882b518721a3434180c6822f1a2c34980c7987616746194037806e031c6194037806e00143a2833906860ffc007909a818f00dc60890c92186001201bc005216e1d1415a80370b563b0400290b7006e16846194037800a42dc08b834506720cfc01b8c330b360ffc12f80070b860abc71880c6806f00dc0028c3b0e8a0ad43408c38806f00143a282b5000a42dc2d1859d0b5200dc6018c2918722fe46198c370ac23de2160cc3f0d263052063c0c71f69062627a818883f7001c26587a083df06a404f40ff80be07ea002c0051852306461980ff000a30a460c8c3307461a8427b84f103ba160432b8659217503fe61c808b8d021a3461d849d186102263508345067e188c31485a704b901ae2d3862c8087042c7f44005983a02242bb80ff0ad200140218123058200dc0ee81ef219611647fc86850cb21d943b58c111d52163c0458bad0096101479086e117ae01ac61d408b80c2022a0f7c1230d421a7c278869d09ea124c61c865d08c6123c54a887b0bba156c2dd8a92811303fc0028123058200dc278869d09ea02242c084931866162c61c8463152a2a142ee86b6811330cc2c580ff000a00dc34f869d180618dc04440ff800a0b0401b86a10d3e1a7461a857d0bfe18bc1708c330b16022635b845908c619b461c4005979a1eac27a84f108ea122c22c8055058200dc0ee8c390ada07bc61985770f1a360c3438c3507aa106c5df8c03000a2eb4030803b1db61dac2c7808901ee03fc8048bc687ab1a8434f869d14f621dc26a855b187a16ec36841ef979a1eac27a84f108ea122c1608c0308b207bc61a858b0f5630e42b68055006e0cfc31b85b90f72397476d83d5175a2efc0d2842b0216070223acbcd0f560b041e380370d3a30e423a85d7177e161420586508b0b1eac61c869d0d0e161461a46878aee1a8434e82e10bfd175e3d58c390ada0b0401b86a1068a1a7c19f869d03ba3e2c61a8c030bae15dc3c6865d0d0e22242ad85a10b362fe412f8c37048a2962343c6a10d3e30f486085bb0ab6197c43d465d8d3a194653f865f1505175e1e3839b0d3a30cc205858b0c6e29fc4378a8314f616e432e85d71be911d65e684751805161620d848f9512197c542447588ea0acc0d1814088eb0b043d58c39182200143488c30800b07bc3d58055006e0cfc0d2800518661d9c0df4005982230d419c833f0d3a162c00286370f761ccc21580f707220e2453c8a710bca0a02215c33f01320f5e03781c087ab00fc86241ef8f5630e4350869d0afa17fc0f78c1105c21a3c61942e18c8a30f20c4c59d0955022e0c4808a856f1a7c2d582e083df01543c240b58c36183c5c3407f848a293a01bc3d900fe00dc00380b500b72eb41ef8c1c806f07bc03f805b07b20b0485b879b0b42166c15b847f175a00d65e68bf9186e300c01b8183021200d2160c4f709e210d47c58432856f30a45d683e318610abe27b84f1055e045c21a42af868a0ce421541ef9866016c03f80e882731aec8378939038e262a074cbad07ca30a2040d0bd186501fe03f806f00e2020205ac05b1851020619f81c280ff012c02d83d9013e02041d085450a9a07cc1ec833906860abc85e807f1e3e30ca040c3d90096027c19c834301020b0415b874481030f64025809d0102009c04f805b06720d0c0ee82af006606a405a8eed0f6207ba05ac04b07b2027c02d84f7068a027404082af035200cc79090bd01ee1a8434f8339067e13c434e834303ba02d421a80e902721df477d8ffd043a08e42ad85ff0c5e30cc6018bf92172166c1068c368103012c1ec834309ea0774018808105830f64025809d00b60d1419c82af022e001c71885c3186230a41f08c32855f307461883db185104e61a2833903de07cc2be823881033c84019812080b70f6402d8081175a0abc0258075013e04e485881a9093a42ca09cc3d901022eb40258075013e30641d186a109ee0ce4278834309ea07742c187451d6e195c09c82b7091e0e5473f42b79e5a01fa157c04b00ea027c1578c191842045c2c187451d6e001c09c80cd17810206620805b07da020485b82b70d121a04343865918710ade1d181dd09e21a8427b85830cae30ea040cc1f0102127461240818d121a0460686591845016e1d186a10d3e077402d855b07aa31041f5805b07b20f9c5d681dd0d3e1a841d1855b0b0a16b4025809f18623c8401981a917f22f5c5e683d7182101fe01981a90581016e62083e707d60f642c0857d0a7e158c1cc82c70eaa016c03f808100ea2e9c5d48baf17622ed45d2858d179e2ecc2e4824d03fe12745db41ff83b2194416a8475056e07fa620cc33183307742bb90288cf3310460c868d182516b6350869f074616b2158cc030cf20ac461b8c290f6a2f1a32cc69f0d3a0ad432c4bcf8d420d1419f85a50f6a09743164bc1979e06d45e050298d421a7c1d1902898831a4c3478c40a1971a7c34e866ca1931a3c61c50c38b061a7c34e90c28d0f1a743408687183211f483550c78c1a))) (q (q (ReplayFast.packedGroup 6 0xd6c35487e31bfa37b4452834508ea098a2c8cfb70c8a0e4a22ec4f10d3a154c2a286011ebe210a06fc3790c36037c691443d800a2fa45f1845d17dd035625a84f10d3a1eb444083cf07460e941d080610866174c61b8c2901aa2f1c21e890f11221484280835b1f1a149a06ac3a318521a742a9854509e20e841d280610866180421a84750216016c06a4475874630a41e78c370b220e8460e800500021a742a9854509e20e9421986010c5e106419c854d0aae00ac23a8d070c8a30cc040876881ab0e841d284f1086a10cc19c833f0f5a0e441c98645067e0e8c1d081c11f9e042c20588ea80c31a742a985450c0e018461a801d0056035400283a1000230743118bbe80c3154c34e85450c0e30d444e8061111e1c460028001044e300a030c0f7000a0f3c1d183a1000230dc60e8c29180610f420d8227178e2efc085805b175a0184388489d921e23dc2f288909087154c34e85450c0e1a0c61a47ad8aa615143d588430d9e1b3429487ad0c02168c3418c351c551eb644e83cf0f56210c29486cf0a9a00ac715833f218242bc7da87ad1c9122761b087ab108614a436686cf0aa6151443b80cd0bfe14e4444c3451215210e81885310a2a15141e785130aa6181c325889c9033016c614458b9c7a3a421e7c3cf1102162c7f985a30c82193e28985308b17210c2c58ff3079e220436785530a9a0074015864f1032222406c48199fe60f3c44086cf0aa6151448890310c0d193e421864f103200ac00e80d31fe60f3c44086cf0f56028c62981a9038a212a327cff3079e220442186cf0aa6153444483cf11022414288858b1086154c2a2801d0056036430389111fe60f3c44086cf0f5615142ab80a30c9e0ec43368c531056201c41080c10bca197c65649119fe60f3c44086cf0f5615342a281131f02193a482cff3079e220478e884291133a8c316458b9fe60f3c44088430d9e154c2a683630b15210e1e788811086241448d84d10f55210e482884290ef38ac19c8345000a08ca432c877111217944324843879e22040e587ab038e134440043cf90860f3c48848d980560074069882b1032154c2a288070c0e21ce0609098879f3e7c2a9854d0c5a0dfc42183cf1fe6154c2a2901b10e61904817860690e700ac00e80d31caa072446c48438aa615340e7884306fe2c9c316484390e6072442148738a9a154c31680ef0a9a154c31683cf021e009400e802b070a3d547c2821301b1215662782bc900736846d883df18e918fe1af86fc8b17341c31643cf9fe6009400e83cf0c8618fc1ec858b116d18fe7f983cf0c860e840e681c90746200c4398855105d0f3e1d18db1074236841e783d907be31d4012801d0b17241404e43cf9aaa3fcc0e681cf0b16193c6ea8f5f09e210641d08da1079e00041138e56879f0e8c6d88ff30c5e154c2a68025003a0f3c69e806d0b3242d40a9458b88323fcc3178545074600741d085f90c8218fc6d08db11b9e23f42c58769124707c400047698ac601143b4491d86fa2c9a482c5530a9a385c316451b8aa6151428d8602913b154c2a286010a263754341c683124622742f089049237205c0e28842922307340e788169217001411a48fd87460e846d08db107ba373a47dc5530a8a0e941d09015086a10dc28dc51b0c01236640088611096213c2cb8832916f0e8c1d088b70fde0f7446ac3e518d122de1d183a11b22163c6d34897812e04423efc4130fbd22561d1815d1eb6422a15cc3690bee0ae23d8c51b0f6121ee7d2873e90b317dc7c74855812e102a3e1c65f074d132e36c8ec2874f0d4470f41fd874e00bc28885190a2e13c41d281fd0995172e1bd82ee8997154c2a2801d005621542e581b5099603643038caf0f86072441985e510c11f0e48e85e5112d172e42a801d0056132c3e180d90392172c63e485591fa0724425402f805e0e9a265c4cb10b2071c81888d88997073c0e49031108500be265802f003a04fc67347c3912e007401588fd01b2030463e44cb8aa6151400e802b10f606d4265846310aa22540e489110a2a144c303891b11f603643e144cb836a00741d0802b19320364289851b0996072445b885490f721ec09390311086073c42c8515116f197c430487b90aa071c81888d48b97030441944cb9222049c42c43a79c560d0c19c80050f56132c43d88b7000a2fcc1d08c27074e2f4c24985ca916f0cfc0cd81be90f70b140d382be8997132c22c802f003a0e846138463027e2f4a265c7ab000a0ce41a1802f003a132c43d88b7027e0b12265c4cb12161324475490b874630bc1d08025003a027c5dc48eb908e0724475487b800a2fcc017801d052a0a7c0a18bd290df073440047bb9d16149a2b0c3a3074215823d8c3a507423d123d5c3a31eb6423a3c2c5150d3a38aa3becd39087a32ca3b5c5450a9a16fa3aac00517d631146258bc30f3a301a35bcef31e111a0e34189010bca226a341c5dd0bbe223a1d9c4190765179e35b83d90bce175c34146b78bce0f9c1ed83d90a9a15141d185c11b4d1a1e0da8cda8d070e8c1d08d9107c2365a32ec22703cd19661138e148c4708ac3114657887a242a2f3c3a31b4a0f642a685450b820e842f34651844a32a2311c41b111d179e6ca83dd1b75175e2a685450b81172e231829f116d16e605e888e8b570e140e045a38a263d7a2cdc54d0a8a) (ReplayFast.packedGroup 6 0x1ae415bcc39041b1a041064089856e1a8419f869d0c5202242a38f6f1c9617fc3da821d083242f472b42b7800a0d1427b833909e21a7421a8f7e81130adc044801d008e0d0c27a810b01521c3404d42b780de02220a4c01d008e0d0c27a81df05c201cc36e875102423bb203fcc1d186a052403f85890b1a083661d82b717f1052601a8c3280ff13c427b8433000a0d1419c823500fe42f485883eb175a01d40d48149083607fe5df8047013d05263888a4280ff0014000806d8c6e15a402282270e99016e1148bba806b00d479b8148806b30f43508345067e00d402d859f0f6a190c313405b8b3e016c7c18f1f18060fd41e48345067e097c0028339046a307461b806d18620fa45d6406d948201b4113807f17f501b627a84f1091600145ee843d048a2bea02dc49d06860cfc24f82f90b3e00141a2833907ea3e0c78f85c11f7208d42ae8c0300b62fb45ee8beb17e22f545f18bef048a164c2e48069073207fa02dc343067e0be45fc805b00da0b5461d406d97b60b8c5ec405b949628f41228430806b30f41d782c90b8618bc3218645006a0ec407b83d5180630dc5fc806d041a089c61a4035800a0d1419c8235067e097c5d68035149e29f4520861b0862302201ac05b001e00d2164cc3d05920f3a05ac0b5218e2be2218c00517da089c62543af97ee00145f2834506720cfc2e18c010c86191412f8c2d046a30ac171c245044e28e2164c4f50e6e0b8c2568c290e6e0b242ce8bf9075e1c6473b8f830eee300c1ea8c1d0cba30d21eac00500010f3e27a84aa829313d40a482b709650e96002869f06721a741a1857310aa408a1d1cf370d3e13d430e84aa87430d740608e4285cb0d0419b82bc84c708947c440c5803a031437841fd998a315c0b78c5a83e307c44dc830b136907c6186830f14b503f609283d481b300742be8ed280c336f464f841b1b29007644a801c805f03bc7aa401d805e007403081cb123500be00e8061102e071c400402b870a1e3a012c7bb0e95007603080fd005e07c44408785003a153407e85450b7a23f403086d2803b098c07e87ab003a0364012802b0a710366030802f9192071c423402b87460e8440c401d803a00ac0fe802f0f62393c06c402f8a8a155c29885110cda00bc6ed41fd822603f4012c025003a027a07ec0fd03fa098c3d58405079e19343d58539067e070436487ab0a5210141e785530a8a0e941d0810b0c9221dc3a1860681fb098c07e80610f0a1b4a0fec2630f0a0e8c1d0840b03fa03f607e87aa83fb1eac030801d005614e419c86d30c8a044c44485a301b103f62a2855709aa1e1433681fd1bb5018603087ad1102148407e406185ca01841e780ef1dc903f67cf84750f5a220407e87f90b8e149c7ad84308b370d740db42e58f5a22047cf82e48b2314843a54561997234ac6b1451b86fa392223ac7ad0a06220222ec7bb1df910c61d184b5211d0d6e1c88f5b063d0b960e4886e81cb0de43ab40d58cc23f5a030c3a30742018417280d5012e134c20440d581aa23ec3d68881079e0e8406a9015086e174c1d280611d260b941cb854d003a00ac1bf8e191f6a06fc1ad8fb918a60cdc072839086b720ac41086a5101d0b963d68263910207c60e4882e81fb07244278ded106d018607e806103e2166c45b41f181aa018447d80d500c207c408585e7003a3c847a441f1874a0e8421a851b086d01861e780610bae1922030c5d301aa01840f884311c5507c60f880fd0bce12d43d6888101aa0e5c1d283a1086a13ec29085270f4e1ea46fe8dff1cf6243c6f6891d115d07c607e87ad110203541cb801d074a0e8401580d1086a10dc28b85d303e220ac41085211cf6396427e41f18bce009400e802b03e2026c63b80f506fa410a0f8c3a3074222dc322880281fb1eb47cf88ea81ab03f42a685450b82154c2a281f101aa180a0f8c1f101fa0f3c1d183a11b5237446cc8dc707ba03547c38d4e83eb18dc77541f184c60f3c2e982e506b607d42a2801d03e2000422e8eeb11090d6e365864685cb098c06a868284c703f42eb41f581fa03541e78dc90742365c6a686830ba6151400e8633120223bc44d83ab044e24540008e6903e903f62a2801d1246098c07e83cf05ca0d6c6e48475113618344484475844e35321adc2e501fa0f3c1ad8d5108bb089c31b889a86b70b941d183a104c6102c07e8631113608ac1138c8d1a923bc432b8cb685cb098c2a9854501fa180c6e383cf1ba20f6400e802b1a9e03643ce8ca284c71dac07ec7ad1102007401580d901fa03541ad86cb0c8a098c00e802b01b20f642b082e50986212c419887310c10b961e783a11b2a36f46a58dbf05ca327a1adc0fd01aa00743d68881005603641318561003a15140f88001005603646538d551b8a0894261883281fb03f4365801d0a8a07c4000801d005603646538d55044a16e440340fd803a00ac06c87ad11020f641ad80d5080a1f0400085530a8a181c1d088651b7a36646a78ca30972089407e435b91b2007401580d918a50b962b482e484c7101408940d5879e154c2a2864d0c921b2c303406180c21eb4440845d01aa179c19c833f09e21a741d283a10866174c2c8888d11e6239c1ad85010d521f8c6fe8ded114a2c9c1e787ad1102117406a85e7067e0ce427883a1074a10cc2c8869d11ce23cc28085d3111a)) (q (ReplayFast.packedGroup 6 0x10bc6238c230b1a1da2063c16106720e4c431854702c21a742aa86cf0c02031a0c8c16106720e440c8854f0a8e16fc0b08313059106460b081910f920ce434e854f0ab2078c0ee867f10d619f41648c49057e0af47f3848118850b2643585590a9e19fc33e8319105a314436781c910f906460b0833903c607740c882bf058a0c640b0869d0672006c01683930da200d4338813e8323058419c8393006a1a742a385590cda19c436841618322058416482e106be0b8c2a3855903ba19bc4318d65044e34a2170c393059305840f081e305c20d1a160c2c90cc20b02170c38f06be077c0f18869110e218c2ef88830cf621f471785210fc607246fe882d198e3e5c43541619c6a0d7c170838f02c10b861af8349083621a417080a3062e221c435850f0d561f8c6fe8cef10f1106e20d835f086110d62678532886321a44438863086220b2219c0ef04b9106e20d887c8863049428786610742193c43a441b839220b2178cd0d1a86089464a416182c2028c2aa854703be07842ac8869110e19bc3308d2d1a8a3624300864104be362c122886682c321a41868301105a21ac0b082f087eb07840f18361068d0f5e2fe8369210d0f561bf819186c638d20c6c12b1071061e0e481c711ad060e0c18187031e064462b41838306319c0c28c58830706340c18cd0879f06340bb8cf487930d8400d81e103ba00a47c990868767099c1d8cded075f37cc75743a5838e237a1d1c1c710250d0e0118029037a06fc1c280f4860707140e5883e85f309cc13c889885e70a1417e8ed085e3077c0f185ca85df0bbc17f82fd107d0bbe41c830311650b8e43482e18cc2221a164c8bb0cc6245a160c65f11690ade142903e8563267c4ac89610bba258a157c4b90a91062e0028345111208cc320818a853f0dfc79c429d8a220ed43a184d509e61232106c01f002a083214dc0970225080e101826084c70e1407781ba8457099c757420d811e03ac0de42098cc611a2027c213009d03661098e6b009f097471980d904650076054804f0039081633590051cd107fe0298fb105be07d62bf82ac815b173405682f4803b00743de41d1803a3f020b1c01d02c5023e00e808e81e70074079418b803a34120c4c01d0bd9052600e861e826f00747b54105803a04da07fc01d0bd5020600e8f5c80d70074776405b803a3b5a01cc01d0ab500c600e8030806b30f401a81050072016c0358081093a42ea074c47f1d0102061a1833901d216c40408f2d0d3e0cfc1c886fb1dde0bbc60d867f0a7e0ef475c40739c3a28240e2898280d70cfc0df8039093e00d419f8339072229bc035806d838e26ea035c33f037e00e40cf814880b73cdc036814900da03fc0828039067e06fc035807304123c8437d8047068a0ce400282330b6213dc278869d086a11e43aa805b03ea0aba036c0ff006a041401c81890b623cdc040804d00e60cfc1a1809f00e6067c036406b8d4201aa0c4c1051e6e03a207fc1051e6e03fc07480ff1e6e05260828035000a30f401c90c10c5e0ce419f83911dde29bc26889bb061e2f846078bab03a2062a07fc039067e385c82180a081170134176406d8e2e0bcc102405f8b0a1f8a01cc3a3020a022c01c8105006a0014045869d187a0ce419f8343188619e4036805f217d01b624482bd1e09017e317805f0d2630c202fcc43000a304c5f08bff17562fd4606856501fe163402f855f00da08fc60b8f650581022e01a810503fe1dcc19f8339072206240458c1107121a4c602408b800a0d0c19c82bd067e13c434e84f514ca296c17881490115062619c8005068600d415e833f072208340c48a5a841b0c1460841ff867e06fa0c4c1890115075e3f384ac83131a7c278869d09ea19bc304857f091905263048f05091904166198035187a001434f869d020a408c860864502920004608829b187105260028345067208d40638a3a820b007400286a10d3e0ce41a182bf20fe0e9408290290312156a082c54f0b81022e002808b17c22fbc14e8bc881173afc14d829f179501fe2b8807e80b7001402d8bdf177a08ac603408980e600ca03fc6450c0100e65d683ed186100d66018035067e0f5c03f8035009a0cfc82b809e806b01fc04480350072022c61980e91481022e00280c70a6e00041128bbe807330f401a807f011600e4063c711186900e61e38005186600045d68039018e075a02dc005020a016c5f54105844e08945e140c78e1e18ac0638bf903be16b42bf82b6818f017c158408b81120014350869f0d3a15ec29b86010c0e18bc3209081186600045d68bbf186e2fe4082824504c502260028345067208cc29b888880ff00d4619807f187a0014350869d00023074022856f011230dc2c386350292022c2b387690f72106472e8e770c0e031c0f4857908b23cfc61c408b800a00040448c370292307485e90b107d62eb403a81a901161e8c0ff408b800a00042b780450d421a7c34e87151cf2022c61c85790cda181c22c83b2829318d40028001183a01141a28339043a08cc0eb87131cee1ccc3dc8567217a42c41f58bad008e01d40d4814901362fe407b824504f5022660e800500021a8434e864101122eb41f582c9043a1814825900d083208fc61c87810eca18ac35c820c85930fac320800500020114350869d1cae075c20c870f022e17fc315823f0af2) (ReplayFast.packedGroup 6 0x101429986bd0d9e0cb4291841705c623d220bc4011f3e12fc42d4405896a10062878399073e346c32f8ebc87f719c41fa88f905c6244c367853309b60fe60e2885287eb144c0f3429186d62384467852307320e7c1ce850f07e61dfc14883d511950a4628785130a5a19c425a829111a50b8e1cc839d05c50f5e68d88d286d70a7c1b588ce87ab02f420f436b853e0e7c1cd839d0a463c3446e860d087e1b943fb8e3b0f5e19dc45f83fb0a12133c0b5836a87930e641cd839d07aa238446588cf079223721eac39f07360e741d783d5120623fc291860d087e143c3d943d587320e6c1ce8fb301ba143405e841f0efe1e1c29184408793142c2ee860d0a46107477c843e875f0e641ce890d11ea0b8c48443a78a2a079a1d2c60d1a450e8e1cd839d103a205441283a1a03218343c5437d8faa1a5a1b5cf3311a50d0e1968f2512250ce647c835d065b0e7c1ce850707e6400218ec09703590c5e06e811086070f3470442e38bba15da15fc399073e197c2838ebd1ec50aa6284812708cd0a461cc839f073a197c6858416850311ac270846e84d303cc0e1424d873a0e7c1e24249860a0c1c18089f0848f1454156416382c606fa122c34d214d08ee2808d251df9083610882690e59074613180b481b30364092812b143103664f981271651006e00d80d8803b006c00e419180360832062c01b0189062600d81d082c7006c0b1408f8036023a079c01b01e5052600d8188827b006c0a44137803604da082c01b020903fe00d80fe8103006c040406b803601aa01cc01b007100c600d803081a301a47b6403d807a08947b9407f86f2383a00dc01b00fe04f478680d11ea20ce209ec07f003604f4436407f848a006e03f821d00360dfc60181908417084412942058a0239147114201870a0dba0f3c4cf0a59078e0288ed883c31ab41fc41dd809a10040d486ec83a71d1421b40d98702084c12e82010d3a0da406c832d00d503661b4869d0702084c14880d883431464102418b8a1a0e820c3c4c9041502262028088815b10a40564161849a0922069c5231bf500b683c823a80530de479e4005800a0aa2011c3690bfa389a00dc863003605840f1401b8046218c0e9801b06660d840d08f51030e0c0c171813d1025006e84385f903c20774119801b0052034c01682e3034100b600d802d10ce341c1be818b048d077e367903083a7008c43181d3063a077c1b5886683bf40f40d041d383be07841998361062e068645081cf027a22aa011c863047e06841a188630342008c122416186d2074a0a5c0cd1fa1008e431814b1c9e04f4292862f0a8e006c29887630a22218c0d088d103ba008c07b814b003600b414087310e6a39dc24381d502da049c09f8cc903ce335a011c14b047e15542a781df004600a407a862d02c1052e0d0814b0da6078e0f081e301a20dba0a5c1a1057e0da41b2814b0daa04f446f88cd00be38ba15fc1a1210e074c2e986d5027a237c73d87e31bfa0afa122c86d039e21f20d0c361210e06841bf81df03220e4c3208c37048a2fe20d0c361210e174c0d0831d074639ec3f18dfd074a09c444143a59bda206a0b0c1611986090c69f43a38792209c138891e86df1a74822436b83be146c1e4903a863b15542a381e103ba08cc7ca90868613136c29640d18612068418e80d08613034417188670aaa153c312854f0ab2220c30783830cfe0c24435434390da220c1378866867321b40e3882c863b21b4441826f05c6219a177c4db0a65061e1778187107d06461fa807e81a303440d088130322208c18e8373069e03441c283831012202c18283af1c250c7606881a107463d443fe43098cfa358215fcded11990a9617e82850549074e2fb908681a30afc068905b01ee074c65842f986d22162123c37d07e9064600d802905f2064412342c189a23f4a15fc5151e160afa068c0d105810be60f081dd0582091c1b48232858307840ee8363046601fa15fc0d101ee1a740f081e306860afc1a381b918ed0afe07b8029066640f47da41a18d3a0f52068c0f7003600a4068819187ae034a0c6c1a10641052e45982f9027b10bc0a5813d077a151c00d802d0ab2077409f8fca827b0afc0a5842f070e151c00d802d0ab219bc09e836b063a380c0c882c1031a2f441c18e34857f10bc1c382bf06123d6c0c8430982960d941de8fe6857f0c240a5842f057e0c762a3801b005a1564337813d1c060b0419c4309885e0e1c1d2885c82970bec21783870a8e006c0168559038e072c7ad885d10761ff4287836f1c2e20d41de831d027e19b4428814b0cbe0c2413383a6885f13442a785591c32057433f84af083713b429643c3842218443f28e2486730634669414b83c607740a54317a076097a15fc50f069e07840f181dd06ca0afc15e865b02461a9c3f686e71a4208ca189c51109ae14b2184c1c710610be60e788b885df061c0e7885685c7077c0f0838508650b8629086c48593084430782d2831b0b240c688508593049c09288b4848f091c17c880504ea208a123c81311b609dc445419185de22c445e8309107501fe1bf807e82c3182c2b08247048a32d2072c3c318bd031e14280e480ff05840c885470ab21a74337886306720e4c06386d10c5e01fc34e82e280ff00d41ec869d0aaa077c0ee8bef17fa302c1128227178a31347ba807f0832))))) (q (q (q (ReplayFast.packedGroup 6 0x28c15a901e86fb19f41be445d80be388a224cded130d110e1548a2c887b16446f68a2c886701ec01844318cfa3b8c77e42518c3609446f644279f463e7c0e681c91249050e01080150285107e6528c9708c631ea20bc4bb080b198c34d42978e460d2c1b88211052e413a094c4bf025110062fd85ef00710fee290845c87f3136c35e43f386ba143c2ee8fc91e490fc61828f9880173c4400540838106109a1f7c0830db50f5e04186de87ab03740a381bc879b16dc34c43af8bba1082192c60f0bba09c4700863b06520c9470343a78c2e1afc2ca843e85530aa482643a39bfe3ac21d0c2891fc90e7e060822e8413186c7084129825208221cec5131e390d0e06e8f528107020c281839f073a073c0e683a3102a3da470b83a10fe6228c1c18efd0686230a1d1c37f07433d44041839f073a3da43f98efd03923d6c41e439b870a098c077802f042605647c24083810621fa1ccc125061a38a2148c37f05223eca196c13703850c0e108807e85531b943fb8dec852300740df425985ae093404781ba849b03ac073803081bf03ac7a5408385220e641cd824d0992037c12c8419010642bc7ad8303093e128481882a9118a224c33e80c11b261e9464e42a9849a096428684d1096a0e641cf82a9065a049c2338791073e0e741f9852308022432196c40110bd0aa615485150a61096612c8083849a1324041881f09a21ffc09380df07320e6c8578f5b093e12840b2880d0cfa364c76a8cdc84b3093426884c9096a0e641cf839d0606193c47c88490a12049c233879104b223d2181c24d0992037c36782a912260a4447484b51f66385c06e88a9120e186c1e642a9849a132406f86cd082e12d41cf839d08020aa43c883f30a462432041c24d09a2132425a830307420e8c47c884901061dec377832c87470e8412684d1099212d41d1885301061dec26e8399073a02f4286841e8747093425a850507461e5c196c32d05510e8e1cc839d0a760f521d0c24d09a20a440e2884486070934264830309a20fe2181c24d096a1004154824d09a20fec3cb853501be093426884b505220e5c0e2839907362114181885a8553142406f824d09a212d41cc839f08ce1194093865b006e217a06fc0df119e037c12684d11082132446984b51eb622fc29180df07320e7c1cd839d0742070406e84410f121bbc15443a187360e741b68385114619f430d8d18857f1b3c299424d8d7a0afc06f839f073a09341d088cf11ba148c76283f311c20ef43f183d6874309341488533077a1b34367891312420e8c200424d8d7a037c12688cf0c5e1af41d782db8a2a1b34297424d849a0afe27d82bf0a5d0936306852307360e741268789087d0afe06f82bf0d9a143446542bf8a1e143448140df81be144c29683a1096a134416d83f084b3148c1f940df8742096406f88ff07de3b1448182bf077a23e21d0c3a1074e14540e38ec710990e9e12c8405057e0e9a202c62f070e1b4c55483a1120d0a063318280857f12ec15f43ef81be13441f743cd87360e741e684430f0e1de21f8c1c7077a214a12cc29101be238c35e84d104b10fbe0e38848879b0e641cd8302874f24341d0c52307360e741d040df877a037a1b5cf5302ba3cd422882e3895a16a416340df86d60b8c06f89131d8a246428581cb103e385c454890706870e7c1ce83cc81bf0dac779836b0a5a0d0c06f836b052213b415f8191039620a21a1c0df068509660e3884481bf037c1718291097623b478688f1074e38647b188c10fc637f467788e481bf0dac14888e901be207c29684ed098a214c0c8c1911556057412c84ac81bf0a44474839d120e037c45484c5070a3d4442943a7897612fc42243a3897623b2041c3990736020c1f8436b896a13442648343038e214a1a1c2e305b70d0c78682bf05b50d0e0e3885a860716dc1f742e3839618bc1c38343038e14341718e1706d60dc41818f4110990b8e286837306060b8c4864303873e0e74181436b873e0e7445383730607148c1814339899e079c77f853285b7071c42f429185b60ce41488399073e0e9c338890d120e141c15f8f630cbe12d425f87e906d6213216dc3a705b50dae3ca809708090b6e19c8e1705220e6c1ce83730a460dac4568ded0c361fd43fb87fb0e921b943b0844901ba07040de8383028e231c33e830505b20b6c193824307150dae29183391c2e3d6c287824d0fe637b4677889e8687207429183a28673133c19c834306d510be1db8f6686d73bcc414433986720d0e0e5829086730ce4338881e8673143c148839f073a3d8c3f183f30a462072148c36b053e0a4419c88290ce2207c20084bf1f3e1ffa19cc36b0ce20d0c19c8523120e12fc7cf884c86730dac14f8fb301ba385c1a184b50d7a14cc367842f06ba0ce2217c39d085d0d0e1b58e171f66037414f839d068610be456890d0c3610761bc8d22868719c41a185230802241a1a1c35d06d610d436784cf0d7a0a7c19cc671082e0e7c1ce83f306721f8c1a143cd9bda148c1e644178a1e142448c436b86d60e9c470436b8522205433888d30a120e641cf836b1082136c04b865f1a361fa43ca840588da048c1e4c15d03590dae33888d3024e14241cc839f097e346c75d8466865b143c1cc839f0cbe1192148c3f506d60a4419683c90d9e14cc26d83fb838a217a196c35d07f6) (q (ReplayFast.packedGroup 6 0x28b46f685230c361fcc3fd807f0e061c8c1df876101ba06dc116828304563c04091829703ca0bec15e89f8817f100405f8a0b039624ca05fc40108de273449785e1017e108410689de884316ac50680dd0826148c306850d20a61082237c46f0b5603741b98e050b4f072c49a446f88de249c30089c688df17ac2f086290b4e035c28e860f1921100670b8401141627444f1834d04ea0dc4108860f1eb627fc169875b060a0912200c4011c2e277c30783790b7a27342f087cb1419100670b846f0802178428a89c713a637b43fb87cf0c7a16dc0f389ce88df385c301834d04ea169c1b8860f0c0e3c1c06e81c107060304237460784221ca43918f2a8c07271c2de860288df0d3413a85a71e2e1c8c3ae87cd048a11bc2c945bd8c0e16f4509460784de09ac4e6460393b2273478789d28ab3048c69042418a4637b47708240864b3f8c0db40d386ee034a07cc50b0bba0c9407c8e1a848319f418085fb050a090216dc55905b5180615489d28bff05343ad45fb86aa3c8a2f6c289058917ae13a8279124d179e1b482ad1cd2407a2b9c3690bf615cc15645af9b2e36ec1f48c6e88c739bc16390648703084c1c084628b4f277c78789e48b2728041828a0c8b23164c4ef458b93be072c494457784de26e228ec0bd0182249a270c60f0aed12de857816b094f3fd450044a59f66279406e852309c11076209841c88ef16cc2db8f7a8887110c4f5447395da37b45b44219843200c212ac23504aa0ab2232c0ef2016098a22ac34d06962a921dbce6b00d60da4723804e868b0ddc1d2403d807a109a0ddc3a9081100f670b803c8073169c0dd816502d20da4723803883db01ac233408584d601fa01ec03d039226f202ac7e31bfa37b4510403d80aa00f404281ed1eb63ecc06e81c913ba2794157c3771c0907b60e489ea80ab021401e81ed039202147d980dd09fe08242138521010a3ecc06e837f037e05947f58363049a28b42c887f70ff21cac2e3820b0a4e274c25a903100d611942608a17076e01520f6c1c91f6603742908209145a28bc1ae902c83b31b44818403d810a13ac01e81d90392073449441d9807a02140e489ed06fe06fc7ad8fb302ca277406e89e5049a148427f83fb055e3bf425a81ed13ce1fdc04a83b70dca07642044205839a24aa0a4c4b7040900f604284eb007a02140e48f5b1f66037410489d3145e162c2bf403d810a40c4213808506c214947ad803d0a3a052201ecf5b084e02140e683610c5e0e1c1bf8feb037e3ecc1c88165049a01ac18f81eb027608cc1a083450b920b14239811308ee0254838803c82eb1304293414986fe3fac0df8fb307220594126806b063e05d40f5823303f20d142e486410c8a13e422a84a5094e16bc0a4403d807a00022ebc211190514f61bc8e9e810714f4041403d993e352c01e8d948ba3174417a44018bba17844ed41ed898613044f0403980d6100411c81f9042e016c0f680388ba317441a3442f8a3210ba104c379041110c61bb8430875f142c1d7439986aa0e62105c26b0415058e1c1816288cf0da4233404380de010a1e1c26b078503f60b680fc8b971774828444f889e0f122e4c215042e0bd22e2ccc11a7a090c6aa45bd84ce2762072c21101c916e64f68e7d13d511be30885e108dd0ec62e9863886a30d441d8422b869a08aa042c1cf010916b67388e868b4701ac11c40e586b20a1407240859eb602122cec3790c361eec362446f84d618ea042c1c90a4211bc50589df13f6283427f861b1dfa0fec2098d230fee12d44a080dd0dca114421f81bd078e0214255871f01ba1df41218d50841b083450645958c1e2dda2c9c30513b9163e4cc85e512b516366d58dc907ba366a2c4c35515450a4e1498f8482eb3cbc0ba432d80960cb22c3cd811bc50cb602482e51fbd05d67fd8ff106590216042817482e331d4680817119cd046608c84b08b0b1a046ed457f9dfa28020f1c21306c2078a2bec6b30bde1f822bcc5f91dd115de30689e48ae3271468d89c08ad3130c834456782fa33e22b0c3d10b3a12c20f9d03903e5157e27684ac81f732ec07d8c9285bb115416e435b86fe3e7c1ad4543863e0e42246c5430b890cb67fd8fdb0659122e2a1853f2111046622a867e81371144246855d0135015628c84511ece122c08c86ad00a9123602680490919157603880751d39078e72a81e304690a8e15182388ab7013484e4559a00e0dfc0df818901623d322abc53f0e11155677585551b8e18d46e845558c6618dc6e445538fb607e22a7c2390afa08ca2a6c3ed07ce31a20ecc3c70881033e203804d081901a61b280ce8027076403480128a9316a42ce840c805b08dc2bf802c84db09e41368a568883147c209844085c705741718aaa8403084c1004547809a1ac22a2c04d00ae06b229ccf91126e04944b845359e6e34ca28dd061125d13de187904880ab08e40fc805500b513d605882f4849313dc12484f48a1312e4578450195ba0c0456a44f784920c3c18589ee89eb27ec1868b1889e30c1c53244e18c1a3a1a26ac989131e388c4b6448989da12ba243c4b9098624da240c7ef0b1e23546c8447586e611be1bc90a084d30e14134446d804e115c3f0446b9dfa2cfa233c5f71c65119626184b91451118e147836e81e70e140e081bf02ca03ca15cce650bee1b2c15c833d046a) (ReplayFast.packedGroup 6 0x2e4a06fc2891eaa056c06f831501ce077c77d81aa82a3291c530802909d63d6c813820716860a141a983771fee19f41208af304c6051c0a882d8848319f47fb83770a7a1fcc7f04131851e04c47644207840e090482c8a5484833d6c81383a304810d5e5a1804116a509d653a8041150d081e01484eb040e09d455e4207840e0e4c591420786ae28447ad8b430052081c70b8af2840f19f41bb8125050a0bfc1a982110a7a081c3a387010e760b640698399028e2db432d81bf066612621abcf5b038e0d5a1d1c3530bfe08aa1abce1706ad0e8657383b316ad0e4e0e389f6847b099c52a40d381a614340db4029952e08f47cf8028864b29841428a6a8053385c11e8325148e2954535802915190a8e1518a55150e10745464325847a1f24192402984d6084433e82db00510d5e4f48a0314560b2610882c8864f12fc20243259eb608f41bf83630a850b6e06e8fb2847b08f453a42d38a460c0a164c5230bf50a8e3079034850f0c9c375423d9c2e08f2122c5230c3637f43938615040d08f61228ad1162a08f41a68357038e28ca122c245050e416413a4287848a0d3c55083711eb62acc56783a31c1109d60e389d6849719ac0b342459c2e3d6c1a78fc504ea17cc3ad8dfd048a37f413a82c920322d5a122d019161d08f6137826715a108be18a83a0845b0b8c7a941f380aa01041b481170bee07ca0edc73d03b60efa0f9c2951ea20cf411c82a3046a03240f9864883c71cec07c41db841e078a020c04120b201520a8c7470e920efc3fa820f0d8e182c015404180822952060c031020a10ba020ca471eb6054411e830504ce0304108834f0a1a08ac3ad875d04960b4c381872303b60a1c30c8613036e08bc11685e300820fbc38781e8847b2c6c1b380c10422099c1a7850d06e2090417d8b571bda1fcc3818723047a0efa120c22b0eb637f46f68b56847b0a0c19241519eb6054455982fd050a0d2c1b8824b0eb63abc1208ace82a33d6c1a5830b04561d6c6fe8ded02a1045e5438055047a045c5be8b7f06ba3fdc816905915e5045e02a9059152e08f436b82450a1617742e587e31bfa4064587826f05b6045c6af424587262c5a11eca7500aa2a5c122823d1eb6295453583af869e3fd41d1cdf307e109161228a9687430e0c1d04245a0b238647e28244873f037470243938c520b6a1abc3731c322d641828ba0848b0d3c1b982450eb637f480c8b0f0eba1c8c3ad8dfd06e6183c3608fd50bc20e7a16dc60f04de358a152c355205509561aa8be70cc64082122c245071609bc550423d84c60e14077815502b20eda0f2c0f91ca62f9a0f1c36904a903e609580f883bf04bc09a803081f3198c15240d381822af202ac9c300aa02fc7ad80d30d9e2aa40ef89ff1446288407c8d1f144d077e06981df01ae14743678ca681f33ecc34e901b0a2a0b6a069c9bd053e3d6c7d980dd01a60d5c07c823d140a28b40f28cef03c60e8c3f9423d8bba39ec05e83f30fc61fac11e8a0081f303e422143579f6603747ad8a2f146e0abc50340d3927624d4496893d0bba0d7406940f981f216e44ee80bd0fc61fac11ec3770cfa37f429d86c309ce0eba106c30106ad02fe02a89c3017e1b3c070c0a306fe3d6c11e8392817f01544e180bf077a28c402fc29f146e385c4f58a2d00be346a05fc05513863ecc70b829f01ba138405f89e31442289c1bc85230d8a0f0c3f989d10e0637fc10640bf9c2e3ecc06e829f017e03841ae85231e4a27943f18dfd096d083673d85d304fe196c1ae850f0cbe393451189f51c06156443d41618d9a14c2070c0bf06ba3c9481687e30f0e129205fc4e1145e10744f6405580aa02fc4e18f0d142a0d741de8a0f1a3a1f8c6fe8a0d19de038202ac0bf138601541de816108423d8c3f18dfd1eb6129c67785a682c33c342004055817e270c0b08055077a288a02acf0d144e385c4f180551ec5075610882671e9d05864e183bd138602fc0b089c11eb6075470b8f630fc637f410689e519de2772106cf630fc637f46f689be83ab393c4e24161817e270c786834f1c2e05844e389ed0a1a03042f28e7b0fc61fac3f68dfd0a761b9c0db8f5b077a27742c889e70cfa331c32f84e71e36117c21141619e1a07540b0820d1bda1fcc6ff8f63077a2752106c05f1d2105861b8834f13b6148c30d8ded0422099c03f87f70ff6037439587610382093c115838302c2281a0eac9d3145e179474880c10e4a1faa05fc9bd041a02fc4978a13141a0aa430689df0b560374708837701c33d6c4fd40bf841a02fc07b81d50e163aa470b89df1426183c1bc8a0d082637b470885230fee037407086e50f9e10fc0b48477076105a60e08f01037a0cf40b481650b450836237820d0b2e0f541c2858a87ab0dcc1ea860d0b4d165e13783710c1e094c1ea8383125a0aa450043d58382037470885a684a70c147fa87fb0ec21fdc39587f50e9219f47cc8329064e094c1ea82d8894f072c496446f9c2e11bc4f5834f145a104c30d8ded0a461fd43fb87fb0e921b943b08f5b140a19f41828eaf088a03741218fcd037911be70b8f5b13660d3c23787fb0ec23e6418289b688df40642534421839624da200c1cb12790a5e32d869483cb24ec4ec8597145902fe4e180bf14260794106c1cb1275079670b89d913d6084450983710b7a0d345128f7d0a1a))) (q (q (ReplayFast.packedGroup 6 0x3cc0e78a4d1eb6073c042813d16e60434048413d810a073c290813d042a117455c413d827a0212079c02f039e3d6c0798521010a0d540aa8f510666126432d813d155a07cc180814d06f904f6108813d0bf62cfa09ecded0fe614f40ed813c82ab1484042835501de2b7454e8af1050a04ac7a883330932196c280826504aa08842fd40f39eb6148404280f31ea63d4406e836d02ce1b143f987f70ff21c0c086872b0b8e2f9c05b8155053613f455a41558a7a082c5a2410d957614f45a040f386aa2b7454e8af115de2bd423a82850c1a1ebc3f987f70e060efc3e78be70446087c31d40ef8a0603ca017c02f04c603bc0ac8155021903ce0798217040a41ba10bc2951c2e0212086c0c5021908560e78abe840b0a540a2d059010903ce14a80851c2e0a5410280851eb603cc01e81c9028a0fec0e6892c840f19f434c4205852a3c9c04242039c7a346a0edc4b9168100be131815902aa00bc07783850126076a100c4b916d507ce25c8aba817f0e5c05f41ed89da10e20f5c043202507961398a4883b708647c241d38c42080a0d0cd57034218cc31a8dde834337a431b8de082a319f45364119823212b20a2c4b5028a0734243414588a20ee209ec51f0b39045e066829b022d04ce087811f80de027a048c7f31bd902160e78085023e02440998f9f15a904ce71b822f15ba3bf43fc85c70a0601042698aef02a22baa048c085039e047c04881cd12c9024671b8090823f02140e489b2812307344b34085828a3e7c01e8145012204cc0d0808506c20dfc1c890310a4a03343688579000604f485540858a423ecc06e80851bda186c3fb87f90e56074c105811f098627220e9c1c913f102165988aa70c1e084404241458122073c0d08b250a4a18a459086d9028906860e98f9f0341074e09981a10122073c28183790a42074c59086c50ff2171c0a88b1f012e05747ad84d3063606c20d0c133034213ac1bf8091007a3ecc0df8feb01ce059409b80c5022601341ad84370692140c2e98a5d1bda1fcc6ff86a914c5074e30d8b20834302440e781c913e104ce0e681330122073c7cf896c826702440994175a00e1f12099c1c9040902460e78091084e38dc09941678c361652099c22f008212d428185210b3a0fec59f411f8b8e16d4271852681db0c1c77a40918122140c0e78133023e07244dc803d1bda1fe42e3851f01d9055e7ad8a0481db149c2b484b50cd603b208fc1330122073c0e48503023e28541ae8ded0fe61fe43818dff0b8e346c35486a7141e174c32d8151141200f428b8fab076a3f0c27985590925054628f8174829718a40a2411f807a27146f687f31bfe1fe42e3851f0a060d74353865b0ae2149c25a80ed81da047a099c1c9137d047e7d984950499024608f803d0122147c28181cd1bda1fe42e38527090e092c2294091807a147c28181cd1bda1fcc3fc8dff0b8e072449e835d0d4e196c68d89370122149a08fc1cd039224d208bc0cd0bf242140a540ed851604cc08f83ca81bf0e1c187859281a712d4020c041026a01040ae8093035902fe1b3866b203a17c2048c16708a5020606685f903a6052a03fc28506ea0a8203ecc6d009f15342d7403980ae09f2014c095012200c200dc0290036054401c402b819a17f40fc87450ea5006e01483690d3a006c03f8213005603bc1c2828d009e097471080c900d601f4134407f807213ac54b82db0545016616d807e80a303247d4403980b2071c53a401b8052006c1b4835a80370204014801b0052084c01580ef070a00e412e401b88ce0be4028801b042603bc1c28293040102067ad808115e602fc5918b4306aa00a42fb828506ea016417f867d16ea148c30d86c70fe61cf40ed82a5208d02fe02c816d18c61b640408b7d15e6183c31483231b1902060e3805980520da406985f7017e000c0a58e31042e1d4c02c909101021e6c2dd847b0b4a270c04b84d3081901660698029017e052c2fb875300b21d6400140bf8052034c1b482b90052034c05f80df0bee0da407680c9008103b60fc823903d60cf410a808f037d037e01480bf0736037a00dc01b01da0e040f640df8052034c2fb80df022e085419e8341017e0da416b825902ae005403540df94ea00a406980bf1eb617dc1b48157016e037c530415784720cf47a840df83e62d4c0f28b9681a7034c06f802902a317f406681f900061cfc09ec3950225045e28c85e681bf034c7cf80be81a700a4851811681970a94374841680833d4c0ab824c8053032c0b6802902a20d9c02084990cb617d473483971eb63f1c68881c70197054402080d30196275a069c151005201041cb80d301962842069c15100520d9c02084990cce19a432d834d06e6034c06f813d02ba055c7a980e701d609340ef8093035a3f1411e84b507421d7c1c5413d81de0e14131813d02223d84049808e81a70dcc1a6804100520e5c7ad8e1714063f1c4f4821104ce08ac51582450eb5032e0ab8f53049a024c0658112808300a427580d3157a071c0698acb02a200a405f81a100822af20d0c6cb1e31034e01484eb040e00a40a8827516da1a747ad8b4306ee19f41ac824101a6048c0938b7b0a3239a422881a10bd213e427a810e84831c046fe8ff70d85081e0e3815106ce02fc02080df06ae0c141039059160d081e1b9834d0422099c115875b048a) (ReplayFast.packedGroup 6 0x2c4428a830915f216dc065409186ee024215cce1701e62c3470b80f31c322b941bb84d11ea61af406e8e0516090ac6268804081cb037470b837301ca406430687f30e7a0ac4585869d0a2a348c2088f5b09f22b8422881c7160a0154268804101f22b5a158cf5b1c2e2b840e3805509a203cc0208b0505e62b5a143c65f0a0e3ab213ec67d06ee197c0768871050e1f520b9ccfb1aea05cc670422f8562397c13e822f0bc20a32154c5df12a10a9610482a38396021213ad06b1e3d092e201804d1f4d00361f3800d0f3209d20a6c24b029a2ce4151829f16490a8e12581c713f205347a08b38829b05344fc824b1eb62c7459883bd0a463904599414d854625cc7cf814c8547092c70c8b1d1c2e2b6c1ba8f5309a2037459886bd0c3638445974025804a0b3a150c025064908f6012823c8037009400d4055804a015214dc0251f5d0a4e0128fc4851f009458b428d804a26b2145c02517390a060128b9284fb00944ce4275804a131a133c02516a509960128b4c84c700945ad425d804a2e2212cc025172d09560128b7e84a700945b1424b804a2cd2122c025166d09060128a348477009450d422f804a257a115c02515a508a60128aca844700944e14221804a298210fc02514a908660128a46842f009454c4215804a2a42107c025152d0826012894e840b00945404201804a2e8a0f9c0251519076e01289ae839f00945cd41cd804a2e3a0e4c025170906ee0128994836f009459541ad804a2bf20b3c025158505360e58b24829325d429c8cec815302a40859032827b00940e38054817b19f42db8e0a817702ec05e8a4282470ccc39c4117804a4172082c2f1044e08a464040e59c2e2c0a06ac06b022501f603e85871b0236143458dee80fb196c2418d811bca1a446c3404f80fa013c84985ae818f031c54a866114bd031e32f866314c503060128fbe810b009453a408196be2bac1548b5c80b309bc129403d86020532017c025099500ae5358025839e109c70b802503920214213802f00560d742818059007a3ecc85780e702ca04dc0628113009a10dc2e986a90fc637f406a89b280b3009401581c9020900ae2138e17004a109c017802b039204f4042805901020e5c06389ec80b300940e4808506aa04f4213802f005628544ef8379141a3d6c6f689fb0fe60a141df80c1041e0da4718402b884e385c0128427022e3d6c01581c900b2039450240598392138402c80e5810a03940a390ae80b314844ee89cb042209ac02c402b827a00bc292903100561b4208bc1c9004a109c09e802f0a4a28544ef86d906f210f41958f5b0fe603044fd4025804a109a082cf5b047627ea078c16715ea183457740ef9cea192206acded1eb615fa063ca2f13b637b47ad87f30a7a281a061c31f0145023e04781bc8183277c4f88e9f139902fe2fe8752807b03ac7a48071022100be01e8025805e0e6c0124091873e3d4a012cf9f005e03bc0178025012e044c066811101ba00bc06180c9016e073c01280971eb6023c05f87010e0e1c0c6fe87870a761ea4239846b0122110474a84b5078e06ea05fc3550a062f9c0db81f302460302012c02f07363e7c063802f07363e7c05f802f098203bc29080d50982148428180f1039e06b47ad8b45004a2b7205fc02f07363e7c05f80c7839e140c2908aeb16be16740799066817f00bc1cd80bf039e00bc077829501023e7c0798f530a4203740a440bf8a4a00bc05f839b018d02fe08b80bf0101031e01780ef039e140c2758521020a419c29387a70f5237f43778473018e04ac0e6414983b607cc0a4808483e72bc45b9820916d5076e5bc8af704122dc20e6c3ab050106b627f84c107f5056629f85411e050556186832682970c2c1d141458a0e3b72048c4ff0121013e25a804e827b0a5404241318d3a15f2086c523074d0416266836a81e3140c0e780f1005e0e6c576852116de1d2c3fc85c716d20244079820081e3073c0788b8116f200bc1cd85250dae052a078d0a5005d03be1cd808481b7036c68482291909036e69386511ab1030626c81ac8123147c293402f9f3e073406d802f021a030428180ef0b12057479a8677099a114425683c70a423d4c06e8f5120b20db404886c30fe61fdc6ff86e50d52163c223861b088225a2060c02f0182036e017810d1ea6036c266845102ba12b428b82e300f603d41da8fba81b71334228815d095a0e1406d82e300f603c408240c182ba3cd42668451095a1a7428c84a3027a3fec09882e300f602c4060413d82ba3cd42668451095a146434e84a30b5219fc2a882f501623d4a082c105201d043601780f39ea603ac073810502ba133418e836a81cb0c0414284308123269c4b58209134100be0178091039e3e7c063cb6b1ea6416406e8af104122dca048c02f0a06073c7cf9059028a3d6c063814501e6039455c80911539039623a8c5f0e0237f4170810d167e0394577410d8c361422079cb69167a2adc1648aec818f148429380f30f522bb40638a9c81e7149c2ce87a916d22ae4063c70318bd02461a18208805f140c048802f018e3e7c0e781cd01de13544ab896d212a1f8c7ad905912ee11d42eb8966818f073c0e680ef072e255c4b6905912ce11243f9853d1eb641da048c02f1f3e073c0e680ef12ae25b44c6852106b23d6c82c8977018e259a017cf9f005e)) (q (ReplayFast.packedGroup 6 0x32a06cc22b1c2e2b7c06c8ded1691036606c8b3b03162d4413287f31bfe3d8c5a58313038e27f20c5c22b04ca008c7868b4e81b3099406c829f16a1036613282630cf61b3c2998245168e0dfc78e90311f9e123c2888aaf1cce03640c542638456008c5a7424584560994021839d169d08ae4bc822b167607147cf89fc8483132435e422b839625e210bc4bf1311076e4c984bf1261068675a812282731b3c17741178a1e068202cc139041e016427582a280b304e402c82411f3e045a09cc2170036082202cc1db00b2006c0b68138816702cc1a3420181d63f6202cc1db02da01620edc20f03b61b2c10b41db85b6098c0b6863f048a0dfc135903103b608ac37e8201066e0b24232828e85b70d8c37e42578682095a16bc515003504160828c88859b15bc0f4414d824a05320fac23720f207d215ec99712f209f44c941498c1205040a442b98c12050429c897519a50a366b48d6b07be3192144c4c9030e0b9c74e426b838a090212ac1c50445003622f800c805f18bc01740258036085c70b862f0d461b443178629004a376211fc23f064105fe6798c6502fe35ca128c30f09e108fe1b285ec84070b14144832083b311fc24241d5877a079c7d341d1804628720e7cf2d0005072619082bc835b071c04241a18bba1f7c73e4195849a06f20c4c4ef0a59059e2448ec6819712fc13e40c3818601540e78189173e032c5aa835d060e19f443883bd1731032e0658b6f06f61f1c0b3418981962dbc14f81ce82cf05340658b6f039e059c3668b9f0cc2030c02a830d024a143c7658f5b16a9059e0a680cb16de030c02a81cf024a0a7c5cf8167016a385c2988b950c522c24288861b17320504332860919d5059e06181c500a9032e09e80c3839e134406580c4816b0a3405a89b101860a7c4c640c383120a3405a8f41136102d60b380b5131a06544d48f630fc637f40d0893b1c32030c4bf41a1816a3a920cac28d1f3a06260e3893a82cf02d435186d2816b02d40a686611f3e24ec18681250a1e3d6c765897e816b02d44d48f9f127642bc0a387c9097e09f44bf40c399de269205ac3bd0519016612a81c70481008e7ad80c3012202d41b8802302ba059c02c89fc82cf071c05ac0c3008629ba011c167016a030c0de80dd037e0e0c1b680910312381480c85230ff61f743b083290716008c1828b468047030c04881bf06da0e0c0b38189016a06f419e862f03a23a5c021864f00461b4a0c4c0591691008e06e90190a4609443fd81d50fba1d84194838b19e2008c1668aae82cf02d406181bd01ba06fc1b6833d0c5e0744021809116be148c702830316ba059c55a40b5818606f406e81bf06da0cf402180910c5e09bc05a8b5f1c0a2d740b3c64f00461b4a062c41b0459030e0618e170359030e00d81cd0c5e030c0e48ded0fe637fc71281d902cd030e129826f003618bc36b860f047e40da05ac26f04d62ad2021c2b91f66037414f80911f3e3d6c1de80430c9e40c429984b505b602d205ec48f0185010e1de8e171eb63ecc85781651f3e18bc15c86290b8603ac0a3829f0122010c35e80c5096a127c08986fb016a080c4dd8a7f14ce09f454140b5937e29f453483070179010e15c8035077a385c31786290b863ecc073829f215e024402185291e9a0bd42e6855480873e7c02a80e70312059431786290b8603ac06e82d700861dcc02580b50c0a07841b085530a9e3fb41ad40b58c5e18a40fc81a1098a02d40ca42d7822601ac16b41958c5e18140d084bf1706065456042b98572385c31786290ce23ecc06e829f01223e7c0f384cf0a26015416bc2d705b70de47028ded0fe61fdc6ff872b04162b2468d8acc85af2a2c25f860f1b7d0b3e029811285733ecc07390af057200a60b2802885733ecc07590af0226059403542038c2216320cac5e104d63572048c3bd05ae385c0728fb301ba0654101809100aa0ae4167860d0a463d6c57085ad1a350b5e70b80e51f6603740ca82030122015415c82cf1eb62b92167c2cf055e2c12167c5231c810ae6048820300aa065470b8b0d097e0b3a101c0911c2e0b5c15c82db0406049c4f242db85ae0ae40488e17024e3d6c4ee420385ae065410187ae85af1af40728e170c5e18a48578b0d0c1a3d6c2508ae50cfa375a15cc6bd096a06540488e1705722794167cd1b0cbe1fa47ad86e301da2b8a15cc60d032a141c35e84b501ca3ecc06e8d1b0cbe1f8c3f487870f2a11a427484e508890656072829f1f66037485781470122385c3178b1313da2c4409386290c1a12fc7ad8ae9060e0abc3d7867d16161fd428986bd0dfe1b8c0f384a1093e065434c8b0107ca36e2072c0e51c2e0ae41de8af08573024407281c71c2e0ef44f340e58122385c0728f5b057201544ee85130d7a079c25a89e10b6e0c1433e86990faa37f43d789e48573071c072cf5b0122385c4ef862f15ba03940de80dd15de0abc3d78aed0fea1af43718339096a2bac183867d0799039670b8add0122277c0a380e514f211d415c84b504fb0c1c13e42b99c2e1af45768a791cfa1f8c6fe8e0915dd039670b8add0c5e145433e852d094218a40788dd681973e7c19c40918122144c76340918122385c7cf8f5301ca2bb2048ce191c2e024457184131f3e3d4c23a80dd0749024670b82b901223e7c57784d100822b6417e82851da2) (ReplayFast.packedGroup 6 0x41647cf829a81a7034c13b8279147d034e0f28a76814b071c02a80a50626071c02a8e190396034c4bd899b1ec61f8c6fe8cef1331034e0e38055056202960698f5b04ce0a0407280a504b103960e38055039603cc10440d3807a0a2c01081fc807b00f40e58958807b04f41148e17153e034c55284551c322ac401e873b01f20ef456440d3836e08a407280c3060a19f400d8313159a034c56440e58352071c02a87fb0ec2039418281b79c322ac2072c387069e3e6407241a9a0322b1a0d0c61b05a50676092822280b3133c7624025804a01620acc2930109048e01086d28243004c0ce90ae805f06a40ce802e81e300dc05a409387ee106c25640419b5a36740c98dc0805f010420d81d702cd004e0d181a9033a010404981bf070a0db40de80dd1c3207fc19783f9002600bc0db81cb016a19c4762894b12a225344a180a59a063d8a017c013039607fc0ce8041037a068c0d48093065e0fe470c81bf06da0bec18d802f0ce20292017c02f0a5902964a48951129a14343e14013834606a40ce8041012606fc1c281bd00de04840ff832f01ea02941fc8ed91c323eb419e833302b2048c11981a1056a004c078810794ee25141388a4c80270fe43388ec505de1e84320801314e6107c0838a7912ce261c32f81b50c3633aa009c205190e323c63f8c790026322a102c1b5199505660ff819d008206f40d181a901260cbc1fc8ed91c3206fc1c283330676418c07886711d8a0c6c10282c50f821efc7948158840b194c0b340f1837e0e1474b80f1199a06d464841ff834606a40ce8041012606fc1c290070379048670c8774812706fc19d81bd0126093420d812083430cf419981a080833d6c0d48f9f0636021402081fd870e0a920f1c3d90d09076e1ec8eaa83b30f647bd402387d2008a0eac3eb004507461f38022839f12ec01141cd87ca008a0ddc3e3004506ce1f08022834b0f7c011419b87ba008a0c9c3db004506061f6802282cf13440b3417f8ba608ba035c06b20d904fe1ff813e82d3066c0ec40e581ca00920b1c5750495010e021802481230244012401b9e1a006a0b0c16f030a33ca01cc5750071056e11e821881df03bc0bf414d897a008a076c6d90daa18bc0764065844e15ac121827b0e621cbc155862b00c904fe02a84d7066904ce2e884f882631d8c0ea40c9803a060a05fc0770f6a1932035c2732105016e0d9818300a9009e035824d021d008616b801b02c2006c16b852d0036393c267805b004e385c31440198032008404f405b8036393c2e140278036393c013805b1c2e02446e48d4d04de03c202dc0270036133c01bc5b70045009e05f80270192006c16b83690d3a14c4356816901d6042c0fc82390096073402d402780360b5c29682d706d20ab41688131017e032401b8049034a04fc84b8026806f006c267801b06d20b5c06480bf055a00dc7278ec700aa05340b1813300963fb47ef414d82b605341918cce817f032400d8ef3039e02fa0b1c231047e0b0a058c0b1021d03be07781930acd032606482d70376013c2b9801b1c9e058c2cf85be82c706ec064801b1c9e10240c040c98192044208ec28d0045032600d84c90191046e2e18076819306ec05f801b05ae0da434e829f01ce03ac089853100d603240b181cd023a0cec0dc811b055a17bc23641ab8356015412481fc82370b5c1b4869d0d5a08d42c081d109f2195408d8673056a06ac02a80d903f9074627982f502420aec3cf411d86de04740df41cd867a172471641bb8262044c16b8369019a07fa098c3bd0035009e0138130836f09bc5288e0514a5013e027840f0045060601185c3009d056e1878a76828b127c03b40ef98da060462e402f85ae1454017406380c603ba095c60901fa031c66940ff85ba03fa076c6a300b103661289072818b071c4ab40af89ee146a03bc40b0902008a017c20904aa0d9c34e802f062a0e0c7d08f5502b602bc03b825701e900be35180591c6e00bc10440bd8756008a040c0b1086501ce262802280db0ddc0764023804601b412980bd130601cc26890590d7a020205ecf5b01b203dc036802304a6091478683bd16ce2d8468d87e31bfa33bc5af4023840a0dfc0df81471f6603747ad80d91f3e0a7c05e8513073a1af41208035096a3d342088023018a28741a28a16818b071415e402386fe06fc0a38f5b01b23e7c011812b03a102f614f837f037e051c7ad80d91f3e01540e283bd018a12d415e8023017a04ae5c5827d172102f61bf8f9f1eb61b3c05e40c5857e0ef47cf8055053e3d6c06c80c50046385c5c58b9115fe049c32f84bf06ea03b2062c3bd1f3e01540e2829f06fe06fc0a38f5b03b60af2036c12b00da386406c8f41018904ae0a2812b1eb60362095c01b018b03140958145839606ea095c0c5070e01cc1a781cb132e04ac1898992825734743f18dfd04c50316182812b1c2e03140e38145050a143c768820d15f603cc4f041458696385c50f8b01062600f40f18b8c825704ac0e3823a825707341828265036e03cc12e812b0289099633e830501e6073412e80d381a60a1a062c67d060a071c13289f3165a0c4c5948287096a0312132c2b10cfa0c1402a8a1f0d7a12d414384c91431098e677899081db0c1c33e80ed1e2a1f5c26f87d8848b2d940118982825706dc095825c84571e6c84f418b828e)))) (q (q (ReplayFast.packedGroup 6 0x1210ac3130009084e14f800484230e74002420f9d8a0012106c2470009082635e800483cf079c0024205858200120c3c1870009080e327800483ff396c00241fd9e3a00120f9cec7000907ae554800483cb3c2400241d98d5e00120e9c67b0009070e3388004835b1324002419d89ae00120c7c4d10009062e267800482b31444002414b89b600120a4c6c9000904ee3678004824b1b3400241178a660012076c52d000903562958004818314a400240bb8a2a0012048c51300090216002807f0d7a025c189852d0a2a0334348868b008236bc7ad865280ff04846b580050d7a025c0c980050242025c18980cd1ad10146028805e804310ac010855680a3010c0488f5b01b20c842bb8d40805707346394025877a001200ec01d1249004e3db8896800b045c1048e17043e3d6c1bc80131f6603741bf8f5100a2001408b8209004a143c1ae802b03e608841508219033a088c108861b05fe0cc41e0807f0e0208942cd4051800a004c7cf8124800b045c1048f5b004a004c70b821f00560dd40f9861b01821b043f98dff1cf6174c13f865b0fea1d246fc82fb06ba38dc1118871042a0d7c8578fb3028e059416c824d050604ec02882c5022e08240098df906fe385c0028085021e044c10d85410f7d021608b82091c2e3e2c3a785cf0385004e08b82091eb600940ac8e17043e021401581490a1e083411080ed002604440f980eb06a233bc05d87f301aa37fc7de8f63042903b67ad80ed02b235f20a4c1ad044504ce02682ce824b3d6c1bf831f1c71045e1518f9f04a904360c783ce81b7036c030803c81c735bc0b18d668173082405280b50d9e3a6c05280b504121b3c1bf8aa9091e0522052c06b0102082485781471f3e3d6c02a897d01960ef44d1408186ba3c943f587cf0a761f8c3c38dfd0bba1434209860d0a46045c0868ded1d0e3b3431c843f0172066c03380e3128e0762035c06b1eb625ea035c0a512de020402a82ff050a01ac4c2812504120a7c75989a0814b01ac4c282090f9225ec0408055053e2684857814701960ef44cd408180d63e7c4c2406b814a25bc1048f5b12f60bf409989a1038e01547a88f5302ba134482c806b06660cf419f9007208202043a0899a82673d6c4bd80a512de04cc4b490590279029610481c700aa38644bd80a509a2416476281eb12d102964d081c700aa38644bd8305014a0874035d05900d6074a099c209075e052c05a8e4f12b103160c5895703ca0314493813312ba082470c905912b625544a983af1bda02d43f986c91bfe3d8c4b141eb875e02d2062c18b0189079610481e5155225720f2c18b12ae07944b1905f1a3a1f8c6fe8f5b12aa33bc4ad41e58316255c0f28e8d0411062e0c5896306fe0d8c7988208831704cc4ae8f5b1f3e42bc4aa818b124d07960e3892682670ef410440b3816604ca0ebce170122295a0e9c99913420d444b441c38c92155410741a99ad235cc0118c64813302646d041a580e6073c49b41a18342365463481bb1b2106860d08023034a36920d0cc6b032631b20c1cd991b520694638417799fa05dc638415b8a7e118a01ec03d156d055e1018322825735a463281d51ae9048e05e8d968233075463841098d5a1f4a059c0b309f103ee80882c320d6170207cc04f090a016a079cd77192503be6e28da1004631d2072c3331d05034e2cf8462819f40442e040cd8f4a022c08940c98216032205dc15b010902a66ba8d69033635aa036c4bf00d9026663a81a51b61017e02f80b51d4e055c107829f146e0ef45188d1b0fc637f46778a2c80bf083c02f83bd1461017e04c805f041d026602a80a913b2033404c40a99426385c4f5834f01520dcc1088a2d1bda186c0d087f30fee1fec06e83bf0e561d840e0824f1d5e0e0c1658a048133385c4f5820f00aa193c054810f01ba28b40d080988153083c02a864f1c2e27ac09185bc8133048c4ec4059828204aa00ecf5b01521aec00e80a901f203dc26780e5019e016404c82e901b203ec7f480710aba01d425881190ca615846bc4099819e039407c84cf003a02a407b80d901de02647f490550922034c02682131ad200046b98ccf1926117c05d8225053a2912077c06f00e2074c03a811881a7033c07c84cf003a02a407b8099009a3d1c6ad80d3070a097a069c0a9003a03dc7f480e501b2034c12d80fa81a7007407c80cf01ee02a404c80e520aa3fa406c8fdd01a6190421a40d383d607e405d8c92819f03e4267801d015203dc06980f3042603bc08480991fd2415406782330cea1be4199825e8213034c079821300de070a077c2131d0a0f4c1e88fe920aa08cc0fc83331ce63922072c0a90641007605480f9099e042419080e501de060c00e8c52821303e426780a90d7a015207cc1a901f202a4190810918c9070e1c2900b038506de539865f14f106a605480d881f303dc05480a080fb41ac03e40e58202042462a40a981ca134407280f90d7a3b140d48e1920b203dc7a8815d1f3e3d4c199833d067e401c820806f01520204090809d20c6059c17782390ca619146bc41a98352134407241a9835203e40728e1920b203dc35e81b70d9e418c18d83651ea205747a9833d20ea401c81241b781ca0bbc29784ed045906a6072810789a2394207cd0591f3e03ca040c51108a23a7404084f881e703dc136810681cb) (q (ReplayFast.packedGroup 6 0x36f2026c0411b5101160208c711b8e07346d440398072016a020c045008204646e340458b3e1e0c16381bc808301046e38d991cea0054012907c808331c46cc80450082127c0bb4045830236f2020c1811b7a063c0d6849d093e1e6c6e98cfd000239b479b805d0aca34dc16a80d10e321c7473b8f1103d23dc40a7829519c604540744031864607c4667402b80f601cc6e1802b009a00c47738dd302da022c20c879b1b9a00040228d7b0082047c65f4045830a05e4672816919fd01060ee8d3b1aa6040431b8064806311fc672802b02de06140268d7b0ea233fa015cdcd005636ba017cdb118ea07346e74023861e0c1c59f40178276045a004c0170012009402240178012044c076815901221e92004c0310046005c004804e804700bc0278023002e352c65e8dbb02161ed408b82091b7e001c31a80610185008e01880230082005c18b802f062207dc06e8d4b1b76090c2d282611b7e18d452b404181ba044400b800980820022011c0dd00c601bc0118d2f03a2064c69a843b1a61008e697802318c101be08880410de61bb2031c535005e00c62e180178062062408b86450446018c02a8073002e034c0d04063843e0642018c0ed022e013c01780750122001c03140178312088c08b813b043e05b421d801701b61fc4087401782da011c17b84ac801301cc0284007806a001c0608009002e01fc7a640178012001c24f80170012001c3b880310d62046a00bc009000e030401a8017054e3d32018c009000e030401a8645006206b47a6907900ee01fc3b88017054d00c6004849f000d0026004807d00a90026043806f0276052400380c10c8a002404b8077035a05b401a81bd037e03ac7ad807f01ce0cec199900300623834025832101b2072402c4097806a01fc24b409381363382043c06f0c8a00240038035018205b40de81bf070a00840ba8076801301bc09d80070f2607ec83c8547033a11f40df800907061db40d54009801206fa03dcdaf1b9a066c6cf406f800e01bc0c7805480df170c0b6800700de01ec0608035014201dc83c86b108e2005c043406f80f6001c0608035012e024c03b807f200606b40c78e0d037a001c0c78055035a0784060803500fe400c049807b012e01dc03780ad006242bc025809d02ae0c8c35a83650c0902b6049807b000e025c03b806f031e005c04f407f815a02c4153407b80fe00d400380c1004306f40df807b070a1bd424b4007800e008409d81250aae170c06b8311009d035e010813b0b86038a010c0d70b8601f401080070142013a071c007005d035e01080070c8a035c01783c7001a0282010c007004219140a480d7008201540178075004a087c23187e708f212bc02081651eb6009c190832d01b20162010c0070042024c231802e800f001c2bd85370a8e038c06b80f5024a0e3c2a9860481eb151c06b907902b2079410f810881af191406b40e38fa2151c02d40d7809e009483c409d82e6058404dccd90336335204bc1330d61024e32285c2811f02f40a68d94810b056404d402f8332021200fc02f031e010400f90591ea6057c07a40458412022a006c18f008205b4090808f012601f40c48223013a16c40968045003e3cec0e8903301ae068c0d78cdf09520032022c18f0b62101c2b180ed0176062403e8223004a04840208e7f1af212a43048e63035e0a540ef8581000201140f487151cf2076c04b80e2825b0274047818f024235a43498d9481c7018434980f2813b063c10f809d00f3038c1fe807881c7063c01281211eb639fc0c780ed0176194c097409d831e024c0c4808f00fa088c0208f5b003e3cec819809d0876328204ec21f095604b411340938242063c0af8f52801b00340da86891955023e012804d011e160c098408f831e010404e8163011e345468982090ab61a3468b408f831e010404e83a90242023c6b680e30412156c3468d70811f063c020804d0126007c197808e812706dc0d98163031e010404e81210412024c2ad8197058636dc0d38cda836f1a4c0d9c18f008202740b18db30412156c3478db4834f0a64230409d809a01d41fb809c81b707e406d419981ae06646cb401f802e007c04e41a39aea07446b941998326369a06bc085036607446c84013831e045c09a80d707fa066400983c88333035c09a83fd020d04d60c7821f0459035e0c7821f02ba12b2055c0910829021e15384f880fb063c08b81f30176024405581f3004a035c03e818f022e013c0d1819702ce021c097c18f1af1035e06b81210409035e0c783c8815719142ab8f8280fb015c1c64013862a069c10f8199095a0f4c0ef82b3025e04d418c81a302ce152410482fb091a04c40278f83002601f204bc0d7015637da03ec1f3017613ec0128f5106da3e6c06b8c53129a25144a88269127e1f0a020c097008206dc07680bb042a048423185a900f906de21d804080ff0084231404180fe08240908097042a03b406680bb010a35cc0ec80cd1a9602141c48040810b36546d2819b1b75010613a81b7008101fe1048121012e01fc04281b3032608540668d971a8e07641c481cf14e5089e3438c9a800b398400240938126001209cc1390009041e0838004827f04fc002422587ea0012111c6f700090886144800482cf059c00241318262001210fc41b000906260c4800484371adc00242199d12) (ReplayFast.packedGroup 6 0x3d6c001401980023e7c29c80011f3e25d4304814119d1000e0018001128602440f38fb3042642bc000800b006a0ddc0a380dd1f3e024405a802500320e9420884f91e9a087a00cc001134e006449a400d8016000405a80370cfa069434c40038016000404880b512ee089400d8219130e1ebc29187f70e5605742b681bd001a259c06e82fb04161b4c4ab8037052e000a00dc00b000225dc112892f004a26240a680b5130e1ebc3fa86e3001600044bb80b5015e00dc10340198196268a007c16d001d005e05d81f4802b06b474e400d831e0032009c00b0b85003600f81b08017004c005813b01c1002e005801300ad002e006818b0002002c1078015038e002a00aca7903fe2624093865f00da00467ad8976801f0004750400d8002002c00980a1006a00340a4800f002206b406081bf1eb6008419d83330642036408e822b057100460078f5b0002004c0508010801f00040078013014205ac19080d90352004c10481ff007203e2007c0010292004c05081ad093e00ac7ad81650642036408e82b91daa1e6c07d400d802600140b5805a8017000400989248013104c21f4001801e385c00580090c52014c000400980160dfc00680bb00f6015400081c3001200540898291002e04ec018902f091e3d0c06380fd19d5005e005800d0176005408980b70012010c27d807b00aa00040e181d715262a6c25f81270cbe0de4382859a8013002c0218e170012005c54740159f66039c85780290001002e004807b00aa3d6c00a800b0023004408680d92159002e7ad807b00aa0364190800a802b3d6c00680bb00f6015400081c302ca080400880d9002a0254706824d004e0704780833b1df6016200ac1110192044a008c07b0641003e048800d83ce0002005c001012a01ec6b98ef700f2009474c40098316000600485c3001e000409d8645001a01ec7ad820100c6036403e804b008e002a007c00d001e026400780090b8604ec006807b1eb6018c06c811c801f034c004c01100f6014400480230a46003c000813b003606b44e089c513723d8c3f18dfd198e3d6c4db40118012003c015807b002242bc00a8f5b01b233ca008c009005605e40b7801100ea00cc66790af002b01ec031401182de002403d8019035a00347068092801f003c004802b215e0034004802b00ba01ec028806300d1003e006807702221ed40898009017e1924060800708520192006c009001a06b4066400d80120034099845709360652006c035001a04cc055807f008a3d6c09b848a801b00240d6815b0089002e21b803c8003045c0c58001001a3682000c005093e001403880011afa07bc008804719ce06d46534001800a36c40cd8dcf0ece00046aa807b01ee002c653810b008e3304376838900ce171469e85991c2a19641018153043a37543178d7e8017001403d81eb036a12840268ce6800b002c03d80051a02080c02a816f02f2339c02481eb001201ec6738d7d202e07ba006c1eb0406022a005c00501420034002c087001616c4017800518ea07546d0849d1bba1a0438d8dda800b002c2d8802f010e00d42d48c7503aa36846ee85850a7e152c23e8f570cda08dc05d8005084a125a005cc75010e00d46808dcf0016003c6738171027e00546d8803b1bba02142d0808d1a79021600a85d903d603fc04284b2807715d4370400b810e340404c8f37093a34f46ee82d500760344005871c8077021c04c849d1bba07ac79b8d3d1cea368401d818f1a0205f40b880d11afa050c38c878d052a39dc1668000810f03bc0438dc51b9e060463a408783d603540488334802b39d400a81eb20f9008624f8020809b013474c406181722602026c2fb009601240c780a300c203640f8804d01ca1c82042d08d03d901fe0d6800880fb027c03dc18f1f3e004c0f280bb03e5007e00f8f9f0026052c10d400d831e003410c83c70abd008e009802304060152011c07b0276004c0118055141a024401280ed145212d432f8f630fd21b8c7ad80df1dea2802011c07b0276071c0128f5b06ba2dcc59f80231ffd01ee0a4813b002628bc0e38b7880f305ec679406f8116013e0d68084807b07e4082803c802704d40a58013043e01e40834013844a00940a5812102ba059c70c8013091a013c2a282de802704e4009831a80d305e40954065806a125a02bc1cb038a26e2029c18b002d00c609d864a805705ac01586fb093e00bc24d8035005606b401882ed015604da018c0c1031e00d4029806100561bec0d6879b1e9a01bc0208031031a084c0fe8c5303f202d415480c48063015c03280310426074c629806880df109483c40698c1225d40788dca8063036401881030a71019602b879b075a0b0c17283bb084a01a403280d902060414062406584260dfc1af907a80a700ac0d6805280c300ac37d81ad0226014e24d87a5006a10b2015c14500c206b40cf82f70ee6011c0298055021e127c0dc8093030a02a4032804301fa1f24247813b094200aa032c19f00c5014e0cf849f00ca08447ad805280cb067c24f80610ee6024c02881850152018c02184a11eb600ae0a8802a80c73d6c19040619d1e051202ecc5d19f6075467b405b864203646be405386420364054403d81e600f2026c0890b42033a022c1331f4d010602280410306013483e805300ae328c0da8ce2809b013463881bb035a))) (q (q (ReplayFast.packedGroup 4 0x3e0048003066a00b400c400d8002000c03580bd00123e7c02a814d008201bc6d140098002000c035850d00160004001806b016a00344c3860d0a4600443fb86e51d0e002403383c70fea1b8c3a487f30dde006c02a800f003e29e434e80bb12da204400b85e10bb617544ab8369004226242288221030e005433b814701660db417582b712ed00860948155089a11dc2d98082802f002c000800300d602d400689870c1a148c00887f70dca3a1c00480670f9e1fcc26e841310223b347898639007e029c0cd856308ee1dbc72e83d7089e078a008c00b0002003405a8e090f5e0db47ac8976801f002c000800d130e000c03580b5001e020453c400f8016000400680251312261c05a860d06ce003c000800b000601ac05a8037017a005c6cb8e3f1b35003e000800d001e19f4008400f8016000405d818b01aa0034001801b00aa009410b836700d6262428289870a4602d430684131c761fcc3fa87f709ba0f1437186e5089600241e384ab0042083432d800f0d2d0086000800b000601ac28280b50c1a174c0f08f771d9a116c6f5401f80160004006800300d6007c05a401b8016006a00fc081130d0036006800b070e006e0c7821a801b04f4001c209000606b40c7818b1eb6071c0058001070e02bc05a8935125a4064687800c8007) (ReplayFast.packedGroup 3 0x2c02f400180020072002c00b0435000e0e2800b000200240028125000e269c001806b016a3ecc06e82af1eb62602003c0010016002400180a50169001608b818b0012084c0058001001a06b400180b5006e001400385c300160004001800900d602d46e385dd02fe26ac0078122800b00340d680050942002c00080b5006e170c0008009000637c400c867d0f920182006c001001600240018f9f00aa02d400680730b8600dc6f3400d8016000400480031f3e02d4003800d0022010402780a513550046000800b000601ac05a85dd004a26aa006c0010016000c00380091f3e015403580b508b200340bf8037011e)) (q (ReplayFast.packedGroup 1 0x12000c18f0002000c02a4001844a002400280090006004c0c78007006e00046a640098012062c0098009031600ac857400980063e7c1048054800f) (ReplayFast.packedGroup 0 0x10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24446 : (runProg 6 (evenMask 217) (s24446,get4 s24446 0) p24446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h40 h60 h63 h64 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s24446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R Z4994 u103 103),Z979,Z979⟩,⟨Z1859,(R Z6460 u88 88),Z1859,Z1859⟩,Z2782⟩,⟨⟨(R u65 Z130 65),(R (R Z4296 u20 20) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1227 u20 20),(R (R Z5377 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2178,Z6948,Z2178,Z2178⟩,(R u60 Z3054 60)⟩,⟨⟨(R u16 Z361 16),Z4608,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u60 Z1417 60),Z5549,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2332 45),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3451⟩,⟨⟨Z575,Z4847,Z575,Z575⟩,⟨(R u93 Z1590 93),Z5748,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2557 113),Z7715,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4024,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R Z5021 u103 103),Z1101,Z1101⟩,⟨(R Z1948 u40 40),Z6548,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2820⟩,⟨⟨(R Z192 u84 84),Z4378,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1328,Z5426,Z1328,Z1328⟩,⟨(R u107 Z2225 107),(R (R Z7010 u40 40) u104 104),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z455 u77 77),Z4715,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5600 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7543 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3506⟩,⟨⟨Z601,Z4874,Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5828 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7747 u40 40) u64 64) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4079,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1149,(R (R Z5317 u20 20) u84 84),Z1149,Z1149⟩,⟨(R Z1999 u40 40),Z6644,(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2868⟩,⟨⟨(R u14 Z267 14),Z4475,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1356,Z5466,Z1356,Z1356⟩,⟨(R u60 Z2259 60),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z508 u78 78),(R (R Z4785 u20 20) u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1493 93),Z5656,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3569⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R Z4945 u20 20) u84 84),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1761,Z6080,Z1761,Z1761⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7800 u40 40) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),(R (R Z5347 u20 20) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2152,(R (R Z6810 u40 40) u104 104),Z2152,Z2152⟩,(R u60 Z2959 60)⟩,⟨⟨Z319,Z4547,Z319,Z319⟩,⟨Z1395,Z5523,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R (R Z7266 u40 40) u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3323⟩,⟨⟨(R u107 Z548 107),Z4809,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1528 93),Z5710,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R Z7683 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4969,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z6360,Z1826,Z1826⟩,⟨Z2750,Z7819,Z2750,Z2750⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3994,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z985 u84 84),Z5002,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1866 u104 104),(R Z6480 u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2786⟩,⟨⟨(R Z164 u20 20),(R (R Z4308 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1281 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R Z6971 u88 88),Z2182,Z2182⟩,(R u60 Z3061 60)⟩,⟨⟨(R u16 Z370 16),(R Z4635 u103 103),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1425,Z5555,Z1425,Z1425⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7505 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3456⟩,⟨⟨Z579,Z4852,Z579,Z579⟩,⟨(R u16 Z1623 16),Z5769,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2577 49),Z7724,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4043,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,(R Z5029 u103 103),Z1111,Z1111⟩,⟨Z1960,(R (R Z6572 u40 40) u104 104),Z1960,Z1960⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨(R u65 Z221 65),Z4395,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1335,Z5436,Z1335,Z1335⟩,⟨(R u107 Z2235 107),Z7017,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z475,Z4737,Z475,Z475⟩,⟨(R u29 Z1470 29),Z5610,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2473,(R Z7565 u64 64),Z2473,Z2473⟩,Z3538⟩,⟨⟨Z611,Z4885,Z611,Z611⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R (R Z7771 u40 40) u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4087,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1160,(R (R Z5323 u20 20) u84 84),Z1160,Z1160⟩,⟨Z2003,Z6668,Z2003,Z2003⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z285,Z4516,Z285,Z285⟩,⟨Z1360,Z5474,Z1360,Z1360⟩,⟨(R u107 Z2269 107),(R Z7214 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3304⟩,⟨⟨(R Z533 u15 15),(R (R Z4790 u20 20) u84 84),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1500,(R Z5664 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2511 113),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4953,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1772,Z6180,Z1772,Z1772⟩,⟨(R u49 Z2682 49),(R (R Z7804 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4262 u20 20) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1204,(R (R (R Z5355 u20 20) u84 84) u103 103),Z1204,Z1204⟩,⟨Z2159,(R (R Z6840 u40 40) u104 104),Z2159,Z2159⟩,Z2990⟩,⟨⟨Z329,Z4563,Z329,Z329⟩,⟨Z1404,Z5530,Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z7280,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3339⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4817,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R u93 Z1535 93),(R Z5717 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2528 49),(R (R Z7689 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨(R Z907 u20 20),Z4974,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1833,Z6376,Z1833,Z1833⟩,⟨Z2762,Z7823,Z2762,Z2762⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4005,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u29 Z1044 29),Z5007,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z6504 u40 40) u104 104),Z1871,Z1871⟩,Z2797⟩,⟨⟨Z174,(R Z4340 u103 103),Z174,Z174⟩,⟨(R u93 Z1293 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,(R Z6978 u88 88),Z2186,Z2186⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4656,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1434 u20 20),(R Z5564 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2356 109),(R (R Z7531 u40 40) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩,⟨⟨(R u16 Z584 16),(R Z4860 u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5784,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7733 u40 40) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4062,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,Z5038,Z1140,Z1140⟩,⟨Z1970,(R (R Z6604 u40 40) u104 104),Z1970,Z1970⟩,Z2841⟩,⟨⟨(R u65 Z233 65),Z4422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1345,Z5445,Z1345,Z1345⟩,⟨(R (R u107 Z2240 107) u111 111),(R (R Z7087 u40 40) u104 104),(R (R u107 Z2240 107) u111 111),(R (R u107 Z2240 107) u111 111)⟩,Z3197⟩,⟨⟨Z489,Z4741,Z489,Z489⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5628 u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R Z7597 u40 40) u104 104),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3546⟩,⟨⟨(R Z616 u80 80),Z4899,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1736,Z6012,Z1736,Z1736⟩,⟨Z2628,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2628,Z2628⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1171,(R (R Z5331 u20 20) u84 84),Z1171,Z1171⟩,⟨(R u109 (R u107 Z2110 107) 109),(R Z6712 u64 64),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z294 u78 78),Z4526,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1370,Z5499,Z1370,Z1370⟩,⟨(R u107 Z2275 107),Z7241,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨(R (R Z537 u15 15) u43 43),(R (R Z4797 u20 20) u84 84),(R (R Z537 u15 15) u43 43),(R (R Z537 u15 15) u43 43)⟩,⟨(R u29 Z1504 29),Z5670,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3593⟩,⟨⟨(R u16 Z794 16),Z4957,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u107 Z1799 107),Z6224,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u113 Z2726 113),(R (R Z7808 u40 40) u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4274 u20 20) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1211,(R (R Z5364 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2164,(R (R Z6858 u40 40) u104 104),Z2164,Z2164⟩,(R Z2995 u124 124)⟩,⟨⟨(R u79 Z340 79),Z4583,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1408,Z5535,Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R Z7339 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3357⟩,⟨⟨Z567,Z4831,Z567,Z567⟩,⟨(R u29 Z1555 29),Z5723,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2549 113),Z7702,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3645⟩,⟨⟨(R Z932 u84 84),Z4980,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1840 u40 40),Z6396,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2772,(R Z7842 u64 64),Z2772,Z2772⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z5014,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z6524,Z1924,Z1924⟩,(R u63 Z2805 63)⟩,⟨⟨(R Z188 u84 84),Z4354,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1321,(R (R Z5410 u20 20) u84 84),Z1321,Z1321⟩,⟨(R u107 Z2218 107),(R Z7000 u64 64),(R u107 Z2218 107),(R u107 Z2218 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4667,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1451,Z5587,Z1451,Z1451⟩,⟨(R u109 Z2361 109),(R (R Z7539 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3500⟩,⟨⟨Z594,(R Z4868 u103 103),Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5798,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7743 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1145 u88 88),(R (R Z5313 u20 20) u84 84),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1974 u104 104),(R (R Z6620 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u14 Z256 14),Z4450,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1352,(R Z5456 u103 103),Z1352,Z1352⟩,⟨(R u60 Z2254 60),(R (R Z7117 u64 64) u88 88),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3207⟩,⟨⟨Z501,Z4746,Z501,Z501⟩,⟨(R u93 Z1488 93),Z5648,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),(R (R Z7608 u40 40) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3551⟩,⟨⟨(R u79 Z767 79),(R (R Z4941 u20 20) u84 84),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1756,(R Z6028 u64 64),Z1756,Z1756⟩,⟨(R Z2651 u20 20),Z7792,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4104,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1187,(R (R Z5338 u20 20) u84 84),Z1187,Z1187⟩,⟨Z2136,Z6757,Z2136,Z2136⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z298 u78 78),Z4536,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1383,(R Z5513 u103 103),Z1383,Z1383⟩,⟨Z2283,(R (R Z7257 u40 40) u104 104),Z2283,Z2283⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u79 Z543 79),Z4804,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5698,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2519 113),(R Z7668 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4962,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z6276,Z1818,Z1818⟩,⟨Z2744,(R (R (R Z7814 u40 40) u64 64) u104 104),Z2744,Z2744⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4282 u20 20) u84 84) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1221,(R (R Z5371 u20 20) u84 84),Z1221,Z1221⟩,⟨Z2174,(R Z6905 u88 88),Z2174,Z2174⟩,(R u63 (R u60 Z3000 60) 63)⟩,⟨⟨(R u16 Z355 16),Z4595,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1412,(R Z5543 u103 103),Z1412,Z1412⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z7370 u40 40) u104 104),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3417⟩,⟨⟨(R u16 Z571 16),Z4839,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5730 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2553 113),(R (R Z7709 u40 40) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩,⟨⟨(R Z957 u20 20),Z4987,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1852,(R (R Z6420 u40 40) u104 104),Z1852,Z1852⟩,Z2776,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3988 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z981,Z4997,Z981,Z981⟩,⟨Z1860,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1860,Z1860⟩,Z2783⟩,⟨⟨Z159,(R (R Z4298 u20 20) u84 84),Z159,Z159⟩,⟨Z1254,(R (R Z5380 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2179,(R (R Z6951 u40 40) u104 104),Z2179,Z2179⟩,(R u60 Z3055 60)⟩,⟨⟨(R u16 Z364 16),Z4615,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1419,(R Z5551 u103 103),Z1419,Z1419⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7493 u40 40) u104 104),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3452⟩,⟨⟨(R u16 Z576 16),Z4849,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5754,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2558 113),Z7716,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5022,Z1105,Z1105⟩,⟨Z1949,Z6560,Z1949,Z1949⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R Z193 u84 84),Z4379,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1329,Z5432,Z1329,Z1329⟩,⟨(R u107 Z2229 107),(R (R Z7011 u40 40) u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3158⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨(R (R Z1465 u84 84) u124 124),Z5603,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7544 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3528⟩,⟨⟨Z605,(R Z4876 u103 103),Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5830 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2612 113),Z7749,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1154,(R (R Z5318 u20 20) u84 84),Z1154,Z1154⟩,⟨(R Z2000 u40 40),Z6648,(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2871⟩,⟨⟨Z276,(R Z4483 u103 103),Z276,Z276⟩,⟨Z1357,Z5468,Z1357,Z1357⟩,⟨(R u60 Z2261 60),(R Z7169 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z509,(R (R Z4787 u20 20) u84 84),Z509,Z509⟩,⟨(R u93 Z1495 93),Z5658,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7638 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R Z4947 u20 20) u84 84),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1762,Z6084,Z1762,Z1762⟩,⟨(R (R Z2679 u84 84) u124 124),(R (R Z7801 u40 40) u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4254 u20 20) u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),(R (R Z5350 u20 20) u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2156,(R (R (R Z6821 u40 40) u88 88) u104 104),Z2156,Z2156⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z321 u15 15),Z4555,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1396,(R Z5524 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2299 45),(R (R Z7267 u40 40) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3333⟩,⟨⟨(R u79 Z550 79),Z4811,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1530 93),Z5712,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4970,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1827,Z6364,Z1827,Z1827⟩,⟨Z2753,Z7820,Z2753,Z2753⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4002,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z986 u84 84),Z5003,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1867 u104 104),(R Z6484 u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2787⟩,⟨⟨(R Z165 u20 20),Z4326,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1286 93),(R (R (R Z5390 u20 20) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z6972 u88 88),Z2183,Z2183⟩,(R u60 Z3062 60)⟩,⟨⟨Z380,(R Z4636 u103 103),Z380,Z380⟩,⟨(R u60 Z1426 60),Z5557,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2337 45),(R (R Z7514 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3469⟩,⟨⟨Z580,Z4854,Z580,Z580⟩,⟨(R Z1628 u64 64),Z5770,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2578 49),Z7727,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4044,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5031 u103 103),Z1114,Z1114⟩,⟨Z1967,Z6584,Z1967,Z1967⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u65 Z226 65),Z4402,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1336,Z5441,Z1336,Z1336⟩,⟨(R (R u107 Z2236 107) u111 111),Z7020,(R (R u107 Z2236 107) u111 111),(R (R u107 Z2236 107) u111 111)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u14 Z478 14),Z4738,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1473 29),Z5612,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2482 u104 104) u111 111),(R (R Z7577 u64 64) u88 88),(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,Z3540⟩,⟨⟨(R Z612 u80 80),Z4887,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1723,Z5988,Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R Z7772 u40 40) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4088,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,(R (R Z5328 u20 20) u84 84),Z1161,Z1161⟩,⟨Z2083,Z6676,Z2083,Z2083⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z286,Z4519,Z286,Z286⟩,⟨Z1362,Z5476,Z1362,Z1362⟩,⟨(R u107 Z2270 107),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3305⟩,⟨⟨(R (R Z534 u15 15) u43 43),(R (R (R Z4791 u20 20) u84 84) u103 103),(R (R Z534 u15 15) u43 43),(R (R Z534 u15 15) u43 43)⟩,⟨(R u29 Z1501 29),Z5665,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4954,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1788,Z6192,Z1788,Z1788⟩,⟨(R u113 Z2708 113),(R (R Z7805 u40 40) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4266 u20 20) u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,(R (R Z5358 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2160,(R (R Z6848 u40 40) u104 104),Z2160,Z2160⟩,Z2991⟩,⟨⟨(R u79 Z331 79),Z4572,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1405,Z5532,Z1405,Z1405⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z7287,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3341⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4824,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R Z1552 u78 78),Z5718,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2529 49),(R (R Z7697 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩,⟨⟨Z926,Z4975,Z926,Z926⟩,⟨Z1834,Z6384,Z1834,Z1834⟩,⟨Z2763,Z7827,Z2763,Z2763⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4006,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z5008,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z1873 45),Z6508,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u63 Z2802 63)⟩,⟨⟨Z178,Z4343,Z178,Z178⟩,⟨Z1304,(R (R Z5399 u20 20) u84 84),Z1304,Z1304⟩,⟨Z2187,(R (R Z6984 u40 40) u104 104),Z2187,Z2187⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4659,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1440,Z5570,Z1440,Z1440⟩,⟨(R u109 Z2357 109),Z7532,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3491⟩,⟨⟨Z585,Z4861,Z585,Z585⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5791 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2588 49),Z7739,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩⟩,⟨⟨⟨Z35,Z4064,Z35,Z35⟩,⟨(R Z1142 u88 88),Z5047,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1971 u104 104),(R (R Z6608 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2844⟩,⟨⟨(R u65 Z239 65),Z4426,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,Z5449,Z1347,Z1347⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7099 u40 40) u104 104),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3198⟩,⟨⟨Z495,Z4742,Z495,Z495⟩,⟨(R u93 Z1484 93),Z5634,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R Z7605 u40 40) u104 104),(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3547⟩,⟨⟨(R Z617 u80 80),(R (R Z4938 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1737,Z6016,Z1737,Z1737⟩,⟨(R u60 Z2633 60),Z7776,(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,(R (R (R Z5332 u20 20) u84 84) u103 103),Z1172,Z1172⟩,⟨(R u109 Z2116 109),(R (R Z6723 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z295 u78 78),Z4527,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,Z5501,Z1375,Z1375⟩,⟨(R u107 Z2277 107),Z7245,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R (R Z538 u15 15) u43 43),Z4799,(R (R Z538 u15 15) u43 43),(R (R Z538 u15 15) u43 43)⟩,⟨(R u29 Z1505 29),Z5675,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3594⟩,⟨⟨(R u16 Z797 16),(R Z4958 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u107 Z1800 107),(R Z6232 u64 64),(R u107 Z1800 107),(R u107 Z1800 107)⟩,⟨Z2734,(R (R Z7810 u40 40) u104 104),Z2734,Z2734⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4276 u20 20) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1215,(R (R Z5366 u20 20) u84 84),Z1215,Z1215⟩,⟨Z2165,(R (R Z6861 u40 40) u104 104),Z2165,Z2165⟩,(R Z2996 u124 124)⟩,⟨⟨(R u79 Z343 79),Z4584,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,Z5537,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R (R Z7345 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩,⟨⟨Z568,Z4834,Z568,Z568⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5725 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2550 113),(R (R Z7705 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3647⟩,⟨⟨(R Z933 u84 84),Z4981,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1846,(R Z6400 u64 64),Z1846,Z1846⟩,Z2773,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4018 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1091,Z5016,Z1091,Z1091⟩,⟨Z1943,Z6528,Z1943,Z1943⟩,(R u63 Z2807 63)⟩,⟨⟨Z189,Z4356,Z189,Z189⟩,⟨Z1322,(R (R Z5413 u20 20) u84 84),Z1322,Z1322⟩,⟨(R u107 Z2219 107),Z7003,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4668,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5593,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2363 109),(R (R Z7540 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3501⟩,⟨⟨Z595,Z4869,Z595,Z595⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5807,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7744 u40 40) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4074,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1146,(R (R Z5314 u20 20) u84 84),Z1146,Z1146⟩,⟨(R Z1976 u104 104),(R (R Z6624 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u14 Z261 14),Z4462,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1353,Z5457,Z1353,Z1353⟩,⟨(R u60 Z2256 60),(R (R Z7120 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3208⟩,⟨⟨Z505,Z4747,Z505,Z505⟩,⟨(R u93 Z1489 93),Z5653,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R (R Z7610 u40 40) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3563⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R Z4942 u20 20) u84 84),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1757,Z6048,Z1757,Z1757⟩,⟨Z2660,(R (R Z7797 u40 40) u104 104),Z2660,Z2660⟩,Z3795⟩⟩,⟨⟨⟨Z88,Z4107,Z88,Z88⟩,⟨Z1194,(R (R Z5341 u20 20) u84 84),Z1194,Z1194⟩,⟨Z2144,Z6768,Z2144,Z2144⟩,Z2946⟩,⟨⟨(R Z299 u78 78),Z4538,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1384,Z5517,Z1384,Z1384⟩,⟨Z2286,Z7259,Z2286,Z2286⟩,Z3318⟩,⟨⟨(R u79 Z544 79),(R Z4805 u103 103),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1509 29),Z5700,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),(R Z7669 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4964,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1820,Z6280,Z1820,Z1820⟩,⟨Z2746,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2746,Z2746⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4288 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1224 u20 20),(R (R Z5373 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2175,(R (R Z6909 u40 40) u104 104),Z2175,Z2175⟩,(R u60 Z3003 60)⟩,⟨⟨Z356,Z4596,Z356,Z356⟩,⟨Z1413,Z5544,Z1413,Z1413⟩,⟨Z2329,(R (R Z7371 u40 40) u104 104),Z2329,Z2329⟩,Z3422⟩,⟨⟨(R u16 Z572 16),Z4840,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1580 93),Z5733,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),(R (R Z7710 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩,⟨⟨(R Z959 u20 20),Z4991,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,Z6432,Z1853,Z1853⟩,Z2778,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3990,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4998,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1864,(R Z6468 u88 88),Z1864,Z1864⟩,Z2784⟩,⟨⟨(R Z162 u20 20),(R (R Z4300 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1255 29),(R (R Z5383 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,Z6952,Z2180,Z2180⟩,(R u60 Z3056 60)⟩,⟨⟨Z365,Z4616,Z365,Z365⟩,⟨(R u60 Z1420 60),Z5552,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2334 45),(R Z7501 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3454⟩,⟨⟨(R u16 Z577 16),Z4850,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5763 u103 103),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2575,Z7720,Z2575,Z2575⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1107,Z5025,Z1107,Z1107⟩,⟨Z1956,Z6564,Z1956,Z1956⟩,(R Z2835 u127 127)⟩,⟨⟨Z194,Z4384,Z194,Z194⟩,⟨Z1330,Z5434,Z1330,Z1330⟩,⟨(R u107 Z2230 107),(R (R Z7013 u40 40) u104 104),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u14 Z471 14),(R (R Z4735 u20 20) u84 84),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1468 29),Z5604,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2435,(R (R (R Z7545 u40 40) u64 64) u104 104),Z2435,Z2435⟩,Z3531⟩,⟨⟨Z606,(R Z4879 u103 103),Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2613 113),(R (R Z7769 u40 40) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1155,(R (R Z5320 u20 20) u84 84),Z1155,Z1155⟩,⟨(R Z2001 u40 40),Z6656,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2877⟩,⟨⟨Z277,Z4487,Z277,Z277⟩,⟨Z1358,Z5469,Z1358,Z1358⟩,⟨(R u60 Z2262 60),Z7177,(R u60 Z2262 60),(R u60 Z2262 60)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R Z511 u78 78),(R (R Z4788 u20 20) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1497 93),Z5659,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R Z7640 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z4950 u20 20) u84 84),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1763,Z6092,Z1763,Z1763⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (R Z7802 u40 40) u64 64) u104 104),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4256 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),(R (R Z5352 u20 20) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2157,(R (R Z6831 u40 40) u104 104),Z2157,Z2157⟩,Z2965⟩,⟨⟨Z323,(R Z4559 u103 103),Z323,Z323⟩,⟨Z1401,Z5525,Z1401,Z1401⟩,⟨(R u45 Z2302 45),(R (R Z7270 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3335⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4813,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u93 Z1531 93),Z5713,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩,⟨⟨Z883,(R Z4971 u103 103),Z883,Z883⟩,⟨Z1828,Z6368,Z1828,Z1828⟩,⟨Z2754,Z7821,Z2754,Z2754⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4003,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,(R Z5004 u103 103),Z988,Z988⟩,⟨(R Z1869 u104 104),Z6496,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u63 Z2795 63)⟩,⟨⟨(R Z166 u20 20),Z4332,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1287 93),(R (R (R Z5392 u20 20) u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,(R (R (R Z6974 u40 40) u88 88) u104 104),Z2184,Z2184⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4643 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u60 Z1429 60),(R Z5559 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7517,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3472⟩,⟨⟨(R u16 Z582 16),Z4855,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1639,Z5772,Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R Z7729 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4058 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1116,(R Z5032 u103 103),Z1116,Z1116⟩,⟨Z1968,Z6588,Z1968,Z1968⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R u65 Z227 65),Z4415,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1337,Z5443,Z1337,Z1337⟩,⟨(R (R u107 Z2237 107) u111 111),Z7028,(R (R u107 Z2237 107) u111 111),(R (R u107 Z2237 107) u111 111)⟩,Z3195⟩,⟨⟨Z483,Z4739,Z483,Z483⟩,⟨(R u29 Z1474 29),Z5615,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z7585,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3543⟩,⟨⟨(R Z613 u80 80),Z4894,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1734,(R (R Z6000 u40 40) u104 104),Z1734,Z1734⟩,⟨(R u113 Z2617 113),(R (R Z7773 u40 40) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4091 u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1167,(R (R Z5329 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u45 Z2089 45),Z6680,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z289,(R Z4522 u103 103),Z289,Z289⟩,⟨Z1368,Z5479,Z1368,Z1368⟩,⟨(R u107 Z2272 107),(R Z7234 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3306⟩,⟨⟨(R (R Z535 u15 15) u43 43),(R (R Z4792 u20 20) u84 84),(R (R Z535 u15 15) u43 43),(R (R Z535 u15 15) u43 43)⟩,⟨(R u29 Z1502 29),Z5667,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4955,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R Z1789 u43 43),(R (R Z6204 u40 40) u104 104),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u113 Z2713 113),(R (R Z7806 u40 40) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4270 u20 20) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1209,(R (R Z5359 u20 20) u84 84),Z1209,Z1209⟩,⟨Z2161,(R (R Z6856 u40 40) u104 104),Z2161,Z2161⟩,(R Z2993 u124 124)⟩,⟨⟨Z332,Z4575,Z332,Z332⟩,⟨Z1406,Z5533,Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z7291 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3351⟩,⟨⟨Z565,Z4827,Z565,Z565⟩,⟨Z1553,Z5720,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z7698,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩,⟨⟨Z928,Z4977,Z928,Z928⟩,⟨Z1838,Z6388,Z1838,Z1838⟩,⟨Z2764,Z7830,Z2764,Z2764⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z5010,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z6516,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2803⟩,⟨⟨Z180,Z4344,Z180,Z180⟩,⟨Z1307,(R (R Z5401 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2188,Z6987,Z2188,Z2188⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z406,Z4660,Z406,Z406⟩,⟨Z1442,Z5577,Z1442,Z1442⟩,⟨(R u109 Z2358 109),Z7533,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3495⟩,⟨⟨Z589,Z4863,Z589,Z589⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5792 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2589 49),(R (R Z7741 u40 40) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4066,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),Z5049,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z6612 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2847⟩,⟨⟨(R Z244 u77 77),Z4442,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1348,Z5454,Z1348,Z1348⟩,⟨Z2242,(R Z7106 u64 64),Z2242,Z2242⟩,Z3199⟩,⟨⟨Z499,(R Z4743 u103 103),Z499,Z499⟩,⟨(R u93 Z1485 93),Z5643,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),(R (R Z7606 u40 40) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3548⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R Z4939 u20 20) u84 84),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1749,Z6020,Z1749,Z1749⟩,⟨(R u60 Z2642 60),Z7779,(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4096,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R (R Z5335 u20 20) u84 84),Z1173,Z1173⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z6740 u40 40) u104 104),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R u113 Z2927 113)⟩,⟨⟨Z296,Z4528,Z296,Z296⟩,⟨Z1380,Z5510,Z1380,Z1380⟩,⟨Z2279,(R (R Z7249 u40 40) u104 104),Z2279,Z2279⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R u79 Z539 79),Z4801,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5676,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩,⟨⟨(R u16 (R Z802 u15 15) 16),Z4959,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u107 Z1811 107),Z6240,(R u107 Z1811 107),(R u107 Z1811 107)⟩,⟨Z2737,(R (R (R Z7811 u40 40) u64 64) u104 104),Z2737,Z2737⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4278 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1216,(R (R Z5368 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2166,(R (R (R Z6862 u40 40) u64 64) u104 104),Z2166,Z2166⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z349 u103 103),(R Z4591 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1410,Z5538,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z7346,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z569,Z4836,Z569,Z569⟩,⟨(R u29 Z1564 29),(R Z5727 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),(R (R Z7706 u40 40) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨Z934,Z4982,Z934,Z934⟩,⟨Z1847,Z6408,Z1847,Z1847⟩,Z2774,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4019 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,Z5017,Z1095,Z1095⟩,⟨(R Z1945 u40 40),(R (R Z6540 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2810⟩,⟨⟨(R Z190 u84 84),Z4364,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1323,Z5420,Z1323,Z1323⟩,⟨(R u107 Z2223 107),Z7007,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1462 u124 124),Z5594,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2381 u78 78),(R (R Z7541 u40 40) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3503⟩,⟨⟨Z599,Z4871,Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5809,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7745 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4075,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),(R (R Z5315 u20 20) u84 84),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1996,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1996,Z1996⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u14 Z262 14),Z4470,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1354,Z5459,Z1354,Z1354⟩,⟨Z2257,(R (R Z7145 u40 40) u104 104),Z2257,Z2257⟩,Z3209⟩,⟨⟨(R Z506 u78 78),Z4749,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1490 93),Z5654,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R Z4943 u20 20) u84 84),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨Z1759,(R Z6056 u88 88),Z1759,Z1759⟩,⟨(R Z2675 u124 124),(R (R Z7798 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4114,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5344 u20 20) u84 84) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2150,(R (R Z6771 u40 40) u104 104),Z2150,Z2150⟩,Z2952⟩,⟨⟨Z300,Z4539,Z300,Z300⟩,⟨Z1385,Z5521,Z1385,Z1385⟩,⟨(R Z2294 u124 124),Z7263,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3319⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4806,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5708,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2522,(R Z7678 u88 88),Z2522,Z2522⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4967,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1821,Z6352,Z1821,Z1821⟩,⟨Z2748,(R (R (R Z7817 u40 40) u64 64) u104 104),Z2748,Z2748⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4294 u20 20) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1225,(R (R (R Z5374 u20 20) u84 84) u103 103),Z1225,Z1225⟩,⟨Z2176,(R Z6916 u64 64),Z2176,Z2176⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u16 Z358 16),Z4604,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1414,Z5546,Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R (R Z7372 u40 40) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3427⟩,⟨⟨Z573,(R Z4841 u103 103),Z573,Z573⟩,⟨(R u93 Z1581 93),Z5743,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩,⟨⟨(R Z960 u20 20),Z4992,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1854,Z6440,Z1854,Z1854⟩,Z2780,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3992,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z984 u84 84),Z5000,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1865 u104 104),(R Z6476 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2785⟩,⟨⟨Z163,(R (R Z4306 u20 20) u84 84),Z163,Z163⟩,⟨(R u29 Z1267 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2181,(R Z6959 u88 88),Z2181,Z2181⟩,(R u60 Z3060 60)⟩,⟨⟨(R u16 Z367 16),(R Z4623 u103 103),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1423 60),Z5554,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2335 45),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3455⟩,⟨⟨(R u16 Z578 16),(R Z4851 u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1606,(R Z5764 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z7721,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4042,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1108,Z5027,Z1108,Z1108⟩,⟨Z1957,(R Z6568 u64 64),Z1957,Z1957⟩,(R Z2836 u103 103)⟩,⟨⟨(R u1 Z195 1),(R Z4391 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1332,(R Z5435 u103 103),Z1332,Z1332⟩,⟨(R u107 Z2231 107),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u14 Z472 14),Z4736,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1469 29),Z5606,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7547,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3536⟩,⟨⟨Z607,(R Z4881 u103 103),Z607,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5968,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z7770 u40 40) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4084,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R (R Z5322 u20 20) u84 84),Z1158,Z1158⟩,⟨(R Z2002 u40 40),Z6664,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R Z2887 u104 104)⟩,⟨⟨Z283,Z4507,Z283,Z283⟩,⟨Z1359,(R Z5473 u103 103),Z1359,Z1359⟩,⟨(R Z2264 u43 43),(R (R Z7207 u40 40) u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z512,(R (R Z4789 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5663,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4952,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1765,(R (R Z6140 u40 40) u104 104),Z1765,Z1765⟩,⟨Z2681,(R (R Z7803 u40 40) u104 104),Z2681,Z2681⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4258 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,(R (R Z5353 u20 20) u84 84),Z1203,Z1203⟩,⟨Z2158,Z6832,Z2158,Z2158⟩,Z2979⟩,⟨⟨(R u79 Z328 79),(R Z4560 u103 103),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1402,Z5527,Z1402,Z1402⟩,⟨(R u45 Z2303 45),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3337⟩,⟨⟨(R u79 Z555 79),Z4815,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1533 93),Z5715,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2527 49),Z7688,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3633⟩,⟨⟨(R Z906 u20 20),Z4972,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1832,(R (R Z6372 u40 40) u104 104),Z1832,Z1832⟩,⟨Z2757,(R Z7822 u64 64),Z2757,Z2757⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4004,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1042,Z5005,Z1042,Z1042⟩,⟨(R Z1870 u104 104),Z6500,(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u63 Z2796 63)⟩,⟨⟨(R Z167 u20 20),Z4336,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1292 93),(R (R (R Z5393 u20 20) u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,(R Z6975 u88 88),Z2185,Z2185⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4644 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1432 60),(R Z5561 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7523 u40 40) u104 104),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3488⟩,⟨⟨(R u16 Z583 16),Z4857,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1645,Z5781,Z1645,Z1645⟩,⟨(R u49 Z2586 49),Z7730,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4060 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1119,(R Z5034 u103 103),Z1119,Z1119⟩,⟨Z1969,(R Z6600 u64 64),Z1969,Z1969⟩,Z2840⟩,⟨⟨(R u65 Z232 65),Z4416,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1344,Z5444,Z1344,Z1344⟩,⟨(R (R u107 Z2238 107) u111 111),(R Z7030 u64 64),(R (R u107 Z2238 107) u111 111),(R (R u107 Z2238 107) u111 111)⟩,Z3196⟩,⟨⟨Z488,Z4740,Z488,Z488⟩,⟨(R u29 Z1477 29),Z5621,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7589 u40 40) u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3545⟩,⟨⟨(R Z614 u80 80),Z4896,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1735,Z6004,Z1735,Z1735⟩,⟨Z2626,(R (R Z7774 u40 40) u104 104),Z2626,Z2626⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1170,(R (R Z5330 u20 20) u84 84),Z1170,Z1170⟩,⟨(R u45 Z2090 45),Z6704,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z292,(R Z4523 u103 103),Z292,Z292⟩,⟨Z1369,(R Z5483 u103 103),Z1369,Z1369⟩,⟨(R u107 Z2273 107),(R (R Z7240 u40 40) u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3310⟩,⟨⟨(R Z536 u43 43),(R (R Z4794 u20 20) u84 84),(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5668,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2514 113),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4956,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1791 u43 43),Z6212,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u113 Z2720 113),(R (R (R Z7807 u40 40) u64 64) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4273 u20 20) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1210,(R (R Z5363 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2162,(R (R Z6857 u40 40) u104 104),Z2162,Z2162⟩,(R Z2994 u124 124)⟩,⟨⟨(R u79 Z334 79),Z4576,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1407,(R Z5534 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2315 109),(R (R Z7312 u40 40) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3352⟩,⟨⟨(R u16 Z566 16),Z4829,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1554 29),Z5721,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2532 49),Z7699,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3644⟩,⟨⟨(R Z930 u84 84),Z4979,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1839 u40 40),Z6392,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2769,Z7840,Z2769,Z2769⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z5013 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z6520,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 Z2804 63)⟩,⟨⟨Z185,Z4352,Z185,Z185⟩,⟨Z1315,(R (R Z5408 u20 20) u84 84),Z1315,Z1315⟩,⟨(R u107 Z2217 107),(R (R Z6993 u40 40) u104 104),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4666,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1445,Z5579,Z1445,Z1445⟩,⟨(R u109 Z2360 109),Z7536,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3498⟩,⟨⟨Z593,Z4866,Z593,Z593⟩,⟨(R (R Z1658 u80 80) u88 88),Z5797,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z7742 u40 40) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4068,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1144 u88 88),Z5052,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1973 u104 104),(R (R Z6616 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2853⟩,⟨⟨Z247,Z4444,Z247,Z247⟩,⟨Z1349,Z5455,Z1349,Z1349⟩,⟨Z2253,(R (R (R Z7110 u40 40) u88 88) u104 104),Z2253,Z2253⟩,Z3206⟩,⟨⟨Z500,Z4744,Z500,Z500⟩,⟨(R u93 Z1486 93),Z5645,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),(R (R Z7607 u40 40) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3550⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z4940 u20 20) u84 84),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1753,Z6024,Z1753,Z1753⟩,⟨(R u60 Z2645 60),Z7784,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1186,(R (R Z5336 u20 20) u84 84),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2122 107) 109),Z6753,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z297 u78 78),Z4534,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1382,Z5512,Z1382,Z1382⟩,⟨Z2281,(R Z7256 u64 64),Z2281,Z2281⟩,(R Z3314 u127 127)⟩,⟨⟨(R u107 Z542 107),Z4802,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1507 29),(R Z5682 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R Z7667 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3596⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4961,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1814 u103 103),(R (R Z6264 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2742,(R (R Z7813 u40 40) u104 104),Z2742,Z2742⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4280 u20 20) u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1217,(R (R Z5369 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2170,(R (R Z6893 u40 40) u104 104),Z2170,Z2170⟩,Z2999⟩,⟨⟨Z353,(R Z4592 u103 103),Z353,Z353⟩,⟨Z1411,Z5540,Z1411,Z1411⟩,⟨(R u109 Z2325 109),(R (R Z7354 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3413⟩,⟨⟨(R u16 Z570 16),Z4838,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5728 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2552 113),(R (R Z7707 u40 40) u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨Z936,Z4986,Z936,Z936⟩,⟨Z1848,Z6416,Z1848,Z1848⟩,Z2775,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4023,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z5019,Z1098,Z1098⟩,⟨(R Z1946 u40 40),Z6544,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2817⟩,⟨⟨(R Z191 u84 84),Z4375,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1327,Z5422,Z1327,Z1327⟩,⟨(R u107 Z2224 107),(R (R Z7009 u40 40) u104 104),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z447 65),Z4714,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5598,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2384 45),(R (R Z7542 u40 40) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3505⟩,⟨⟨Z600,Z4872,Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5812,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7746 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4078,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,(R (R Z5316 u20 20) u84 84),Z1148,Z1148⟩,⟨(R Z1998 u40 40),Z6636,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2867⟩,⟨⟨Z263,Z4471,Z263,Z263⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨(R u60 Z2258 60),(R (R Z7150 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R Z507 u78 78),(R (R Z4784 u20 20) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1492 93),(R Z5655 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2506 113),(R Z7629 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R Z4944 u20 20) u84 84) u103 103),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1760,(R (R Z6072 u40 40) u104 104),Z1760,Z1760⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7799 u40 40) u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4115,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),(R (R Z5345 u20 20) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2151,(R (R Z6798 u40 40) u104 104),Z2151,Z2151⟩,(R u60 Z2958 60)⟩,⟨⟨Z310,Z4546,Z310,Z310⟩,⟨Z1394,Z5522,Z1394,Z1394⟩,⟨(R u45 Z2297 45),(R (R Z7265 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3320⟩,⟨⟨(R u107 Z547 107),Z4808,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1527 93),(R Z5709 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z7681 u64 64) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4968,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1822,(R Z6356 u88 88),Z1822,Z1822⟩,⟨Z2749,Z7818,Z2749,Z2749⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4295 u20 20) u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1226 u20 20),(R (R Z5375 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2177,(R Z6920 u88 88),Z2177,Z2177⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z359,Z4607,Z359,Z359⟩,⟨Z1416,Z5547,Z1416,Z1416⟩,⟨(R u45 Z2331 45),(R (R Z7375 u40 40) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3434⟩,⟨⟨Z574,Z4845,Z574,Z574⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5745,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2556 113),Z7712,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3671⟩,⟨⟨Z962,Z4993,Z962,Z962⟩,⟨Z1858,(R Z6452 u88 88),Z1858,Z1858⟩,Z2781,Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24446 ok24446)
