import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s38024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 936830092259754004) (lf 57349)) (node (lf 1269907) (lf 963886874261880867) (lf 1153051262549065832) (lf 1269907)) (node (lf 12685058205) (lf 105557411676200) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 882795697320525860) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40134926016521) (lf 734172510832263184) (lf 13960085584) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 8264952072126085890064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 1008905279020384308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906668716) (lf 1130534361507938372) (lf 15906668716) (lf 15906668716))) (node (node (lf 11745239183) (lf 89620801191966) (lf 1153012775078117412) (lf 11745239183)) (node (lf 131403519221927) (lf 116558433779736) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 882790748243132424) (lf 1744981) (lf 1744981)) (node (lf 2056435) (lf 9127526408) (lf 2056435) (lf 2056435))) (node (node (lf 99516339626117) (lf 963865988708352046) (lf 17181311046) (lf 99516339626117)) (node (lf 65424633258023) (lf 8265105201110486532124) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827019) (lf 137998642118676) (lf 1827019) (lf 1827019)) (node (lf 3178789) (lf 90169349013516) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3473761) (lf 828759098526203926) (lf 1597579)) (node (lf 10551816850382935736334) (lf 8264825971336519286800) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819226783) (lf 783720896786710572) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803498022609030) (lf 1008913528579162128) (lf 135252279214136) (lf 900803498022609030)) (node (lf 1400875) (lf 6420169582758764707864) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 954868679756480566) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317522337872) (lf 127553751547992) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1225023080250834952) (lf 954849988058832926) (lf 8707908128071660404772) (lf 1225023080250834952)) (node (lf 106114751766673) (lf 774704900767809564) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098999269653364884) (lf 140754333794312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 6789149491433807593480) (lf 3195139) (lf 3195139))) (node (node (lf 47830836371475) (lf 1008905283517022260) (lf 140753998577782) (lf 47830836371475)) (node (lf 35737953542185) (lf 8264916051025648255006) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305045) (lf 828747553654112278) (lf 15101305045) (lf 15101305045)) (node (lf 3359023) (lf 1044931879969292300) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000343173) (lf 3408241) (lf 1153035863883120662) (lf 10000343173)) (node (lf 417827) (lf 711647909585862672) (lf 417827) (lf 417827)) (node (lf 869299194305118384) (lf 109962706092076) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 138001864065092) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888517) (lf 954852741401444376) (lf 2097222) (lf 24740957888517)) (node (lf 11068532865973856059404) (lf 10200875032) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1486246156182241290) (lf 116561118134336) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16443662549) (lf 1130537662727225452) (lf 16443662549) (lf 16443662549))) (node (node (lf 936845489248239752) (lf 1597480) (lf 1153022670817132582) (lf 936845489248239752)) (node (lf 64324987412517) (lf 7895981168451274506268) (lf 64324987412517) (lf 64324987412517)) (node (lf 122060220809366) (lf 1107970729880502284) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260681) (lf 140749300629512) (lf 3260681) (lf 3260681))) (node (node (lf 963853893275631750) (lf 900825483422752832) (lf 8560226106682844512324) (lf 963853893275631750)) (node (lf 11584834534455200006170) (lf 10603642910) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1826975) (lf 16845668388) (lf 1826975) (lf 1826975)) (node (lf 3359035) (lf 129751902421006) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 135250937036836) (lf 2617368583)) (node (lf 1026915284114751620) (lf 774698304369164304) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953868501719538221060) (lf 1008901980485500974) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742763) (lf 138001058037816) (lf 7315742763) (lf 7315742763))) (node (node (lf 17043571204107) (lf 89620667088924) (lf 135255768875116) (lf 17043571204107)) (node (lf 8707709976289488486540) (lf 7379508360984463310872) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416017) (lf 698134917183275016) (lf 5436416017) (lf 5436416017)) (node (lf 135805928259798) (lf 666607517547266056) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29139004465157) (lf 954857684640038947) (lf 1062950678941237304) (lf 29139004465157)) (node (lf 103916265447573) (lf 954848888547098652) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438565912) (lf 698140415546802196) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3277077) (lf 140746615734280) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028832560988168) (lf 954873085252239432) (lf 140753058463814) (lf 10330573028832560988168)) (node (lf 9224227824150015983770) (lf 7896161313535881281566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 16846225512) (lf 942183) (lf 942183)) (node (lf 3293509) (lf 101165002326036) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 101165136543766) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 1008923977362178134) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592311) (lf 123151745204264) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 90170356072484) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869319544422404) (lf 774698303698001936) (lf 15973351534) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 1008885487811084304) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 1130538759554515012) (lf 7449927727) (lf 7449927727))) (node (node (lf 96217938911367) (lf 810737553727979550) (lf 1098975077108449316) (lf 96217938911367)) (node (lf 131403384971431) (lf 8265096191712208519192) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 85221278679048) (lf 64327403610133) (lf 64327403610133)) (node (lf 208914994659388) (lf 135249057988616) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 6641530511650192507012) (lf 98966985687092) (lf 1071971072335528016) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 86865042800670) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403)) (node (lf 3326245) (lf 107761535320076) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1071953478404653078) (lf 1089541)) (node (lf 86441664369572064459407374) (lf 6420169578360718196752) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702584) (lf 98967589650476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 91269867700262) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 878297595049787416) (lf 13154058308) (lf 5033287691)) (node (lf 11745468587) (lf 7379400274593406222360) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 954873077803057206) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577896691) (lf 138004682096728) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015049) (lf 1008895937332641822) (lf 936845490657034278) (lf 97316511015049)) (node (lf 105564995960976) (lf 864776894657396764) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426915254343) (lf 96767426265100) (lf 65426915254343) (lf 65426915254343)) (node (lf 3285391) (lf 8560036922513145774088) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 109964249595958) (lf 936849883469054008) (lf 84023517438318590189256710)) (node (lf 11511025036863824265240) (lf 95668115193886) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826911) (lf 137998776188950) (lf 1826911) (lf 1826911)) (node (lf 3375413) (lf 1153049057351761932) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3195253) (lf 9003074039953478221846) (lf 11074117765)) (node (lf 1466531) (lf 7822131135164449013776) (lf 1466531) (lf 1466531)) (node (lf 1153027620231119024) (lf 123156845821996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 11812429912) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 963877532842246168) (lf 130855843250256) (lf 95118293049483)) (node (lf 130303739125901) (lf 6641602569237720039448) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027415695) (lf 8265096213702441074752) (lf 14027415695) (lf 14027415695)) (node (lf 16443547829) (lf 1130538762373087342) (lf 16443547829) (lf 16443547829))) (node (node (lf 10134659219) (lf 123151745089571) (lf 140748629000230) (lf 10134659219)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108007568553951382) (lf 738675560569667598) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 8560117987306438590472) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 12885450816) (lf 1107993268392230980) (lf 13745439023113)) (node (lf 1548443) (lf 7379562407478526738462) (lf 1548443) (lf 1548443)) (node (lf 1585320401457348696) (lf 2056368) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522875) (lf 936845489046421518) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 11140644902) (lf 4765048839)) (node (lf 56628003282983) (lf 7822194185559232315408) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377215173) (lf 8265006131814288850990) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943819) (lf 1071957876786708536) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603750407) (lf 900827138327379996) (lf 17181818990) (lf 25840603750407)) (node (lf 25841409253391) (lf 900803493190090776) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206673) (lf 1130484879457419272) (lf 15101206673) (lf 15101206673)) (node (lf 17249001705) (lf 6789077433839769534472) (lf 17249001705) (lf 17249001705))) (node (node (lf 86321931657363) (lf 1008900885470511148) (lf 107763951255620) (lf 86321931657363)) (node (lf 134702591025301) (lf 7822284264148849655836) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 738675560972320788) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 1044909887320686600) (lf 3375389) (lf 3375389))) (node (node (lf 101715094446217) (lf 14227767331) (lf 1044949469739286608) (lf 101715094446217)) (node (lf 4362575901) (lf 1008900880973791272) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 16846274670) (lf 1990885) (lf 1990885)) (node (lf 3227975) (lf 9932832788) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 129752439291926) (lf 1335429)) (node (lf 121506572181645) (lf 6420151563962208682000) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228309039) (lf 954873077803057192) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 9663963152) (lf 107764488110136) (lf 84122371432581)) (node (lf 57727112241161) (lf 109960827043856) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 8265042163909842763828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911023) (lf 127553751547974) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 107212987351070) (lf 8560118002699601379364) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 6641539521041959993372) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726248130400632852) (lf 1130533257969762312) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 210014640652350) (lf 6789140484234552836104) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7822230220957683957892) (lf 900818892459933748) (lf 17181311064) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 954849988058611742) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9224371956932425629850) (lf 1130538756333289492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326247) (lf 127552744914956) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 828744800714293270) (lf 4630585349)) (node (lf 855771350710796430) (lf 7379400270195359711248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223011896) (lf 864785690750533676) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 864780748853870616) (lf 134153572876356) (lf 11476787339)) (node (lf 15772016811) (lf 8264843990133075312664) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 15033172022) (lf 114912455598217) (lf 114912455598217)) (node (lf 16309182643) (lf 17181925464) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697043081) (lf 107214061027368) (lf 1098975077242667046) (lf 114908697043081)) (node (lf 92487031301390908245950482) (lf 963856087935942684) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65427317907479) (lf 137998105100300) (lf 65427317907479) (lf 65427317907479)) (node (lf 3350935) (lf 828759097586679816) (lf 3350935) (lf 3350935))) (node (node (lf 87421443301511) (lf 116553870237750) (lf 140749837107256) (lf 87421443301511)) (node (lf 12416622745) (lf 7084360459103108497438) (lf 12416622745) (lf 12416622745)) (node (lf 778327) (lf 1130531059885998102) (lf 778327) (lf 778327)) (node (lf 3522869) (lf 792716007318929422) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3211639) (lf 101166076067876) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 810727101253877776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 810743594062610478) (lf 581699) (lf 581699)) (node (lf 7047274569) (lf 138004682637422) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293049477) (lf 878288799225069596) (lf 15838576728) (lf 95118293049477)) (node (lf 103915728511117) (lf 7822194189957278826520) (lf 103915728511117) (lf 103915728511117)) (node (lf 122059750981774) (lf 123158724870216) (lf 122059750981774) (lf 122059750981774)) (node (lf 7986896983) (lf 76974940848136) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161207443) (lf 810742494416699427) (lf 8707908129171172032550) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 882790748645785614) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244303) (lf 7674728314962298044424) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 954870336271843392) (lf 114355115524166) (lf 48929945346057)) (node (lf 1564827) (lf 8265006123018195828766) (lf 1564827) (lf 1564827)) (node (lf 141302345490641) (lf 16845930564) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 1153049057485979662) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 129753513033766) (lf 10134610055)) (node (lf 88858040197222780681601030) (lf 7379481334988652527632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 954873085387358340) (lf 116559910174766) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893029) (lf 140754334187576) (lf 893029) (lf 893029))) (node (node (lf 87420906365067) (lf 954852741669879836) (lf 792724804888477732) (lf 87420906365067)) (node (lf 11142328842320922066958) (lf 1008889885857595416) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5839167571) (lf 16845438984) (lf 5839167571) (lf 5839167571)) (node (lf 17248985273) (lf 1153003977105915912) (lf 17248985273) (lf 17248985273))) (node (node (lf 117108525670547) (lf 95668450803758) (lf 1062957276011003972) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 7822320292945868685340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 679963) (lf 96767426330644) (lf 679963) (lf 679963)) (node (lf 3490077) (lf 8707908112678497615880) (lf 3490077) (lf 3490077))) (node (node (lf 828746454143238280) (lf 14362001443) (lf 1153051260938453072) (lf 828746454143238280)) (node (lf 499765) (lf 11677319208) (lf 499765) (lf 499765)) (node (lf 1990887) (lf 16846340214) (lf 1990887) (lf 1990887)) (node (lf 3375433) (lf 17181081620) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335431) (lf 3539291) (lf 792724803948953622) (lf 1335431)) (node (lf 990895282651873420) (lf 7379382255796850196496) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 14362001448) (lf 516143) (lf 516143)) (node (lf 15906709733) (lf 140754334023716) (lf 15906709733) (lf 15906709733))) (node (node (lf 684626317392527492) (lf 954870333050617872) (lf 127555697705016) (lf 684626317392527492)) (node (lf 57728185999369) (lf 117657408552976) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852101) (lf 7896161325630509187124) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449944145) (lf 138004682096710) (lf 7449944145) (lf 7449944145))) (node (node (lf 44531361898505) (lf 900806791725080606) (lf 1153029267752779812) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 86871887822876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 1130537656016338952) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248821441) (lf 8707601867903835865096) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 13087703092) (lf 140753327489132) (lf 30238650343447)) (node (lf 31339772813337) (lf 774706000950558750) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 738675561106538518) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 792723703766220812) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3260777) (lf 1153029266813255702) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 711647908646338576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171377) (lf 105564659515436) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 1130538757541249062) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 10200834072) (lf 720966) (lf 15944059559947)) (node (lf 59926403915789) (lf 86871619387416) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362699776136) (lf 109964048269376) (lf 114362699776136) (lf 114362699776136)) (node (lf 7852679221) (lf 1108013062084804712) (lf 7852679221) (lf 7852679221))) (node (node (lf 936828446616682632) (lf 105564055535656) (lf 828753596807315494) (lf 936828446616682632)) (node (lf 1089970077883973778) (lf 774704901438930972) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 103367511432038939215151126) (lf 1130531059214909452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 96766150770696) (lf 3514795) (lf 3514795))) (node (node (lf 118208171532423) (lf 123151745204259) (lf 1153055657374416952) (lf 118208171532423)) (node (lf 499755) (lf 7896017198347805163550) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 1130537656955863062) (lf 1843423) (lf 1843423)) (node (lf 3178809) (lf 101164599672846) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1543577607) (lf 3342711) (lf 127554355527716) (lf 1543577607)) (node (lf 125906229502117) (lf 954842291477217296) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 900815587817996334) (lf 1663171) (lf 1663171)) (node (lf 15638241481) (lf 882806692436803640) (lf 15638241481) (lf 15638241481))) (node (node (lf 774704907479523466) (lf 878296495806578716) (lf 2097240) (lf 774704907479523466)) (node (lf 130304812884109) (lf 7379481339386699038744) (lf 130304812884109) (lf 130304812884109)) (node (lf 130856783528078) (lf 123159530176596) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986667575) (lf 792711608869699592) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190509587) (lf 11543085091) (lf 1153055656166457382) (lf 46731190509587)) (node (lf 101716973740181) (lf 7896017197248293535772) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332377) (lf 1044920335231418382) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490065) (lf 936823494653034504) (lf 3490065) (lf 3490065))) (node (node (lf 48932092846101) (lf 13423370312) (lf 129749620555846) (lf 48932092846101)) (node (lf 2056371) (lf 8265042151815214858270) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942032) (lf 16846028880) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3547567) (lf 675621313871790100) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 3506559) (lf 17181229094) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 810727101388193808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504451858498) (lf 8265096203806836424750) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 130307833233580) (lf 138001863344196) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96216999387271) (lf 963859940924637212) (lf 747687704002871332) (lf 96216999387271)) (node (lf 97318524510351) (lf 7896071238244798824472) (lf 97318524510351) (lf 97318524510351)) (node (lf 16309215443) (lf 1130494775062216712) (lf 16309215443) (lf 16309215443)) (node (lf 140753999134904) (lf 101164197019656) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108525703317) (lf 11678277678) (lf 127555160834118) (lf 117108525703317)) (node (lf 65424767508531) (lf 117658213859356) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 3440927) (lf 78074720927756) (lf 3440927) (lf 3440927))) (node (node (lf 237595) (lf 15033172003) (lf 1099008059235991640) (lf 237595)) (node (lf 12953559221) (lf 900818886352863272) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 1130494776941264932) (lf 1925315) (lf 1925315)) (node (lf 3375445) (lf 140749300727828) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155655) (lf 3359063) (lf 9002947938064399990804) (lf 155655)) (node (lf 1269899) (lf 963886874261880899) (lf 1153055660864077932) (lf 1269899)) (node (lf 12684992669) (lf 109955995058216) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069))) (node (node (lf 40134926082057) (lf 878287698908119056) (lf 1441880) (lf 40134926082057)) (node (lf 126455045701766) (lf 864770297587744784) (lf 126455045701766) (lf 126455045701766)) (node (lf 1646665) (lf 105565196386356) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1098986071620747332) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 828759099465728036) (lf 96217938911371)) (node (lf 105015240155279) (lf 117657945423896) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327135158293) (lf 1130511267736879112) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056427) (lf 127552476479496) (lf 2056427) (lf 2056427))) (node (node (lf 117108525670533) (lf 963877534318641198) (lf 114361021169744) (lf 117108525670533)) (node (lf 65424633258007) (lf 774706000279437342) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 1044920335634071572) (lf 2056415) (lf 2056415)) (node (lf 3195173) (lf 91268860657676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3490145) (lf 96767090147350) (lf 1335443)) (node (lf 10551960965571011592206) (lf 5829873768000938803216) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935485086) (lf 95669054717996) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933))) (node (node (lf 900803498022609028) (lf 734172511369134104) (lf 17181376568) (lf 900803498022609028)) (node (lf 3154485291) (lf 6641530511643681980440) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 963875879145439286) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317388120144) (lf 138004279394392) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 79724190736521) (lf 963857187447529502) (lf 1153049058962374692) (lf 79724190736521)) (node (lf 105564995961004) (lf 783712100156768284) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098995421161226388) (lf 698139315498287116) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3219847) (lf 7231871349203642138632) (lf 3219847) (lf 3219847))) (node (node (lf 30238650327047) (lf 1008913530995081268) (lf 1153029269094957112) (lf 30238650327047)) (node (lf 35737953542169) (lf 6641611579735509680158) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101304989) (lf 1130504671606538262) (lf 15101304989) (lf 15101304989)) (node (lf 3408175) (lf 1062946278478807052) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11074084997) (lf 3457393) (lf 1062931982679998486) (lf 11074084997)) (node (lf 1351843) (lf 7084261372214724771856) (lf 1351843) (lf 1351843)) (node (lf 9445602264933595545776) (lf 8265042159511796252716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 11812429894) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652990688889487364) (lf 954846689523949592) (lf 13959364688) (lf 9887652990688889487364)) (node (lf 11068532865973856010252) (lf 954846689523728408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1925323) (lf 117660629778496) (lf 1925323) (lf 1925323)) (node (lf 16443662517) (lf 140754334613612) (lf 16443662517) (lf 16443662517))) (node (node (lf 1204243) (lf 116559171977256) (lf 1153029267886997542) (lf 1204243)) (node (lf 64324987412501) (lf 8264916049926136627228) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 698139315632504846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 7231952413996934955016) (lf 3293449) (lf 3293449))) (node (node (lf 963857191877664902) (lf 900827140743299136) (lf 8707800059272789360708) (lf 963857191877664902)) (node (lf 1564861) (lf 954849988058726430) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 11141341222) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 135249460641806) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 17181212708) (lf 4764852231)) (node (lf 1026919682161262724) (lf 7084324422609508073488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940559313576148996) (lf 105564793733166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 1044936279022436408) (lf 16040960235) (lf 16040960235))) (node (node (lf 17043571204103) (lf 107212853133340) (lf 17181802604) (lf 17043571204103)) (node (lf 8707709974640019669132) (lf 98966247473176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510223377) (lf 698136016694919176) (lf 6510223377) (lf 6510223377)) (node (lf 17249001717) (lf 1153002877594271752) (lf 17249001717) (lf 17249001717))) (node (node (lf 46731190509573) (lf 954857689941966892) (lf 1098979475960266808) (lf 46731190509573)) (node (lf 134702859493557) (lf 963856087936057372) (lf 134702859493557) (lf 134702859493557)) (node (lf 12691760790363645214744) (lf 1130485979774369812) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3277079) (lf 936823495189987336) (lf 3277079) (lf 3277079))) (node (node (lf 84122774184073) (lf 963880277192015907) (lf 140753326932038) (lf 84122774184073)) (node (lf 1548349) (lf 8265096195010743402526) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 15838961772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342661) (lf 107762072190996) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 10066903062) (lf 1106053)) (node (lf 10478164998020038606868) (lf 5756068777307456864272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592303) (lf 12885426216) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 137999715860516) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432583) (lf 810737552788455440) (lf 16376004724) (lf 84122371432583)) (node (lf 57727112241189) (lf 105562780467216) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 109963242962996) (lf 40136939708425) (lf 40136939708425)) (node (lf 909359) (lf 140754334285892) (lf 909359) (lf 909359))) (node (node (lf 10671480967) (lf 810734798842003486) (lf 140749300858916) (lf 10671480967)) (node (lf 131404458746023) (lf 8265105198911463276568) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135043605) (lf 137997836812296) (lf 64327135043605) (lf 64327135043605)) (node (lf 208914457788476) (lf 17180983304) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 7822122132367603810436) (lf 107214463746100) (lf 127555160834136) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 864777994169024542) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1098963531162615828) (lf 1728667) (lf 1728667)) (node (lf 3162407) (lf 9395814412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1107982275423682582) (lf 872488965)) (node (lf 105014031999119) (lf 6641530507245635469328) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 7822230229749414133804) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 137999850078246) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 810737553325326360) (lf 127556503011396) (lf 9597722763)) (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 1008916274136809526) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443662547) (lf 134150821412952) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 94568939094056) (lf 96768164036646) (lf 114908697059465)) (node (lf 105564995944592) (lf 900805692213231644) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 138000521592844) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 8707610875103090622472) (lf 3293443) (lf 3293443))) (node (node (lf 84023517546404981246148614) (lf 548918) (lf 9002947957855609290808) (lf 84023517546404981246148614)) (node (lf 11511056563710483300376) (lf 7822203200455068467230) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6510338135) (lf 85222218203158) (lf 6510338135) (lf 6510338135)) (node (lf 3424565) (lf 1153051256375050252) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3277173) (lf 1153051257046138902) (lf 13221601413)) (node (lf 1351717) (lf 8264852992934283558928) (lf 1351717) (lf 1351717)) (node (lf 1153027620096901296) (lf 7896161321232462676012) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781927) (lf 16845766744) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720901) (lf 1008889885857439768) (lf 135253889826896) (lf 86321394720901)) (node (lf 103915728511141) (lf 774702702415675416) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730767) (lf 8265105220901695832128) (lf 16040730767) (lf 16040730767)) (node (lf 16443416757) (lf 140754334629998) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 123158389325864) (lf 1153035864956862502) (lf 12013707411)) (node (lf 64324987297813) (lf 7822203199355556839452) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348821) (lf 1130493675953225742) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 8707691939896383438856) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301653) (lf 13087801408) (lf 140750642413636) (lf 31337759301653)) (node (lf 2056381) (lf 105563719991326) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348688) (lf 12349300792) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3350935) (lf 1044931880103510030) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 114360350015526) (lf 9597689991)) (node (lf 30239321546759) (lf 8264916043329066860560) (lf 30239321546759) (lf 30239321546759)) (node (lf 117111478853765) (lf 109962840309806) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 1130534360702631992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 10940022812) (lf 135256305746036) (lf 9961376916589078724614)) (node (lf 61026049777679) (lf 10200989720) (lf 61026049777679) (lf 61026049777679)) (node (lf 123709085524113) (lf 698140414741495816) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249001657) (lf 675614715594063880) (lf 17249001657) (lf 17249001657))) (node (node (lf 99516071190675) (lf 1008900880973979692) (lf 936856486444400708) (lf 99516071190675)) (node (lf 134702322458773) (lf 7896071240443822080028) (lf 134702322458773) (lf 134702322458773)) (node (lf 761883) (lf 1130493676355878932) (lf 761883) (lf 761883)) (node (lf 3391773) (lf 1062924286098604040) (lf 3391773) (lf 3391773))) (node (node (lf 828746454143238280) (lf 14228414548) (lf 1062963868517204048) (lf 828746454143238280)) (node (lf 532541) (lf 810743593928343592) (lf 532541) (lf 532541)) (node (lf 1876163) (lf 16846323828) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 129752305074196) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 135249997512726) (lf 1597573)) (node (lf 846763051944411276) (lf 6641512492847125954576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 963880277192015912) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1130534359360454692) (lf 7852564549) (lf 7852564549))) (node (node (lf 110510650499205) (lf 10939924496) (lf 12348604472) (lf 110510650499205)) (node (lf 31338833158153) (lf 7822320286348798918672) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745223) (lf 116560312827956) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407344877742) (lf 138004279394374) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1187857) (lf 864780749256523806) (lf 8707691955289546227748) (lf 1187857)) (node (lf 8781442908838841073806) (lf 711654506655629340) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 1071941932593037320) (lf 134704470319301) (lf 134704470319301)) (node (lf 210014640521278) (lf 7231862342004387381256) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7822230220957885309060) (lf 900818886352986164) (lf 140753059053672) (lf 7822230220957885309060)) (node (lf 1515577) (lf 963857187447570462) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 140754333892628) (lf 1810525) (lf 1810525)) (node (lf 3457321) (lf 129751768203276) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 8707691947592964833302) (lf 1409392645)) (node (lf 999886538786652302) (lf 85771570872336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691389105) (lf 11543167020) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 135253084520516) (lf 13624270987)) (node (lf 1417261) (lf 711652306692849688) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 963886874261880886) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224480056519836713138) (lf 1130533264412213352) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114910844559501) (lf 98966985670696) (lf 1107982276497424422) (lf 114910844559501)) (node (lf 12148170899) (lf 1008892084880736284) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 85221547114508) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 882802293115224072) (lf 3416479) (lf 3416479))) (node (node (lf 118208171548823) (lf 116561319460918) (lf 8707908139066776682552) (lf 118208171548823)) (node (lf 12953526425) (lf 7379508364282998194206) (lf 12953526425) (lf 12953526425)) (node (lf 6376054815) (lf 1130533258909286422) (lf 6376054815) (lf 6376054815)) (node (lf 3359031) (lf 6789077437138304417806) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3252619) (lf 11006427172) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 79168461406224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 7047028777) (lf 138005085290612) (lf 7047028777) (lf 7047028777))) (node (node (lf 6346382602072256233604) (lf 89620666974236) (lf 15972810840) (lf 6346382602072256233604)) (node (lf 130304812916909) (lf 8264916047727113371672) (lf 130304812916909) (lf 130304812916909)) (node (lf 130855844003982) (lf 7896161336625625464904) (lf 130855844003982) (lf 130855844003982)) (node (lf 7986896951) (lf 792710509358055432) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 1153049059096592422) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 7379508363183486566428) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332287348761) (lf 137998239318030) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293455) (lf 882780299661443080) (lf 3293455) (lf 3293455))) (node (node (lf 48932092846103) (lf 963877535526600768) (lf 1044949469739221062) (lf 48932092846103)) (node (lf 2056383) (lf 109961766567966) (lf 2056383) (lf 2056383)) (node (lf 141302345474257) (lf 573467) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473729) (lf 1153052356020912142) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 130853024677926) (lf 11208351879)) (node (lf 88859811120685952419553314) (lf 95667175669776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026930679425286276) (lf 117659421818926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 892973) (lf 138001863196740) (lf 892973) (lf 892973))) (node (node (lf 96216999387275) (lf 954848888547205148) (lf 6789149506826970382372) (lf 96216999387275)) (node (lf 11142328850567594852366) (lf 7379562404179991855128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 738675560167014408) (lf 14430150867) (lf 14430150867)) (node (lf 16443580601) (lf 90169080578056) (lf 16443580601) (lf 16443580601))) (node (node (lf 117110136283283) (lf 864786790262095907) (lf 1098986073030033476) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 7896107269240841109532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12765570287955020955674) (lf 138000521658388) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3522845) (lf 1153049057083326472) (lf 3522845) (lf 3522845))) (node (node (lf 101165338640520) (lf 14362632278) (lf 1153055658985029712) (lf 101165338640520)) (node (lf 4094009373) (lf 954858784151683112) (lf 4094009373) (lf 4094009373)) (node (lf 1892547) (lf 2097307) (lf 1892547) (lf 1892547)) (node (lf 3244363) (lf 747678906701889556) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 747680006213517334) (lf 1597575)) (node (lf 8117414155484147122316) (lf 83572547584016) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516127) (lf 15033172008) (lf 516127) (lf 516127)) (node (lf 16443580645) (lf 138000521805862) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 963859940119330832) (lf 129754720993336) (lf 7379382255801213173892)) (node (lf 10920724715757726105608) (lf 123154966773776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 57729796874309) (lf 8265096207105371308084) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726417) (lf 138005084799046) (lf 7315726417) (lf 7315726417))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 140748494782500) (lf 44531361882121)) (node (lf 106114751783085) (lf 7822131141761518780444) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 1107970729612066824) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248813248) (lf 9002749773083725561864) (lf 17248813248) (lf 17248813248))) (node (node (lf 47830836387863) (lf 954862087988478004) (lf 1099009162774216814) (lf 47830836387863)) (node (lf 35737953558569) (lf 7084324430306089467934) (lf 35737953558569) (lf 35737953558569)) (node (lf 761941) (lf 1130493676490096662) (lf 761941) (lf 761941)) (node (lf 3375405) (lf 792724803277864972) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 82469278236694) (lf 4630683653)) (node (lf 303139) (lf 6346391609265000529936) (lf 303139) (lf 303139)) (node (lf 141300197728441) (lf 7822284272944942678060) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 140754334040102) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957888523) (lf 10939990040) (lf 15570108486) (lf 24740957888523)) (node (lf 11068316684945203691532) (lf 8264852997332330070040) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 127556839309448) (lf 7822320312737077985344) (lf 127556839309448) (lf 127556839309448)) (node (lf 7852564533) (lf 1130538761970434152) (lf 7852564533) (lf 7852564533))) (node (node (lf 7674638247921714299016) (lf 109955995164712) (lf 8560118003799113007142) (lf 7674638247921714299016)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 1071941932861472780) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 1044931879700856840) (lf 3547567) (lf 3547567))) (node (node (lf 711652314142883974) (lf 123156241842230) (lf 107758045675588) (lf 711652314142883974)) (node (lf 516147) (lf 8264952079822667284510) (lf 516147) (lf 516147)) (node (lf 15101321375) (lf 1107970730551590934) (lf 15101321375) (lf 15101321375)) (node (lf 3211577) (lf 9530032142) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 129753378816036) (lf 2617319431)) (node (lf 125905692565637) (lf 1008885487810969616) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 11677384750) (lf 1728707) (lf 1728707)) (node (lf 128108541542600) (lf 1130511270958104632) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 130857453863016) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 95667712540696) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 13798700558169410289718) (lf 1152999579059339272) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004497941) (lf 11544059948) (lf 936849889374634040) (lf 29139004497941)) (node (lf 99517816152213) (lf 8264952078723155656732) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972287513) (lf 1071941932995690510) (lf 48933972287513) (lf 48933972287513)) (node (lf 3522833) (lf 74772696842248) (lf 3522833) (lf 3522833))) (node (node (lf 48932092846089) (lf 954873077803057187) (lf 134148203937862) (lf 48932092846089)) (node (lf 1400987) (lf 116558836432926) (lf 1400987) (lf 1400987)) (node (lf 140752589668560) (lf 1269848) (lf 140752589668560) (lf 140752589668560)) (node (lf 3178821) (lf 8707538824106122330132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 22541129293829) (lf 3539327) (lf 12349472824) (lf 22541129293829)) (node (lf 127005338427527) (lf 7084360451406527102992) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 8265105211006091182126) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307833233580) (lf 1044942876092203076) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 8560036937906308562980) (lf 9731956871)) (node (lf 131403519221931) (lf 8265006119719660945432) (lf 131403519221931) (lf 131403519221931)) (node (lf 14430134419) (lf 138000521560072) (lf 14430134419) (lf 14430134419)) (node (lf 135256306679992) (lf 107761266884616) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 99516071190661) (lf 11677491246) (lf 129754184122438) (lf 99516071190661)) (node (lf 31339772698647) (lf 123155772080156) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 3473695) (lf 792711609138135052) (lf 3473695) (lf 3473695))) (node (node (lf 253979) (lf 15033720928) (lf 140753326932056) (lf 253979)) (node (lf 12953559213) (lf 12080021544) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 138000521789476) (lf 1925283) (lf 1925283)) (node (lf 3391829) (lf 7674674278363839266836) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548871) (lf 3408215) (lf 91269531746326) (lf 548871)) (node (lf 1286173) (lf 963886881576763476) (lf 1153055660998295662) (lf 1286173)) (node (lf 864795044384964764) (lf 442408) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7315726437) (lf 90170355925028) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760533807327459983364) (lf 734173610343907344) (lf 15570698344) (lf 79791760533807327459983364)) (node (lf 1035923583015338118) (lf 9664118800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 7822284277342989189172) (lf 44535120453701) (lf 44535120453701)) (node (lf 909419) (lf 1130537660042870852) (lf 909419) (lf 909419))) (node (node (lf 10671480971) (lf 783715955963707422) (lf 1044931881579905060) (lf 10671480971)) (node (lf 131404458762415) (lf 123155503644696) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327403610181) (lf 85221278531592) (lf 64327403610181) (lf 64327403610181)) (node (lf 208914994790492) (lf 129751499767816) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 117110136348821) (lf 1008901984982138926) (lf 1044949474571255888) (lf 117110136348821)) (node (lf 65424633159703) (lf 783713199668396062) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 1130531059751780372) (lf 1826971) (lf 1826971)) (node (lf 3260709) (lf 11812306956) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3514795) (lf 96767090294806) (lf 1597587)) (node (lf 10551960982613777399830) (lf 702640709391581200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 91269867552806) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 89620398538776) (lf 13153910852) (lf 1006739467)) (node (lf 3154468875) (lf 702645108377616408) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 1008911876090232886) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986913395) (lf 138004547862616) (lf 7986913395) (lf 7986913395))) (node (node (lf 97316511015053) (lf 963859941058854942) (lf 1153051257985663012) (lf 97316511015053)) (node (lf 97318457409680) (lf 810733698323644444) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653250196) (lf 1130484879725854732) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 747672309632122888) (lf 3227907) (lf 3227907))) (node (node (lf 47830836371463) (lf 105564055535670) (lf 101160975908920) (lf 47830836371463)) (node (lf 31339638497305) (lf 783713200205316126) (lf 31339638497305) (lf 31339638497305)) (node (lf 14832803997) (lf 882790749182656534) (lf 14832803997) (lf 14832803997)) (node (lf 3457327) (lf 76971720097804) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 140747555405846) (lf 13221568645)) (node (lf 1368227) (lf 7379409277394614468624) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 116559775957036) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 16845766726) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 954870333587488792) (lf 127557308317776) (lf 86321394720907)) (node (lf 97318390292645) (lf 1008889885857480728) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663115) (lf 123158187999296) (lf 1663115) (lf 1663115)) (node (lf 134706483601589) (lf 1130537662861443182) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1543675923) (lf 116561319460904) (lf 91265371258918) (lf 1543675923)) (node (lf 31339638464533) (lf 783712100693688348) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360342678) (lf 10403037198) (lf 135254360342678) (lf 135254360342678)) (node (lf 3326217) (lf 828737102924939272) (lf 3326217) (lf 3326217))) (node (node (lf 963857191810515078) (lf 12885426211) (lf 1153035866970128452) (lf 963857191810515078)) (node (lf 1548467) (lf 963857187447685150) (lf 1548467) (lf 1548467)) (node (lf 53332690018385) (lf 16845684774) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473723) (lf 17181032462) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 11812519974) (lf 2617434119)) (node (lf 1368103) (lf 7379472327789397770256) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7822284274044454305838) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 1130531062167699512) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 864780749122306076) (lf 134156391448686) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 8264952076524132401176) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 1130481580922486792) (lf 15101206729) (lf 15101206729)) (node (lf 16577896681) (lf 82472499068936) (lf 16577896681) (lf 16577896681))) (node (node (lf 46732801187861) (lf 963864884028997667) (lf 1107986675215024184) (lf 46732801187861)) (node (lf 101716973625493) (lf 1008892084880850972) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210438467608) (lf 10403086356) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326231) (lf 8560226073697495678984) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462613) (lf 963880284506996808) (lf 140753863868486) (lf 101715094462613)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 16846258284) (lf 1892581) (lf 1892581)) (node (lf 3162439) (lf 9932685332) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 10067050518) (lf 1138821)) (node (lf 10478164998020038606860) (lf 5829855753602429288464) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592287) (lf 1008911876090232872) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 1044925283906158628) (lf 7852630117) (lf 7852630117))) (node (node (lf 110510650499207) (lf 89619861782544) (lf 16510222454) (lf 110510650499207)) (node (lf 31338833174537) (lf 7822284257551779889168) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 7822320306140008218676) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960495) (lf 138002668585030) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 89620801306654) (lf 7231952429390097743908) (lf 11745222791)) (node (lf 131403384938639) (lf 711654505716105244) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632900) (lf 1044920334828765192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711431637323710524) (lf 6125057697579801018376) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 7822230220957885309074) (lf 864790095440904244) (lf 134152230699096) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 900806791724859422) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 1130537656821645332) (lf 2056395) (lf 2056395)) (node (lf 3260711) (lf 114358605185036) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 140749300744214) (lf 1409359877)) (node (lf 122606218043535) (lf 702640710331105296) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926223028284) (lf 7896017206044386557996) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 89620398653464) (lf 129755526299716) (lf 11476770955)) (node (lf 15772000427) (lf 7822122132363240767512) (lf 15772000427) (lf 15772000427)) (node (lf 99135164195684672269221896) (lf 14227767350) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577880275) (lf 138005084799064) (lf 16577880275) (lf 16577880275))) (node (node (lf 114910844559503) (lf 107213926793256) (lf 1044931881714122790) (lf 114910844559503)) (node (lf 1466419) (lf 10469310492) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 828747552983023628) (lf 65426915254295) (lf 65426915254295)) (node (lf 3318163) (lf 9002758780282980319240) (lf 3318163) (lf 3318163))) (node (node (lf 87421443301523) (lf 1597494) (lf 1153035866164822072) (lf 87421443301523)) (node (lf 106115288703129) (lf 7895990176750040891422) (lf 106115288703129) (lf 106115288703129)) (node (lf 794719) (lf 137998776336406) (lf 794719) (lf 794719)) (node (lf 3473717) (lf 81373390077966) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3309941) (lf 91270471270436) (lf 11074183301)) (node (lf 29140078370853) (lf 774698303698042896) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 1108016365787996326) (lf 138004279984232) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 95117487743109) (lf 1008889885857701912) (lf 17181573200) (lf 95117487743109)) (node (lf 97318390243469) (lf 7084324427007554584600) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040681615) (lf 116561655005256) (lf 16040681615) (lf 16040681615)) (node (lf 1103514964915290292) (lf 1130538762775740532) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 783720896249823267) (lf 1062940778773020710) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 7895990175650529263644) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106603593) (lf 96767426281486) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162383) (lf 9002839845076273135624) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346069) (lf 954868679756480547) (lf 1153049061109858372) (lf 48929945346069)) (node (lf 1564851) (lf 7822284265248361283614) (lf 1564851) (lf 1564851)) (node (lf 1585320401457315920) (lf 16845832248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375425) (lf 1107982274886811662) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 11140792358) (lf 10134560903)) (node (lf 56628540153895) (lf 783705503623921680) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907571875973) (lf 7896107279136445759534) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 1130537659237564472) (lf 1941613) (lf 1941613))) (node (node (lf 9961448974183116652550) (lf 10469531676) (lf 17181868148) (lf 9961448974183116652550)) (node (lf 11142112669538808283150) (lf 954846689523843096) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 123159329702032) (lf 1130485978969063432) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577798329) (lf 675614716802023432) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108257235091) (lf 1008913530458210348) (lf 107763951403076) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 8265006121918684200988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778323) (lf 747682760227078164) (lf 778323) (lf 778323)) (node (lf 3440925) (lf 1107960283043397640) (lf 3440925) (lf 3440925))) (node (node (lf 84122707067016) (lf 14227767363) (lf 140751447720016) (lf 84122707067016)) (node (lf 4094074925) (lf 864786790262095912) (lf 4094074925) (lf 4094074925)) (node (lf 1876131) (lf 16509747227) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 134150351650836) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 17181098006) (lf 1138823)) (node (lf 990878240020267148) (lf 684626311821590544) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 1008916274136809512) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 9664225296) (lf 114361557975096) (lf 110511187370117)) (node (lf 57728185999397) (lf 8265042144118633463824) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166964745) (lf 117659824472116) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976937) (lf 138004547862598) (lf 7449976937) (lf 7449976937))) (node (node (lf 9346855575561) (lf 864777994370547742) (lf 9002839860469435924516) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 7084261378811794538524) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 1130534357481406472) (lf 117112149942421) (lf 117112149942421)) (node (lf 210014103650366) (lf 738665111585325064) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1237015) (lf 12080930868) (lf 1071986465498316908) (lf 1237015)) (node (lf 35737953558581) (lf 1008893184392364062) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 10403102742) (lf 6510321749) (lf 6510321749)) (node (lf 3162411) (lf 135249326424076) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 1153022669743390742) (lf 2483134469)) (node (lf 999903581552459926) (lf 7822122127965194256400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197744825) (lf 954857684640120876) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231))) (node (node (lf 7453250302387237781643) (lf 900809545872900120) (lf 17181474884) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 6420178589958019465240) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 1008922871206674486) (lf 128107132035209) (lf 128107132035209)) (node (lf 2007157) (lf 1071984265065775208) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559497) (lf 107214463729704) (lf 140749300875302) (lf 114910844559497)) (node (lf 16308936883) (lf 6420241642551826022428) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 137998105247756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 96766150623240) (lf 3449251) (lf 3449251))) (node (node (lf 118207768879239) (lf 117658683621430) (lf 1153051259327840312) (lf 118207768879239)) (node (lf 105565532881048) (lf 98966650126366) (lf 105565532881048) (lf 105565532881048)) (node (lf 778271) (lf 1071941933532561430) (lf 778271) (lf 778271)) (node (lf 3424567) (lf 8559964868217642598414) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3277175) (lf 114360215797796) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 900799095143464976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 8264952088618760306734) (lf 680003) (lf 680003)) (node (lf 13282128667113555558440) (lf 138005219508342) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 702640716170477700) (lf 107212853018652) (lf 16375513176) (lf 702640716170477700)) (node (lf 130304007577741) (lf 783709901670432792) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071978771065159822) (lf 8265105225299742343240) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7986798679) (lf 5534662808028219293704) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 94568939175980) (lf 1153051258119880742) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 98966515908636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106505241) (lf 85221681332238) (lf 48934106505241) (lf 48934106505241)) (node (lf 3375377) (lf 8560172030501967134728) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 13422362659) (lf 1062963868517138502) (lf 31337759285257)) (node (lf 1466539) (lf 7822320294045380313118) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 1269830) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506497) (lf 82473304375316) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208417415) (lf 3441023) (lf 134151559610406) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 7822203192758487072784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 123156980039726) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693613) (lf 1130517868833275972) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956875) (lf 954870333855924252) (lf 7231871364596804927524) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 105563317338136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309199059) (lf 1130493675550572552) (lf 16309199059) (lf 16309199059)) (node (lf 17248886969) (lf 91268592222216) (lf 17248886969) (lf 17248886969))) (node (node (lf 86321931657349) (lf 864786796906020910) (lf 140750643134532) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 8265042150715703230492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 828747553519894548) (lf 1827037) (lf 1827037)) (node (lf 3359007) (lf 1153051256106614792) (lf 3359007) (lf 3359007))) (node (node (lf 101165338624136) (lf 14362001475) (lf 1062977062656868440) (lf 101165338624136)) (node (lf 499757) (lf 1008901980485435432) (lf 499757) (lf 499757)) (node (lf 1892515) (lf 2097403) (lf 1892515) (lf 1892515)) (node (lf 3293515) (lf 828759098391986196) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 8707610882799672016918) (lf 1204363)) (node (lf 1302559) (lf 7822104113566684741648) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1008922871206674472) (lf 12953575599) (lf 12953575599)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477))) (node (node (lf 900799099506311300) (lf 963877532305375248) (lf 130854232637496) (lf 900799099506311300)) (node (lf 10920940896786378440740) (lf 8265096187314162008080) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 44535120437257) (lf 8265105214304626065460) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317522370664) (lf 138005219033158) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 1225023080250851340) (lf 10603749406) (lf 1062939679261392932) (lf 1225023080250851340)) (node (lf 97318524526737) (lf 7895918118056491204636) (lf 97318524526737) (lf 97318524526737)) (node (lf 1098999269653364932) (lf 1130538755527983112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 1153011673687425032) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 963877534721294388) (lf 1108016362028974190) (lf 47832447000599)) (node (lf 35737953558553) (lf 94568603549726) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820701) (lf 1130494776001740822) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 1153012773467504652) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 140747555258390) (lf 4630814725)) (node (lf 319523) (lf 6420178585559972954128) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 7896071249239915102252) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798631) (lf 101166882185272) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559941) (lf 10201096216) (lf 15838576710) (lf 15944059559941)) (node (lf 11068532865973856059428) (lf 783709901133512728) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127557309112456) (lf 7896107289032050409536) (lf 127557309112456) (lf 127557309112456)) (node (lf 7852433461) (lf 140754334580840) (lf 7852433461) (lf 7852433461))) (node (node (lf 936845489248256140) (lf 109964249595944) (lf 8707691956389057855526) (lf 936845489248256140)) (node (lf 31339638579237) (lf 94568469331996) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 1098963530625744908) (lf 135804116164759) (lf 135804116164759)) (node (lf 3178761) (lf 1062946278210371592) (lf 3178761) (lf 3178761))) (node (node (lf 7895918115861830975622) (lf 123151745310774) (lf 140750642266180) (lf 7895918115861830975622)) (node (lf 516139) (lf 864777994169139230) (lf 516139) (lf 516139)) (node (lf 1827031) (lf 1130538756467507222) (lf 1827031) (lf 1827031)) (node (lf 3277113) (lf 114358739402766) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 130852890460196) (lf 4764803079)) (node (lf 810742502000967812) (lf 6420241635954756255760) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 954858784151748654) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 138001057890360) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523460) (lf 810737553593761820) (lf 135255500439656) (lf 774704907479523460)) (node (lf 8707709976289488486564) (lf 8264925054926368129048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 8265105231896812109908) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 5534689829625983565832) (lf 16577880279) (lf 16577880279))) (node (node (lf 46731190542357) (lf 11543273516) (lf 101166881636408) (lf 46731190542357)) (node (lf 134702322573477) (lf 864776894657511452) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287234073) (lf 1130534357884059662) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178773) (lf 1044909887320539144) (lf 3178773) (lf 3178773))) (node (node (lf 10330428896601853558792) (lf 954873083104755784) (lf 17180590150) (lf 10330428896601853558792)) (node (lf 2056363) (lf 117658348077086) (lf 2056363) (lf 2056363)) (node (lf 140752589652176) (lf 2056280) (lf 140752589652176) (lf 140752589652176)) (node (lf 3195205) (lf 91269397528596) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541666230281) (lf 1597475) (lf 13154779204) (lf 22541666230281)) (node (lf 95668720124038) (lf 98965710602256) (lf 95668720124038) (lf 95668720124038)) (node (lf 12027736542807803314182) (lf 900818886352879668) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906717868) (lf 1130531062973005892) (lf 15906717868) (lf 15906717868))) (node (node (lf 96217938927759) (lf 1008895937198424092) (lf 8707610890496253411364) (lf 96217938927759)) (node (lf 105015240155303) (lf 109961363914776) (lf 105015240155303) (lf 105015240155303)) (node (lf 16309182611) (lf 828747552714588168) (lf 16309182611) (lf 16309182611)) (node (lf 140753999036600) (lf 9127378952) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 117108257235077) (lf 13087653934) (lf 134152230699078) (lf 117108257235077)) (node (lf 65424767508519) (lf 7896161312436369653788) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 137998641971220) (lf 1810587) (lf 1810587)) (node (lf 3490079) (lf 81373255860236) (lf 3490079) (lf 3490079))) (node (node (lf 1286299) (lf 15033172035) (lf 140753863868504) (lf 1286299)) (node (lf 12953559197) (lf 954862082686615592) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 828752501791981604) (lf 1990851) (lf 1990851)) (node (lf 3424597) (lf 81369766608916) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 286739) (lf 3424599) (lf 11812388886) (lf 286739)) (node (lf 10478020865789331144716) (lf 1008922877850550356) (lf 1153056760509939822) (lf 10478020865789331144716)) (node (lf 1564735) (lf 117653515976744) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 137999715713060) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 89619861667856) (lf 15839133804) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 954842291477331984) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 7896071253637961613364) (lf 48933166964805) (lf 48933166964805)) (node (lf 909415) (lf 1107993270875504708) (lf 909415) (lf 909415))) (node (node (lf 11745222795) (lf 878297595452440606) (lf 1062946280089419812) (lf 11745222795)) (node (lf 131403519221903) (lf 7896161310237346398232) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933972254741) (lf 137997836664840) (lf 48933972254741) (lf 48933972254741)) (node (lf 208914994790460) (lf 134149546344456) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 117110136283269) (lf 1008913530592428078) (lf 1062963873080770640) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 810734797835272222) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 1130533258775068692) (lf 1728715) (lf 1728715)) (node (lf 3309861) (lf 101164465455116) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 1062946279149895702) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 6346382602065745772560) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 7084360466799689891884) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 137999849930790) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 774708756306296856) (lf 114362363281476) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 7084252369413516525592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 13422362678) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986896947) (lf 130852286480472) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697059469) (lf 963877533244899358) (lf 828759099599945766) (lf 114908697059469)) (node (lf 864788446912544912) (lf 85765531172892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1761367) (lf 738675560435449868) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 747672310840082440) (lf 3260675) (lf 3260675))) (node (node (lf 47832447049751) (lf 109955995164726) (lf 140749836959800) (lf 47832447049751)) (node (lf 35737953443865) (lf 7379481342685233922078) (lf 35737953443865) (lf 35737953443865)) (node (lf 123160135106716) (lf 1130511268676403222) (lf 123160135106716) (lf 123160135106716)) (node (lf 3277107) (lf 936825694213242892) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 1153049058022850582) (lf 10000375941)) (node (lf 1400995) (lf 86871082516496) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151792) (lf 117659287601196) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16577847527) (lf 138002669371472) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 963853888912908312) (lf 129756331606096) (lf 95117487743115)) (node (lf 97318390292621) (lf 6420241640352802766872) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730827) (lf 7896161332227578953792) (lf 16040730827) (lf 16040730827)) (node (lf 16443547861) (lf 1108016360619688046) (lf 16443547861) (lf 16443547861))) (node (node (lf 3422724115) (lf 117660831105064) (lf 1044926379994955814) (lf 3422724115)) (node (lf 64325255864357) (lf 7084333436405832597532) (lf 64325255864357) (lf 64325255864357)) (node (lf 135254830145686) (lf 16845488142) (lf 135254830145686) (lf 135254830145686)) (node (lf 3178765) (lf 828737104132898824) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 12886237248) (lf 1044942872669519940) (lf 1253401)) (node (lf 1548459) (lf 1008893184392478750) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 1441947) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506491) (lf 828759097989333006) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 101166210285606) (lf 4764917767)) (node (lf 30239724216359) (lf 94567664025616) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 7896071250339426730030) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 1130533261190987832) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 878307490923020316) (lf 135255903092846) (lf 25840603750411)) (node (lf 1433647) (lf 864774695634255896) (lf 1433647) (lf 1433647)) (node (lf 14027399313) (lf 698139315229851656) (lf 14027399313) (lf 14027399313)) (node (lf 16577896633) (lf 6124994647185017716744) (lf 16577896633) (lf 16577896633))) (node (node (lf 83418980840614172431630340) (lf 1008900880973791267) (lf 140749837828152) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 105563585773596) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210304249880) (lf 16845537300) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3424537) (lf 1153035862943596552) (lf 3424537) (lf 3424537))) (node (node (lf 101715094462601) (lf 1008916280780783688) (lf 140753998102598) (lf 101715094462601)) (node (lf 4362575917) (lf 11543085096) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 15973179502) (lf 1925349) (lf 1925349)) (node (lf 3211591) (lf 114359142055956) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 127553416003606) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 684626310882066448) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 13422362664) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1130533259848810532) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 864780748316999696) (lf 2097328) (lf 110511187370119)) (node (lf 57728185999399) (lf 8265006115321614434320) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 7896107282434980642868) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943791) (lf 16845045830) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 86865915330590) (lf 828752497295687716) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 6420178592157042720796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 102762089264516544363790356) (lf 1130531058946473992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 210014640652382) (lf 792723703497785352) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7822230218758660702340) (lf 878307492533633076) (lf 135251742343256) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 10603528222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 1107970730417373204) (lf 1663131) (lf 1663131)) (node (lf 3309863) (lf 9395961868) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 828744799506333718) (lf 2483101701)) (node (lf 122608365592727) (lf 7084252365015470014480) (lf 122608365592727) (lf 122608365592727)) (node (lf 175926223028280) (lf 8264952087519248678956) (lf 175926223028280) (lf 175926223028280)) (node (lf 7986815079) (lf 1130531060959739942) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 83567380447256) (lf 130855037943876) (lf 13624254603)) (node (lf 11745452171) (lf 7895909108658213191704) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 14362001462) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880243) (lf 138005219033176) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316510998665) (lf 95668450738216) (lf 1062946280223637542) (lf 97316510998665)) (node (lf 3691421747) (lf 954848888546983964) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 882790748511567884) (lf 65426781003799) (lf 65426781003799)) (node (lf 3326211) (lf 1153012773199069192) (lf 3326211) (lf 3326211))) (node (node (lf 118207768879251) (lf 116559171977270) (lf 1062950674377670712) (lf 118207768879251)) (node (lf 12953526453) (lf 8264925058224903012382) (lf 12953526453) (lf 12953526453)) (node (lf 6510338079) (lf 1044920335768289302) (lf 6510338079) (lf 6510338079)) (node (lf 3506485) (lf 82472901722126) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 11812503588) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 783705503087001616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 8265105209906579554348) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 138004548419692) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 1008913529116033048) (lf 15570108504) (lf 95118293082253)) (node (lf 130304007577765) (lf 94568200896536) (lf 130304007577765) (lf 130304007577765)) (node (lf 130856783577290) (lf 117661166649416) (lf 130856783577290) (lf 130856783577290)) (node (lf 2023543) (lf 140754334679156) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 140748629147686) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 8264925057125391384604) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603545) (lf 828747553117241358) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 1153022668803866632) (lf 3211535) (lf 3211535))) (node (node (lf 31337759301641) (lf 954868685058244672) (lf 1153051260133146692) (lf 31337759301641)) (node (lf 1564843) (lf 7896071241543333707806) (lf 1564843) (lf 1564843)) (node (lf 1585320401323098192) (lf 13154607172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3408193) (lf 1153022669206519822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 127554489745446) (lf 11208302727)) (node (lf 56628003266567) (lf 7084333429808762830864) (lf 56628003266567) (lf 56628003266567)) (node (lf 1026937276696404162) (lf 8265042160611307880494) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 893035) (lf 1130538758749208632) (lf 893035) (lf 893035))) (node (node (lf 9961448981879698046982) (lf 13087506460) (lf 17181884534) (lf 9961448981879698046982)) (node (lf 11142328850567594852390) (lf 963853888912801816) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 10402988040) (lf 1728595) (lf 1728595)) (node (lf 17248985321) (lf 8707538817509052563464) (lf 17248985321) (lf 17248985321))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 1044942877501489220) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 109961632350236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778267) (lf 1130494775867523092) (lf 778267) (lf 778267)) (node (lf 3473693) (lf 140746615881736) (lf 3473693) (lf 3473693))) (node (node (lf 101165338640532) (lf 14228676692) (lf 8707908152260916215888) (lf 101165338640532)) (node (lf 4094074909) (lf 900815587817930792) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 16510050422) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 135249863294996) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 8707601875600417259542) (lf 1204359)) (node (lf 990895282651873428) (lf 7084234350616960499728) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 14227767336) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1130538757407031332) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187435657) (lf 13087408144) (lf 12348751928) (lf 110511187435657)) (node (lf 57727112224777) (lf 116557896908816) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 123157382692916) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976913) (lf 130852286480454) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 1153022670682914852) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 7379409283991684235292) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 1098963530357309448) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720439936224313406) (lf 8560027915313891016712) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 30238247673875) (lf 12080144436) (lf 1099008063262589036) (lf 30238247673875)) (node (lf 31339772813353) (lf 6641602572536254922782) (lf 31339772813353) (lf 31339772813353)) (node (lf 794717) (lf 16845553686) (lf 794717) (lf 794717)) (node (lf 3244331) (lf 17181016076) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 882787996242837526) (lf 4630618117)) (node (lf 999903581552459918) (lf 8264843985735028801552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 141300197744817) (lf 1008900880973873196) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 900827138058944536) (lf 13959299142) (lf 1155085)) (node (lf 59926403964941) (lf 6641539518842936737816) (lf 59926403964941) (lf 59926403964941)) (node (lf 127557309112516) (lf 1008923970718318646) (lf 127557309112516) (lf 127557309112516)) (node (lf 7852679253) (lf 1130537662458789992) (lf 7852679253) (lf 7852679253))) (node (node (lf 792713258540826760) (lf 10939187240) (lf 7231952430489609371686) (lf 792713258540826760)) (node (lf 16308920467) (lf 6641602571436743295004) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 1044920335097200652) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3482023) (lf 936845488643768328) (lf 3482023) (lf 3482023))) (node (node (lf 118208171532435) (lf 117660831105078) (lf 1153052358839484472) (lf 118208171532435)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 15101321431) (lf 1098963531296833558) (lf 15101321431) (lf 15101321431)) (node (lf 3473719) (lf 11812323342) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1006706695) (lf 3309943) (lf 11006574628) (lf 1006706695)) (node (lf 99517413499013) (lf 9664004112) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 864786790262161454) (lf 1614019) (lf 1614019)) (node (lf 15638257865) (lf 17181925552) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 774708756574732316) (lf 16509747288) (lf 774698310208405636)) (node (lf 130303739076749) (lf 7084333434206809341976) (lf 130303739076749) (lf 130303739076749)) (node (lf 130856783577230) (lf 117661971955796) (lf 130856783577230) (lf 130856783577230)) (node (lf 7986798647) (lf 78074452492296) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 864785690750451747) (lf 1153052357631524902) (lf 29139004465171)) (node (lf 101716973740197) (lf 7822230220953321111580) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 137998239465486) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457297) (lf 1153029265873731592) (lf 3457297) (lf 3457297))) (node (node (lf 48929945329673) (lf 13422362691) (lf 127550328864838) (lf 48929945329673)) (node (lf 1466523) (lf 7896107270340352737310) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 2056262) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522881) (lf 6789077440436839301140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 747680011046158471) (lf 3473791) (lf 135251071254566) (lf 747680011046158471)) (node (lf 88859811120682653817520134) (lf 8264925050528321617936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 7896161322331974303790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906717924) (lf 107762542116932) (lf 15906717924) (lf 15906717924))) (node (node (lf 87420906365063) (lf 963856087935901724) (lf 747687702794911780) (lf 87420906365063)) (node (lf 97318524510375) (lf 7822284261949826400280) (lf 97318524510375) (lf 97318524510375)) (node (lf 14295916691) (lf 747682759421771784) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134952) (lf 11812274184) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516339658901) (lf 900827139535339566) (lf 11811881030) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 116558702215196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810643) (lf 1130504671472320532) (lf 1810643) (lf 1810643)) (node (lf 3408159) (lf 1153055654153191432) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 14362894422) (lf 140753058463832) (lf 1269787)) (node (lf 499741) (lf 98959670804520) (lf 499741) (lf 499741)) (node (lf 1990891) (lf 747687708499165220) (lf 1990891) (lf 1990891)) (node (lf 3342667) (lf 936845489449074708) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1153012774138593302) (lf 1335435)) (node (lf 34636696838159) (lf 7895891089861657165840) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 1008923970718318632) (lf 12953575583) (lf 12953575583)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803497552822404) (lf 1008895936393117712) (lf 134152767569976) (lf 900803497552822404)) (node (lf 10920940896786378424328) (lf 8265105194513416765456) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745221) (lf 12885426230) (lf 57730333745221) (lf 57730333745221)) (node (lf 202317522370640) (lf 138002668650576) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 1225023080250851336) (lf 13087522846) (lf 140748494929956) (lf 1225023080250851336)) (node (lf 106114751783057) (lf 8264852999531353325596) (lf 106114751783057) (lf 106114751783057)) (node (lf 990909030104334484) (lf 140747891343368) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3187075) (lf 792724803009429512) (lf 3187075) (lf 3187075))) (node (node (lf 30238650327059) (lf 1008905279020367907) (lf 140753461706862) (lf 30238650327059)) (node (lf 31339772715033) (lf 7822194193255813709854) (lf 31339772715033) (lf 31339772715033)) (node (lf 761885) (lf 138000521674774) (lf 761885) (lf 761885)) (node (lf 3457325) (lf 936845488912203788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3375473) (lf 936831191771381782) (lf 9463472261)) (node (lf 352291) (lf 6641539514444890226704) (lf 352291) (lf 352291)) (node (lf 141300197695665) (lf 8265006130714777223212) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 138001058758712) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 13087473688) (lf 16509747270) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 900803493189976088) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249731208) (lf 8265042170506912530496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13724904574675183108148) (lf 1130534364192292972) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 936845489248256136) (lf 1335336) (lf 9002839861568947552294) (lf 936845489248256136)) (node (lf 64325255864371) (lf 7822194192156302082076) (lf 64325255864371) (lf 64325255864371)) (node (lf 135254830145746) (lf 1130537656284774412) (lf 135254830145746) (lf 135254830145746)) (node (lf 3211529) (lf 1098975075229401096) (lf 3211529) (lf 3211529))) (node (node (lf 963857191877664914) (lf 123158389325878) (lf 936856480538820676) (lf 963857191877664914)) (node (lf 417835) (lf 900806791724974110) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 11007123492) (lf 14967038111) (lf 14967038111)) (node (lf 3309881) (lf 9530179598) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 134151425392676) (lf 1543626759)) (node (lf 1026919682631049378) (lf 6641602564839673528336) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940565910847266882) (lf 963865983540707374) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449976939) (lf 101165472350264) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 878300893853155356) (lf 17181769832) (lf 1171471)) (node (lf 8707655931444491223180) (lf 7084360455804573614104) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750363153) (lf 16845766683) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 81372987424776) (lf 16577781975) (lf 16577781975))) (node (node (lf 46732801155093) (lf 13087637548) (lf 1044936280431722552) (lf 46732801155093)) (node (lf 103916265447589) (lf 10469425180) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210438565960) (lf 1098963530759962638) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3195157) (lf 1062924286098456584) (lf 3195157) (lf 3195157))) (node (node (lf 10330573011789929414664) (lf 954873077803057219) (lf 1062977062656868422) (lf 10330573011789929414664)) (node (lf 2056347) (lf 123155906297886) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 15570526312) (lf 942181) (lf 942181)) (node (lf 3260741) (lf 11812372500) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133852274697) (lf 734170311808974864) (lf 1441862) (lf 40133852274697)) (node (lf 126455515504802) (lf 7822230214356251344912) (lf 126455515504802) (lf 126455515504802)) (node (lf 98531217821732469624815622) (lf 12080037940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307833233580) (lf 1130533261996294212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671497359) (lf 1008913529384468508) (lf 9002758795676143108132) (lf 10671497359)) (node (lf 97318524477583) (lf 7822320290746845429784) (lf 97318524477583) (lf 97318524477583)) (node (lf 8929188018558074372242) (lf 1130504670667014152) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753864818872) (lf 114358336749576) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 117110136316053) (lf 954858789453594670) (lf 135251742343238) (lf 117110136316053)) (node (lf 65424767508503) (lf 8265096193911231774748) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 85222083985428) (lf 1827027) (lf 1827027)) (node (lf 3522847) (lf 82472767504396) (lf 3522847) (lf 3522847))) (node (node (lf 1302683) (lf 15033983072) (lf 140753998102616) (lf 1302683)) (node (lf 12685058221) (lf 1008905279020367912) (lf 12685058221) (lf 12685058221)) (node (lf 1990819) (lf 1130504672546062372) (lf 1990819) (lf 1990819)) (node (lf 3490133) (lf 140747421040660) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p38024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16849c0c5b70ba94dfe0d985bf0a854df60bc85a50a4117662dc85d8a6f70fac1fa8c26a6f300fc04c9377802a035a0e1c1c31fc2075c84b41c383aa076c7f441bf8386005c0df5375a6ea4ddc82c829321314dde14b829920a14dd67818ef9052a3bca9b9cedf1e0e0d2c77953718486012412e536f881a16bc972536da6da3fa484b81cb20194db69b68fe103a63f529b6c1d9039a40229b5c14903111a062d085d48cfb1a042f3867ca6d321a43cfc8450f3d4d9e26b84cf016604429b2c6310ca94d8e28a8590a6c3198c349423787920f0c2dd8236a6bf0414013522d8ce648b29aec14903794d6e2f285e70d254d6638c85daa6af160c2685237a46e0bca9aac71f1069094611d8035057209429a9c149031d4d460558110a69f16f42c853438156035a0b8c17126850a16122864b05094b7e20e92de8bbb15d42ee534d8b7217542eec579099d11de22b85a108ed08d62e082348bb717742ba85daa697168c97a534990f61f261e087d90f914d1e1c5934590ea1ed642d87b4a6871694217529188424a4210cc1fd04314d0620e8692a67f16ec2ea533d8156035227ac4f50d654cee3f3884990be212299cc2470556009a98bc05d262d4cde1be8276a66b107422053338e7a1c7e38f87e508f94cc600c8600a65f18fc23ec45108f94cb61828692a6571144034847ea6531e14425c83d10954c9e027818aa64b09143248600a64748fc39e53218b72134298fc64900de0a0298ec06b01614c6e42f873ea63348fc41a531788a211f404393158fca217439e531385520c3a988ce6d068a3632987c8670ffb216c3fe530d847600d43058254a61708ec943825490c7102c214473390c61ccc40f85c8a6130fa4215530787d61c1a231c44f08c54c162288478a6071e04980c85d0fc94bfe82790850516419297ec37d18054bee11d8250a5f30fc438346ab8e021aaa97bc44f0c12126c23152f58b721752355c6ab0b214bce1a2860b0072094a978c609093e19523dcc23d00ca0dec13a878b87521e2c42e87b881630aa40588110a5df05240c540dd836616fc11c40d981b2003406e52e5a5ca1722976c1fb0826066411252eb88164b0a974c3eb0b2e16ac973c5cb25cb10b4971c823104a1f52970c1ff04694b7e154831b0629112e2ca85570b8d064e0fc85c90a12082a0c6c18d001e064a224c243008618a41b382628147112c1e184488143028c00580a0a5bb01b40504723809e11c2390c0090e461c8296dc0af01ad4b662e592d78e2a4b5690f881ca5070c6c937476790b61d9a002c00500024a0a969c61d08dd4b4630f865aa59f4aac3a052cd8c160942141c24505054b2e28985170b214b26122864505014ab6002800125594b1e36586faa58b013c0c752c387d610b23ddc7830f75203e42e88348e531ca44078562a5830acc19352bf829207023dec83d0f793eee02d805d00ae01547dd907f20d20bfc13ec24504f94af622b8476a577115c1218051004d4ae6311846e9abb188c23b484da57219523afc00300021d7a396c72d1099356e6ae8d5b0b214ae63c18836a56f18ac0288472a56b206c3f0475f82ce1d7c2b152b3901a1e0e42f8782a563149c2b152af8a0e2bfa3c4c14b07c11cc63988788816b080c05a42f785fa0bdc1f052ad8c12195493f8464a507158c9418464a55720f4407473b8efe172c39d8826a5530f1c18a5299803a07123bad2990ee94a9e3418314a54b20742e552a38c960a0a950c24505094a7e0a781baa53b05240dd52138b46484a94dc403042d4a66438881ca52f060c0b88026a52b05b40be8026842f169410b52939012172a948c5c103fe043c11b528f87fa111a3a5c8530e954a260fe9288a5031f7c3b0c83d0ec11d7e940875e8f631cec3d8528d90be1f72401c87110054a2e3b5881e8f3b21943ce4809a452207a403c82510111cd639a8806a5130ff410c52878fc2206c3c352858ac64a0e3ee928190be203293fc7dd10be20da93ec6630cf121be437869ea4f71eac42d8866a4f30aa41885277886221aa93ac0b70cda49a2939c8630ce61ccc42086a2977f1a84437c86f10e220fa421c41b177d1cde39b8842a4b30fcc92c5271a43e2182937c3fb0881486e1d6921aa4db0f5418c526b848e09241f0526985520b82933c1ed06b207ca932c7cf0ed721943b54759a4a210a239cc7390eb11e5638f8795054d498e0848236a4c3116422d8590a4bf13c429c522ba4561a8a92ec1550d6a148292dc673058149662cf92578ce61c2a92ac2a907fe0f82929c1f90b3e082a928d2290f9d493e200924d82ee10ba925c32905c1492610c82150802063a923c59f0e1149160bf81f4a487189c23a52418f0248fe42e878aa47b48541db523b90f648e621487d78e761f5a414c71f1052178a91bc715246b21dc3d2c8450f491e8643887a0a4670524013523183fe08da917c4f30a4148b634f870b24572104914c86510c5489e0fd840d085a089c912c7cd244721c43ba522190f21df6412877ca43f21c4437521d816e0b8290dc3f9088148661ff82dca42f10b490ac86f10e21f32909c40304314846205920f87d207e421680bf0faa0834218c7390ee1085e0fe8179042d10be0fe8216876f10c41db842ea41b07e42cc83e90415173e0fd85af081a08922e6c5cf0ad21732905c39d081210ba904c4c3099d) (ReplayFast.packedGroup 6 0x4e8e2dd9230a743168c10a539d8afe14829cdd105051e43c299bd2f50b724e2a991c4d3259b0c04931c6492541496e3b08008a493170491848718dde028a407d2f50b72203a0c9c5990325054693081509057115c415486580ea09f242fc05b2645217624b939a90b707f492448558c664cda429c637277d211602d93ea907b01a49dd4833851e4ed2418c3f524b520be01f94208f1b01ac3c6482d89264fca412c6410cb5208e22b93a2903711449ce481984764b32105c1f9041508860fd8220844f07ec113424f8476093a12ac23b04a9094e11d8252841b07e4106420f83f2083a103c1f9040d08260fc820888bf113c22f4461889e1182233c44f08cd08a60fd8228844b07ec112422383f6088a13cc23d04f109c611e827088ff114423f4275847a09d2139c23d04e5205e21092628903114424047d9893e4e823bfc7d90efd1dce3ec87728eb71f643ad47c7904a1f1a3ffc82510451f2e41287fe8e5f1f2c39747458f961d123d3c81b0f4d1cae40d872a9023206c40847ed90361fb23a9c81b0ea51e4e42287928eaf21143ab47ab90b61eaa3e2c8650f891e5e43287968fe721c43f947b390e21eca198c83d0661205641e88548f87214c3e1472790a61c9a3a4c85f0e911c7642e871c8bc720cc2f148139062178a3fbc82f0bc51fd641685e28ae720642b947f3902615ca3e3c8170ae51f1640a857289831fdc26047c38fe613023d3c7f509810f063e383c08f331f141e047978f860f02198c7a706610a9e3cc82a68e4f1e5c15340098e4e0022392c72500111c7638e80088e571cac004472f8e5e00229eec1fd27b94f4603193d0a79f168c99f53c380d24f0a98fc495279d1846122931e89eb1c0427a42518c220942997c069265d03760ff80dca5e70a54979472388ae1c8a941c41d25054ae622b92b89abb115c6ae52d388ae4b4aa16c075050550ae32292d0a42707f490941538402054a359c7010d6509fe122827e842707f4109421583fa085210dc1fd0435098e121826284bf090c12f426184860982238c45708e119ae381866a8673092419c44ff88b613fa12ec24304b908ce0ff8232847307fc11c423183fe08c2923c3f7248d11ce22b847288df115c237542980ea4a8aa13c07527814f4e03993d2a56f115c95b4281804e17cc14044798c6211449d38478a84b13cc29f5423835a009aa10c12f0131507e0788026a81b127ca06541d8c9e1bea98cc06d03ce027a96ec1e725b90b9635486e084ef18cc11e931904ed0b7e16f83c705c94e2e2bc84d48f1b04a404c41ab80ca08f40d5878d27154e8601d93a0a83715d4407c57909a11f9631887e5101e4d92a0cc62327ad1dc63b883c1104a1f1aa0bc33b031d505603792a28f231f2c3c854138aee14fa3f2c4510fca11fc29381c0a823198c904540f8c624d52a06c03b25e249fc9d0540b80de027a99bc28f266e4c6698c8654a8131c843f354078b0e1522a02c2450c9609fa951c24525451fee43287faa743113c30493a0a7ef4994213536388a24fda0a8c6ab0b22054427f45198a324d8a232c44f08c9500e11e8276a77f08f49e882eb277d4cce3189332a803045404353ff80ea0a129fec63108f94fee01681d701114fe60838026a7ef14ac23f53f5815e16429f9c60726c94fc63328590a7df18849f0c6630ced06ae0a281cd03554b660f493e090b31e442f187cb106520ae02784728ecb103c26bc5ad25b1001e31a865f0db6214442c885f0f9620ac3b285e3000e06aa269c4d30b02135a9f6c6130a161afa9f5c28d06fa1e2c99b474d90ba1d323e0c8710f820f023b1c763107a1d029f4c145039a4f9e283803b02cd4f960eb85090ac51fa63f493d0a7bf4f7c04253bb8a564eea93ec61924f94f7e3a287cb0fde11ee228847aa7771144146863f27be0dec9e145df889e07642ef48578082026a3eec06927764f0a292c1e3013d148e29185770a49177e283803b0ac62034408885f10361f7442b84650bbe1b6a9ddd3bb0f214f8e39686bea7c3010404f447588ae11d29efd3af08fd1fa607687510fd14f762d28214a7b7161c2c0853ea79b1f7442f806927994f662c3853ea7af115c0258472a77b01749de8088a66f08f499b53d58fba141c42f880d0acd08d611a9350a7a70bfc96453afa75e1fb29d9d3b30fc94f4631b847ca79f01749dc47e190be20ac2f1472d8e5a1f8298dd31b01094f363f3932ea7974ef404253378c7a4cda9e4c1e5257d4f1e3b58776a6374c6c3ee53c58062151a9e1c23d0c7e09da9e0c64505054efe3f693af04e94ef63a293bb8f961fbc99753b988a218ec294847ea76f0c0496453918f164e429dac63306f64e4498c93a8a767217439e808885a30b4416383e0a7634a343f353af90361e3a38fc71f0fb54eb62fb8692a7570b5406b53a98c0a19529d3c655260220d22a3c44f0c26141423245458a8a15fc2a353a589e6150a9d1c6a90c4e18029d0c50708c9490e22b9242a73f0e149c8539d8c7614cc23f539ba6ca01749ccc83b272f02243a1c81b0e854e56036809ea72700fc0919342a5e708ec9795391847a4e2a3a8c8530ea14e3e007800b03754e3600581bca64708f41468275264602229c5c63300ca09da3c6c78d271320f43b1437789d24bd21b9c377078a0dca9c3c1fb0b5a106c389922104494e162de853ea707)) (q (ReplayFast.packedGroup 6 0x167c33987a90e1555ce0aa9572ab5f1074ad753ad8be24eb2ae0c5a306ed54261519508ab7f01d494e55bd834e1c5c9108228a54f037c95355bb8f821e6c15e55b98b461762adbc3af088956d688591992b67189412f55b1a4f60d3a3e5c5a12a691ebe1fe84448f530a8c43088690f421e7c39b82ef057a0a2c34e457186a21ea43d787c10f9615c428855af863e486aad6c2a3058156ae19786bd2aa556a63fe8510ab371314acd55a7881e1c4a9ddc3b3277556961f886bd0e1114e64038538ab47100c067821302d205d4a9685790116009c99c957f025202d2acec0cd2b3956861d08428ab3f1a2c38a559d818e009aacdc0f5016956662149597a4a21c2aacac38b268a1c4aac9c17f0a4156462d19213085e011c0648169004d554e1f895530e11563e3da8778ab1b189c239558b8c9209faac3c4032b0d2006144912c8f6320043d88354ab131dcc40055878b4654b2ac2c3b3088155fe06782132afe0b82ac1c2e12b0355f416d522b8b465582382d22b0e0955fe16d81752afb1894131557b87ee167c336870aaaf305dc1b855778e6e1a82a9fc3fb063654faabac4f30a8155ce35a83708713099c1c45571819e084aab7c3b3014555b627485da8bb313a42ec556b82aa0dcaab4c17f06e1559e2d0837690df1a2c43755658b46558e38c95618b72175a3dbc7a50f6d557e43587ff0b8d557608092de90df21bc38a555b8ce649649b482bc8f330cbc13387990f4a0bbaaa1c6d9065e550aa99c4212a65556620d87132aaf4884113555582b6082aaa9d27b06a155461ea82dcaa9f13cc28e554d879e0b72aa5d271248d55260c2842eaa8f49c438455458f8e21e2aa1d3490e2d550618f953f883a111aa9ec41d062954ee2d1944caa731b6438955378e3254c2a9ac5b70bad54ce07e93a2aa6316842eb552f8c8a09fa403c80710f154b60678218aa570b6ca94c2ad0ced549e02793f2aa4b013412e55238c3e097aa90c5a32511406e12f825d0bca002c9504f258b460862773d01b1e4a01a40338ee69e4b406c79280651dd5406e02c805b00ba406aa8fc05b092a18fc044931508fd159e2838567255600ec3ef94b0a6bb078c9ae528583b2141c01d928508c9547630f951b808609823ddd4e3068e1eeaa8cc03d29c64a1c2a35517808e06440fe82110b21545630e882aa46701c49195513829a009aa88c63f04e9052e0a58338aa1f182c017873f0e7a1e0c91f881904a6520c1f682a328053eee7dd8088a80718cc02d948328060cbc20882f30f4a1e62a29c50b28a5498e0399262aa1b20eca85c6330ca954263e0879b0581541e01684a1296154160248260aa071f044308706aa0318a412f54ff886e0f82a75c62b29d5539e02694e6a82f185ca0b54fd8b7e48c2a7dc00b04c553e6026862906d6098aa7bc8050a6953d6025847086130c2c18454f38c5653c602892bca9b70bfca6d54018056015ca0054ef82920d940c754ed86ce098aa75c05108e953a630e84af27ad50de0279436a9cf187ca72c36504c5538e1a3861504a5538630b8462a9bb18dca6e54df895e196aa6ec02b02364c5aa6dc12d06491eee3dd83a8a9b3516439e54d7a9a60a0c2f2826329ab0d5c17b827ca9a70b2c1af825ca9a30b141f04303860610cc19454cf80560454a66c05727a2532e98a8084a9931c743a380c2a98f00ec1a28252a98b01941bd9402a98718a413154b7807a1224a5b8252a98315d42a154bf87fe49a2a5ec1af02a552ee03793c0a973187c13054b78f0620dc9b2534f89e64d3aa5ac57f0ba952ce01e861729620d143f1873104a552c62838464a95f01b404c54ad8d96148aa55c1e3013152a6036809ca94f18ac13154a587f61104a51c3cf05c11d2e3a58724a94312d432d549f808a12c404e549d8c560982a4dc2cd04c152660e69497a6c614ac394c7290fd550260a280a500665022a4ac06d03ce0262a04c45128124d8aa49c04304b92136979860b1099524601d844f028a496c9f4548f80de0262a46c78304a5522e2e092e0a9130114259809ca90f01ac04c54858c66515aa0bc03d08ca094c2809416a90718cc148827488c300ec230541f8292507c9ae5263861a498aa32d46526094d8e0339362a9031a942a386db102a1f7aa3fc5c90f8a207aa3ec8730e290c2618483e0a8f716142c784d0a8f34ec49e854778c324f82991c06f2645146e28d92bc8bdf17bc33b5475883e111aa39c6cb0a3951c62bf851ea8df107c924546d8b424bd2a35c2e70649517e036945ea8d30cec1da5467887e0ca2a32d2ab0fd5518e3b5920ca8c30da428e53d5a7aa1f620d5c3850a5a06aaa2fd42f013151762d0851ea8b7170c38d5459a6024cba9d3c63108fa18249d354578c121952a2ac60904ed4bde01b92f6a8a7184c2325451806e118a3a8c75101d9513e022939aa89b0ff4217544b883e08c2a24c37b0fb9511e05780d4a88b0ccc0a9544398b2069c6365441807e0272a1fc06f01394e6e30e8472a2074e6c88147518ea21c92a1ec5810ba91c7e318871e8c230c04308543b88e611c43138520a87316ec11954378a36490a703ce051c0e1642a1ac5c1046550ce30c865aa86301b40e0542f801e0702a10d22304491aa637f86a90df911862838460a7e7188c23953eb8afe161c26853bf818a009a9ddc71901454ed6439922924b1) (q (ReplayFast.packedGroup 6 0x1cb411f824112ca23dc49183f3043e56ea396c72d1b1e33846a0472d80ae148c0ff872d1b06362c6bc8d232cb218bc9e285052902113c05287e317c2067c397472d99c234dc69e8d2f2cb24f14352872c99c3074402b8115014a524473d8e832cb24f949678084940316142c585430052588c6848ce719c233ac6718d1b089e4fa42838145014a017c296875d14021c72696cd2d2b893526b3480731a9d34b65838e2d1a5a382400580731a92366408981151aca34da6cccb071c5a38746cc8d2d1d423a4429584951c1a00bc0e8805927bd38265838e2d1c3a36646968e0d005e3a840e8805925463ae47048e430e7a021424a8e909c874c0498f8e909c132c1c7168d2d03fa044c7048d49022a34dc714c2d501b1387610085850b1607fc03a94292c69353e0968e089a5b0a5c6df4cef960e33bc6968e292c4934b667e8e431a1933be5838e1d1c420b3c0268049001600a402892cd2c9e536c6778d4f1d6a34b47508e631a6e39ec25081db022a53347484d2d80ae596414c8d751a5a396472f81d70fb2045498d564f9c3a002cb2f4e1d9c3a343467b828f19f93ad673482991d69353e6ac82991a9d37de6fb8cf319ee0a1c67e5647859e19f26b2c1fd04063592a30c101027138b671694611a191cb639693ec9a93356414b8d489b3336bc14b8d98ab8b2c1c6774e49859e19e270ece492b8937de70e8293051a37da70ece1d051237f2b12ce63052e37f2714c2991c5138b6b128e2d05123832b12c291052e37daae2ce6305223872a30ccf7051633ca724c299051a38b2721c295053233ca714cd0d05263832712c6452865382610181ff05fe04426b2c2d501a5353631282d704c12c1e6b294bb1b862c1c6e582871a9926de1008203136a26dc0134e01896e02726b2cb071b96377c14a8d4d9b7e34a46e34b07960e071c0f481e71c02353412292a32c9e4f04b128d951baa376c6b28dcf1bde019cb234e058dce150a6a6cd4d1c0238147128e09160d38960948dc69c131bb40f381e9038e52246ca8dc31baa376c6b28dcf1bde019424396469c0b2c1c2c785851a9a134430c83db07a212d432d8dc70c820ecc09a831906513806035806f1c0235366e38d4d1a5236fa700c5850b1e592c26c4d7182521342583cb07040207fc6ca8d6d80da06ea694c0431c412c1e6948045008216142c581950a8215f428f8dd5160e376a6b4c201040617e42fd80269a53371c3c68d2928f535366e1828b1bbd34a669481351b8d2c1e6b28b071b9d34a6b2981950b0a15f42c580a10132120c25a805500d601bc2a094610a3e35b46b486251c42098416b8d291cf6360c7488b071d4134a611e86331a9a34a47248e43281235c26b4c58b0afa147c2c281950a8235a47008e05160e38241458ea09c0b3a441458e049c0338041458e7a9ad3360c1458d689c430b3cae24d6d8b1615f428f8585032a15047148e251c4235b4583c52b0a0e073458354ed8c5253b2b36c82509b159ae245847ca88304c4a20566980e6597e966965eaccf0a24043564d8402080cb265665a9da098cb31c3650a4159862da8226acbf163c2c284ceacbb167c1fb870aacb748942155659894612ac73b56578f9e109aa6ec49129b9592e00c801b0c82592a92dd25b02cd20f624a883cacab0744295951eaca7188c02284b108e55896b128dce8e1b057c3865651808207bab27c2010406115c0228026ac9b090c02180269b6b509c6da564b8c320f5c2c586630c021bcc37686b2ac9318642f7865aac8f141c3945645a8a64f146bf564389ce0442b0fc3c907ae548cb0f804d06e1349e017802b1a4d5906293963a913322742a58898ac7f189433b563d8a0a2512b1dc05d08fd58e62738140ac6f115c25d56358a7e0712a30c20103fa15f42c5818b28c20622b19d4cb103558c63178654ac5b0174149962cac5f0a34b16c1db011158ae322865a97ef0df45fb562985d60df462d5627a616118ab12cdd50912377ab11d62300a2011467956239a02010c70056218b5e0ee2140c2450501587e100820304c2090c2f58026ac3b103421547298a521ca49dc561b86ce097ab0cc6230c421472b0bc5972b31585638186690b21584e2d280b3015616441e58218a95b1664aaa4187830e52b2b08c1b70372009ab07c5ad03f216643e2560d8b7e06cc119560b8b7e06cc97056098b3257eab03c5992bf64a2c2e456058b3257ec94585caac0704743adc75b104d58062c385810a850ee611382c38eea172215fc2c307720afaaffd21f2446106cae682270d06037c26c54078b7a501c26c55fd89e64e1e2de93850a821b3c0ca9386abf70fcc05f820ca61f02dc06f813c8e1b166c35e870d261e57e6278854f0a2157de3459194abeb05dc1b9527b9e32448414890fc86ab49ec1aa55f38c4219e42fb86cc86a70efc1a943178b7a1362189c317079e0c4aaf8c5bd035e150aaf7c17927b9571e20095c6abdb02dc09c55eb82f2147aaf4c1b503e5579e2d1924eabcb485438955e3816e084aaf0c4fb02a5577e20e8324abbb010404e55db8e3254d2aecc41d07fa575e1d995d68f5f0ecc3d755d78e321112adec5b508361b64ade55d587f20eb422255d380e609f2ae8c2a304ce0bbaad4d5a910cd573e34595cd883616d438a55cb898a02d2ae4c41d063e1102ae3c177042557163128260ab87) (ReplayFast.packedGroup 6 0x86ab0fc3eb2b8a10ac3e687cf244648a438585690b3e57c45b2561b8d6a0dd239cc7390fa9585e2c384ceac270c44ad18314ab3f10bcacf8218abe32ac49768b1eab8b10342048bc6ab7f0124a5c55a58816556aad1c0730505567e02380d6ab27086421780472685564693283b6aaf33edc6068c69194a574cab9c26720c9556e2048c60aab3046c7c2555581ca089aaa8c1a7044155269f28374aa730f8493582ad0c0154b6b2d92eca9a30ffc1ab94d0aa2300740e05241a482094aa83c0b70241538677b906529bf01bc13e54cb864e423aa63c32b211d53161ab83e0a96f19cc84352578b36495a6c7c5a51b1d52c62048758a93b491ca4dc1550d6a148aa48c5b3044d520e194908ea9030124a4d4e29880238a2a2ac1a728a716cc112544f82fe148aa0cc59f2bf5505e92c859f24ee57ea9f6c3a7076d4fa633990e2a7cb0f5417153e386b60b8a9eac2df05c60aa419453af8f421f329d5c401085d4e9e2de84d4a72f1064437535d87ee556a998cd4f2b450e3e244838e9a1300e46844cf38c7e33ca500c4a114014c6e0fe9612a6070facb0b52fb80b658ba97cc4952c591fa603187e8a59f185ca5b52b1893e4f5267ec49f19f94abe24493a6a547189c23752818832567a6aac5a51aa934b62d58d2c99df1854677525b80ba59aa386c3f10e193eee27d95f09d8f13ccaf54eb98b6a556275ac4012af13aae1f795549d4f00ac7dd4ea18c3a537a74bc03529c13a4601d94b09d0f012c9d5433184820cc2153c23f054d1e5611f87948e4f08fc39347c388a61f0a260c45309811e9e22987a69b0716d46c14d65882a359268dc3f71a353a0e01e94e09cf701a4a884e638b36569272fc4a12789396601d94529c930794adf4e4380da4d72716c4032a5938a62d295489037019c40d4e1d883e4e8a706c75925f1205e0ff88169c130ff410b4ddf8b82356a28dc6270a353756028949c9b7712cca274db78836488c90f8dae9b6b107cb054daf8b6a36ae6c182251b4b1b3c0ca85429b3316ec2eb4d95a56e506416d4d8f885e086405592969b17060c10d4d8388361c4a6bfc3f70b3e1dac914820b2ae6491a6bcc59b02ba0fdc1054d658b6254e26b0c3e7084d357e2da9223243e08941bf87129ab7108408782389ab316b42e44d55830a1b2c2904d51880656426a7c0cf2b8d15be2d585990b910e0690f87150e2215bc1c087c09a9b100410b4d49814a00cc92d4d438b66066c1124d4181fe04e269ec5af0b96135c40e868324464b7c06f8226908710544214d3b8b8234de07f92309a671724697d2d50e2534b62a5925e9a4f1b2cac94d23a5c6172a68fc3ff2aa20dba68dc59f0419345e106877310da1c2a689c07305090e3e018860910ba18c43049365006220dc41a928d260211942a7963a871b0e3c1dd838c9a1b00bc305885c9a1314241a581669a0b016ca414d01a51a1e0ca0b451b809e146a67ec28f28a933de036814903c60702679d363275e5312677c34b04a533ae1bd827699cf373c6ed84871ba92bb630b8aec99c706646ca4aed807a2bb2429c06910a5338601e861725f52bbe00d933095db118c94392fa941725940ea93970f0d28060eb92ae92cb185ca6348f791ee284c0ae8a2a91ef05940af8a0a8e5b4c0c23e45df8c12118a2c7d2930e151616404870a83ef07dc6e343db876206fa10fc0491a9907de6f181f7043e0f6cb238dbf0512370a1edc58514021cb410f86cf0dda1b941ed8e21059e002cb0f45858e5a280474b8b071c4a177c753858f1a9215f42c2858b1ab6120c10f88f71a4e25940e88db4940319144dbc30104fd259602b8d3b1d8e0454a6593b891ef1914710800b05051cb66a4872c8bbf07f410182d50bbe04cc25c804b01b51cb62c785850d0613622efc1fd1c510f6e7088ec705261bb4734421f843e19146a4858f0b0a09fc18084d8843f2c1c684857d0b1633dc2ef8ceb043e339c0e683db19fa37dc0f8828706f6388432e96230a3e141c57643db99d6339c68481cd19ee16142c586ed0a86346c1c2852d03da2bba10fcb070bbe33ac67b8d0907b616141e8858b124637dc37685431a3618f41c2852d043e26dcb258d130d16317c0868318843f2c1c3768d1b1a1200a40278d01043e23da2efcb070bbe1cb46fb8923809a3882396c6ed03ca1cb247bc6f32902345a396c5850b1607fc29f81be8bbf2c1c2ef865d1bee1bd468f465d80a238822efcb0719ce3424680821f0cba1bcc6fb8e2100161b9467e8cf7040207fc68d81c506fa18f429385de8cbb087c5838d0919ce00ec2278cf7047a186468b86130a8e1f6c3ef884b0e5a1bb468d863d0d4a4fb4414834b0cba3924679472d960e0f241eb8df706e20b3ca91421f960e34242438d0483ef378c583820103fe34b412586251c420b3c026800b0052097c19d81f7043e588c6868d0919ce182424f94b10a0e1f7c3b092ab27d233ac0dd81c5038e4ac210fcddf0522370a0fbcde31a5a1894167825f067633bcb0d8e2100a201342918029001601241258b070b0a162c70e8d492546150c500872d03ee35646aa8d431abe3544b2c821f27891cb66d78da51ac236ac6dd8db70c12541c28386a527c507de02b81f71d4239dc6998d7f1d56596408a81c9263659120fbc1f70a5a3ae47438d8f0c12541c10fd28127d107de0fb81fd03fe)))) (q (q (ReplayFast.packedGroup 6 0x1bbc8374fb587fe044c562948b00da026441782570082084c1b98b3307ee1b2cb278c1d10d610c46bc4fb382260ca276aced51f660a647da56e187fe01b4b708098ae1b05540f8570ba2823cbc1499100ad63170497096b124615c2614a904cadc3095cb7057078e2635fc439570584ce0e7c790570389c22efa1c6c7b507195c063678716adff01d496656b387fe0f84b59817b26715bf61f08071016157c6154830f24f2037c34195f12cc15bee12c8d1eadf301bc14156f784fa574c03a8230a443488494056f389061952b4ac68b2aaa57c691095cc81bb109406e55e3abc6048206ec40f07d65bcc1c9842b0fa21d9c3e792290f9a487c91196952be2037458296f92dee01f460d56f999625b9c5ef56f7872632c46b28ddf19b606540ee81e12dca33642cd96f58a121c22b79c0dd2cee1c6c85156f18a0a468ab77cc7504ce32c2b76c5b125015bae9c79494a4bf153c92f56e983320e2ab39d58b2ce55b9e2da92ecadcb13cc6aa56e3a7d61502b6ed40504fa01d42a25673aba6134ab0fcf1d05163dcaaf8c0dd0e3637ccb4a908f2cee428c20796dd0fa61e4c3e792290ed61f34911811307d6593c8768b05183601f478596e32c3e59cc5b28b1f0b6a57c2b39c66d211e01f485182a91bea0ffc68d80b705c6092ca68829f060a193cb3956e38142120c6fa82b30676108492a94d106b2418c7f88615007209543c392b51cb242d402294950f1a08c2b4ac71b2d29586e0aa961aadc301041b656df83820ccc0a4836cadbb0edc21683e915620e745b256db86660dbab6cc3eb0e115b5e0508f0aadab1b3c75c56d3879a0ccc9af9230ada306542a256cf836607bab66c6cb06e55b2e365817f06e55b0e32386e0ad770ffc9f2836cad6306b49af42b1856219aab0bd6170a815abe26590cc840f05540bf820b040e167405f8c4cad430f3c17140dd87620372b4ac113290536be2798daead2737d4935569184ce5a52b11cbf501ca2e523a9c06b00e207b206ec75302ee100406e83eb0226103c38d842d0f9a1f3c90f879d24525a84b4986730e16588cb4856939742360cb3486cf0df1492e5d09417163d1d4e06e924b07d6103c38d842d0f9a1f3c90f876b2d2635943a996252146357cb5756a7a82e2d92b48c7072d220afab4bc1b50a895a4612586b52be9205e91082248ea75ac45c040ef849258d206ed24b0e3603bc20783eb085a27fc06e8bdf081e1f3491185b5044a065490f8d830d9e5734341966101be487c65894071aca336a06ec0dd102e428c1cd89ba81df103c1f5842d0f9e1dac3e6921f24461c6c1ff82b324960b9c07790a30ea60e6c5b28bc7137226f42cf96a71a36082c2da96612b9a00cc05c822501c61a1415381450e551d4e6048d5f172903be1f5840f085a1f3c914964f2d3e0ffc21080ef06e235fc0b588fd2d9503be1f580dd08420874207842d0f9e48a4b27969f0fa61e4c3b582a907fe0acc173824906665b2c2cf96a71a361c2c33080b7017219b417182a704961d4cb48962d021e03bab48c21d05ce040c077839b196103be7e7811501de018414d40dd8842103c21687cd243e30246b28c1f021e0372926c40f2d85205e1ff84212b8e493406480d10aea15ec40b9697004d4a9eae692a72cc158960d98ddea75f49dc68d524b82261c6ca658c7507d6103c21687cf24520ffc38d924b2b8e493484782cd0b265a44afa524b881e0fac21687cd244655543e7921f0e36044cb12924b2d762f1c34590a3275e0df4388562587fe35fc5b283292c4a2cca925c3eb081e10b43e792292c9e5a7c3b583ff04920f341ea83332d96167c68d924b0e155b2e207842d0f9a487c5b288ff1aca2e049af80dcac47164cb1156c98b26493ab63c703055a0f82364c3ff04b21b241b756a18802571c92685750b261c2435a8eb52bea0f34b5055558b6a5552b62c38105dd1ce639c811ead8721844368d5f2471508e0d89422ad8301ac04e56bf984a505c5a756bd8ce60a8c15e56bb97be039463a524b816e19b492556b9963e03945a756b78eee1dac92956b5ad12494a9d7c40b05ea4ebc97556b387fe0f841b6825726715ac6a0c8c4ead5f2e84a0c8b1ead275a4c61b535f82164d7aa54c1f5295207bab56c6b52d5713cc9be56a98b3e1c2ab53c7cf0f9a07e46bf832d0f815a9620b8226ad4748a438556a1a46201249a153f9821a4fe2b4bc201066649521c8c59f07ee5a5c10542ed85da0efc1c841098d921bea081c10902055a7e12b817b06e53f1e7e395d3224d5a761cf9698a923039420b9490ad373ee4ae99066ad33099c8335697a4ee491ab4ac0e5178d5a4ea0c8b64ad231ad4384568f8b4e1642b46c16f0302009ab45d22504415a26932842cad0f4894216568586e637542915683a44a089ab40c3d5078a0864acf801501560a0c18c567f881610345d7567dac224b8292bcc4924ae3362b3dc0b71a3559e603a92a0acef2c141ce8cb0aceb099c1cd9126ace743a486f869521c52c2e58581a71575040e0818026ace305ac013566f95e232dc0cd8bc6acd31ad43659668acd70cd435956698e0e1c24339859b1899597e0268260acb319cc624564f8d6a1b2c38492470b362dfab25c59f16f5591e385964590da1f5c216466b898619aab1ac333004d58beabb87d2ac5b26fc1cd894aac4b0e6c8b35623816e) (q (ReplayFast.packedGroup 6 0x3be4833829121315c5e27690ccae1f1674b875105a6a2002c99e4f0f836250d2400cf0f220a200479d50f181be0472787cf0f05220a5c8785715ab1644d2b89c59d07d25c3e0ae820aae0f0a2c833427bab961a44013827b06315a461259690adef0b341b656eb8d220a0c187435d87aa0d7416e4fdd9fba2b72b70d54d08853c3e787828b1e3d5ae695e94f300960b6ab59c41f08893b5632486928ef71decb73426dab164272132c68b169d037676a826d04ca107406e8ca508422f440898c0d2d662bec03e81990e363c2cb759014ad670ec476ac26d04ca107406e8ca508422f441e68113181a3b5457d807d03320e7c80496e11df13b56132826d083a3b5417e964ead371604b35c0c901693b5606e826d04ca10746068ca508422f4420383cd07fe1c6c83c957921463b5414790ef16da437c3728eb4ac9f1c6c84749878d964af23afd35f286914c61fb925284cb037466283af04da261c3af841f04fa537c03a82650a6205dc0f54fc789f21b74361966a8e4b1c9c3924ed58b6a5c1c6bf83851f8d261e136841f119650743af80a320f641941be828f211a1ba4842475f84da107c21b88cb0ebe09fcac594052ba609f4a6f864500ea3b523afc26d083e5074136841f119610dc1e683ff20f21d7c851957904ce0dec147828d21de2ebc4c390df1e161b940f18370abe3099c83c4817883616d440b95ccaaf341e41be90a284db03741368cc4aae750b4ad182309f672e546048c1f0db23ae2136c3af04d93ebe20d95f084db4a0c06e826d1f660ebcab996f71f5d55ce6348bd101ca55e27d7c0dd2ae631a41368faf01ba55cc60656238b82587e9708071246155ce1d78fb2a9c30ffc0c080d10425467604c8fcb0082084a814c861243e35927e6d0651f6e0bac8444fcb807e02627bdd35f04613b6676c8f7b02363f2279bc5750af21362132c26504fe501413e95d30c8a01d479b8bf518c22b745d7807d073e06647744f379e6e3f2c0728bc729c22aea12cc3ff04b13f1e3bb82249f6333ec71f82991c9914c6132827f2b16501413e95d30c8a01d429896dd2e393cde60496231f623f1c1bf8fcc8a635c6446584111f960394b5c94072ae61a2c5f2921f2052467429887149da73b6476981171e6d3f2e76c8fc705323f2ab0bce3f1c360a3467d55738b3e0fdc1ff876910c2494c68d964f0e16055405b83710cda0f5417040b181624d4417054e180fa0e7c79852078b7a133a7e8c267073e449a7d9c0dd04da3ecc1ff8441181a41ec132827f29c2191414c90849f670ffc2208fb318d13f3e01f809a9f670ffc2208c0d1f5f55cc6524f2fac3e3cba76dc5bd2c2d09b613683af1f65096612c861b06dd3b5676a94072e393b5676d971901ca501c3458be50db2481a136c26d04ca5014ae9827d00ea3f3c7d794df04fe191413e80752ba65014ac5826503e63b5456e8c6100fa0e7c77c4ed5ae323b540728abb0d160e7c84e4ed59daa3f44b4d569590e635927d7d62318125a6c7d78fd186fe3f0a7e7d6f704d93b6e76d8fd105323f3a396c06b0e5a0262b48c15506d952be035809d0e5b0034088426d84da1cb4465875f8ebe5076b8c8c608ebf044c3af8add175e01f4838c39f0332402477c9035a71e52ba3afc75f0822419c1cf8fddad2a2aea7dac4ff0b211cb6136872d1f65261e2da841b206a08941be877b8efa21e46c1472dabaa232c39681ef02aa05dc3bd8c61175e2d3c20d85b507ee494c3b49223243e357c1128d83070a419a3bdc3ff2e321d7c8338dc51b8640141bf90770dd25c4c837472d91965a442938113032a06bc0da872d0ebe261c6308baf083616d4112877b0efa1e4c43c8d830d9e0df46e58dcd2d663ed40fa8ef906b60a248284fb580f2078c7da837320a21bbc14590989f6b092c1ae941d053d1d7e13397188e5b0ffc8338dc320da1cb47da97168e5b370c3969067038e078c04e97151fba120c2b2880d10162124980875f2e1e0dca3afc48306760b3c1ae907120ea1834284875f0d7e178423f9068ad235c74b8c969104ce370ab8ecc6118f62ebcb8dc5b3083635940d38816ad230ffcb48971904ce419c6e2900506fe41dc374906f03de5c4e14a971320995c665e39711882e5a52b48c3ff2e225c540b58e43038a01c4b48971794120b141f08cf1051a3712b8ac3ff06e20db437782c507c237146e6828f1bc15c4619981c500da01c47da9691a0ce5a447dc4fb583ea0d6c504ca0905260a348264a099dea0a1c77948cd919a0a3c1468f02919b41bc14c8ef491972fd46048b9508225a52136cfb304da306c65888cb1b6a31ec4c389852baa1b6446690a10dc65a7cb5848cd930e2614b58969f0e5a1bbc371828f21b9232e1ff81ff04ce371493595d51b6a1cb4b5885fd0be6282437086d920ed1cb683382572e1e5a7a136c2b30676044c4658add17ea318403e839f1df2419c050948b04da09ac241806d013200a412b804520a2424430b82550e5a424a465c1ff1f660ffc7da84451836232c578807d1dea33c477c82871de60b1478083e103b20d6c76f48cb84ce5c4477a9067119623340408299052641bc82686e9059e41dc83690710dae1b4c36c85650cde19c495587f6ae270b141ad83e0ae2301f4b824fb59f660ffc0898fb5088a522c036809904ae01041b98cb104ce419cb87d04d052a) (ReplayFast.packedGroup 6 0x5ef62de8db690b308f442c8272af770fac38557b980964d0abdbc6dd09f214fabdacf391e76124c79a4f0fa6be3c3c01355f982be57e2bd9c2a307da1e5abd8c3fd28e95ba619783992dd10d461cc83508e0f48a438383418f3a1e5c1a082bcaf5f19f4b2c90e2ab230e8cac88eaaaf5b4144bb8d77124a55eae00f801902210e2e1cc838aaf5319b416f57a7a4ea1f3a358c6b109f60ce28dbc31b083a0fec8db42f988360be21a7c32f069d4e2e2ba938aae97103cba544fd89fa1acabd2c6fd05ca1bfabccd7990e295e8e00e800f01a95e8600e80d4a54f488c90f92a6aaa71af42cd815f2aa55e7e1cc834cae6b16c4b9a5775a48e1b3cbba579daeda49dc731579987ee5e62bcdc3a327ee3aaabccc87310f648e6bb99238ab0b107cac25797807e0352bcac5e50d255e4e0ce9346af235dec3e6485f892a18fc42f578fa43e4a02bc6c419082a3182bb1c6af2ec55dce1fb9772a68f105436c93471ac95e2e0ab81610e5d5e2634186cf0e1d5e1e206842caf0b0b6cbc1c6252ef15e06154926905ba5dfe024977d8c3e098abbdd22303095de60218262a36f0aa493a88730eee4a9a17ac68b236d0bc617a83bd05e15dde34b870aaeeb1ad437c57738ed648a49298349248d568e32295a2aee30d2c923576f8d8e1bfabb6c3ef0b3a05941054f9f9f3e5062ba1c4f32e8549d61fb859f0ed648a493a52a788364a9abb5c041031151562099454a4eb346c93a870aaed3190c37057678ed6082aa53c051294d5d963b687ab06995d8e0078338aec31eac3bc575faebe32041d28af0aebf0e7c1cb8ae4aebb5d7464083a119495d761cb839b1911110e20e831b08855d6e43584311d555d66007801701315d5e3638600aeab0e5c8a0575385c20b7402494c2ae9f16d4112573f803e004406a5707ae0e4262b9dc45b08ae1472b90c049008e0db2b40c1191ded59deb9087ccacd30f9c15e542faa0a50bc06b42c187ce0b02b30c66509b1593e005818aaa0b005400580d6a4af16d420d8224a497106c6af5071807e50fa0c2c41b2cc103760c2929101b93eceb9d804306d9081e0bb82f32b8d037610380dd02260cacb274f9fa4ca3582103c3af040d0be621592252dcd081e17c820701ba044c55d832b20f52aeeb3b8ca52e7e2bea17cc20701ba0be45e38ba1172a2aec339839f1e5319f484d42f99962104c06e82071f3e0fd47948e290b6a0be40ca822524961dda17cc3f9030a1074222971b01ba081c2208f9f07ea3ca471492570d063ecc0c082f906b605bc0c0818501ba044c838810d020e1a7a838c3d50632523ca8283d50632084496d968109b219142de9375183d0be606e818503fa044c83882f9020e0f842bd959ea0e307f408990712a0b3cdc10c507181ae0abc05783e10b0613627d9c0dd0226084c9d593790aee15d42bc84d901be4d0c8388fb32e8201243779374a4af5734439924ba452495a838c0df2e863ae27cfcf9f186d3ca610380dd0226492c7948f9f01b2541433e86731f253e7e0898ad317d23e7c8384207840e493c2ba857702ee2f7c0f78195083616d4112877d10f2360c367853f19b635946585377807e4ddc04e420781ba492c79484130b6a5d4c0ca82250eee488c3be876b245221e46c186cf2e9e03741fb82072cd20dcc0fa951d0df55d4e06e97531b06359436785451702505c627575381ba21cc90f876b03de081cba7d74f1685081e06e83f7040d5d462048426aad71ad4ab5574f8ed250645bd56e38b7a5b8aba6c19d03322f92ba5d23b0e295d2615795caae8f130c9a7573da6d21c1aac7d58f070d555eae6841b0b6a555ab9dc36d2e8e0982b9cc6250cf15cd636c8716ae671a3c3488600ae5b1a0cae6571d9dea01d41874383882a16d46c1838304495bae023804906e53bd6b7583149de73c0c77a828b1de55a9eb968adcaa0b54146244185830a044c06e97329f3f2b4c03e8be89db32bc403e8c08830b0ebc0c24ed39da63b6408a81191f3d541605f8b7aa4230f9c2164185a4225ce40c2871b083e1004b9a844093f74d0c109469f93f627fc01345398b621b646b2854f09e2067429c42f3ae8e54141b6418581ba5a9c0c2941d08320fd415186730d165afc34f886105e61c2c3d285691fbb21dc9404185ae722ebc06e96a70ce6106c1fa871b24225c742de97491fba5cecb9e87770d6a0612ba4ce09249e495c2bb8db710c15cee5d7973b15b95d1e1b6862906e15d1633e9086ae871b3c2a456d38b825b4aba0c40103020dcc0248212ae7f0e7c606573981ba5ce408994ca830b48a438585930b3631e40c2922eae7b0fd4339870710c2488cb9dd6e718c15ce605197358226037419256a7ad4e3092b93c7790ece0772b90d21f1b0548469088b7aad8b5c9c385469f8ce61e6c41f869ead7f10643d096c4a423167cb9096bf24225cd2b9bc40f08595c9603881ba85770a8c15d56bf81ba5afab91c5bf04715c8606e972118d25c8c61f572182260374b5f9725083e0fe4b90573581ba3122b99c3272c9d5cc69289246ae5f106434582f2ae5b01f45fa572b883e48c2b94c4e102411a7e41881170d3d5c9e2b48714a493037c924572581ba5c449255723854602fca0c876f0f3e20c2b53d71117413ca6b538c369e430a548964f0d9e423c3414a8f28ae430c94220571f8b1215ec28f5719919a))) (q (ReplayFast.packedGroup 6 0x331abfdc5590a962be2bfcc40f1fb95fde2cc859516ed5fd62d6840f07d64b92896c05122590d761ff835cafe728342ac8a489a6716b469957f188020604bf7c04b04253ed619983d9066a3ed2be0c3eb2c395ee69ff853eaf67256c05f88eaaf5316bc39d8222af1b11cc0088600a97b0ccca5e5757837e054a362d2b72ead13d636284f4ae0f5c1c82857578a3e0dac28e5727801a002c088553987fe54e2b8ad0cf20da0a3c84b5671808e59c2b5bd1d123d2125c7b156a9a0a20ae484d53d9a7b2133ab40d0cf0c6242e2aacc0412ce2027a7c6c17b00a53b5e76b8ed12ab23e32b37c1a70585556608a8efe9da3045c08c8ed0a98b010c04e47758eea089276bcfbd1ef2046c76b4fb79f6e5a0484042c38b5e0b0c112513b817e2c62888c40d2d0543ee02196c0a1e70d7ca624f498b56172278bc1ed06ca07ca788c06519d53c3678b8f491e220a2c14b8f0c9e933c5c14c828f1e193c46788829121e53c5e78b8f49050e0a4c7864f49a2760a247a44f17a22243ec1468f16aa9305ec0b5935ea25b0ffc025804f2a913cc684095591ded3c7e7989127225a0a6478f4f31acde3cec1478f30acdf0a44146915eacd306cc2a05645850e413ab1ad7b90a3d56d620081fd2a2349acb1a83e0a8fb1ffc2e55253a4a20eda7eec3eb2c8a5b625a1c5cb0eea089a54fc57702a50ee62d7840d07712a4e2c384d8937b0e9c1ce8a529373156454947398e720eda4b5c0152a211ede2d28e2c8f3303fcb06474b802e002c0c84717882e07ec38b46c18d825d5a187c9bd2b590bd620585b507ca0a8c940887310f61e74bd987d72cd20cf42144265919609941fe82f517fe2a0469b8bbb2a82106c2da8c5519020c3c190896a861f2ffc62a8c81185e0c3c3d28fdc85eb09941fe88cb05ea1d2ca9f8a89065e296c1cb841514ee1a2c1338389153e16f43cc8a4b0b6a2d0c1c3819924a51e6620f87b685eb09941fe87991a6e5504bc683fd2a8226e45ef8c7528fa0bd4a81c39719610bd617a8cb0a8fb59bc2da81fb19620cbc4b3826715a606641c38b438f6a21d494049bdaf1e1e6a4dccb9518122fa45fa81fb28f91e663cc826492cf10541f697c08f33232c52d8a6b049a0ff4bf488cb14d619cc33e91248e97033c1908213251e0f3c16d834d85c20134abe426584ca325a187c68b2ba10996132956f069a2ac43a58b65065e2ccc1cb82650f46554cbc98b7f170216f42798799083a0404154830f1dea01d42a0479996662d944b58b4e8e970d341328b432e4e2cca1a6c2652ade259c3cc82650f4634dcb3788cb0e9654fc4b58baf069a2b724b5c68b2e291d2e15989b9137a2f1c3a591b718c1259e132956f0f3209943d18d372cde259cb93896b1741259e61b8673049a56d23ccc2650f4634dcab78c09172a0fbc562815b2d6e5b9a132c7a31a6e0c8418f978d2f9e5aa44b38b6516862d3c13283ed0f31259e3d18d3706420c7cbc688cb12ce5aa4bd48c61184a0e5c126950318495ea63d18d3706420c7cbc688cb12ce5aa4bc695c3186e0e5c17a56a9af9e2e545f48bf5181251f62da868b065e5ecca3e4967af1a59bc4b38b1f16ca2d0c1778b4e92cf259cbd4496b869a2b4a4b3d6a912ce2b741a68c6092cf570c4b3896b0e955ea65ca8be917ea0bbc60455c38d160fccae15761a52a07d2b93c24d2cb256d2b54cb9517422ebc126935d85464d723d1c8cb15350d36197815b069a1e8c1449726aa070ecca81434d865e0fbc0ad96e72ec20d32929ca2114ee2a2452d82f587660bd23d1c41b03321e8a3a5c68b07de573443988790ed61df468d9253030a02940b08157018603a43a555038ce6540aac7c3f70ed648a468d96a9016e5ea269bc5c1083e34da3d1d58f2dcd1c5e91187b30f820884174838685df1a2c2da81fb065e1054bd982a310e61ddc3d18717044a0e1417757eda4e21c2abadc59f2eb64962bf5c32f2f655fa69b8952504255d7e339870cacdf5d7c5ff8ac507323022585cb0b2cdd5f9e1f592269d8f16947634a0b8062282abf2c5a504315f5ebd597d70c015d36bed972496175d34585575daeba30245ff839518195f8e06897e182ea084abefcf851dee04547db5763ad8e5d8c13157dd80860262bedc01d002e0442becc28720a95f5e577802102215f5626584b6afa7189c3665735960e0b8a9a2c14f0d5f1abc19c4389882a1b64b9a934507115f4613e94df00ea07aabe7c1f903f62c7abe6c57727095c568cf82672e295f2e31086ccaf9348ec6b257af87d60e54731925110c51ede9709231032a037c1c387b705e15bde0bb96f72b8d5bbe91a82f0aad31b2cab45141872e0bd613382f52b164502b3ec1b500d607caa0ec5bf2cf936be94883249197232c06e8c969197232ca0e8cc5081e0f9421687cd0f9e488c90f9229196235947318bdf19b633642de8daead4f0ed48514d8b8b4a100c0688d8aa83b044c76cd08f25220ca2465d7af07f63b64a9f83b32d66428ca0e839711953b66bd7953f18363b64b778f0a9db35a9c76c868b04ce43a4ac59078addf537cb779078af8f107ca4557c5882a5cd2aaac4192aa95a661cb9698abbf577c2225503a36a56cc88b42b587da0ad41a3833d2a055c9e20a85b503325c9a3d6c7ad05421e7c15e5727ae4e0892be1c24d209d5f06345879985461e62bdfc04d05b5) (q (ReplayFast.packedGroup 6 0x1ba457491ed1a3f179c574861d0c32187c30186e50dd2347a7bbd32904a5347e68f8f759eea12848e74d1f9a3e125425091bc9a3f19cc78e8f771eae14146708c19807a347a2f3cae90c3a187c37686e91832179cb2884a123f930663748c19222a187c321911f050e452260cd1150c3a187c32186e91832446414396f922853066574861d0c3e1bb432186e9090e5be460c511595d21ba437691b10c3a468c24391a6a21b0d2c7fd4f4da0a2419c1448ef898fb00f412a4aeda22a4434282910e95d3117c30e86190c3e196430186ed0dca1ba45748cb915da2fe4943839b18f92bb637486e50dda196430f86190c3a117c65c83eb0c061b3c57683a1234646e48da9117081e113c35c866f0476568474187cd0fb6487c41486870e212bb66018395234646d488b867315d92ba665c833b0c063d3494392b518060e9c57452b587360e7455f5287a34646d488b8673007a589a7a6c37302aa57d4b658ca708123d34902c3eb2d69480eb44920c9e9b2cac5b8839b1e9a46c28f9c54b0add471620785b1235b5794c035149adf2453a7a6d6f123713d0e7a185051e993cd62d0851c9e673ccc2438f34a28305542914f678b5e172c96a8d828bcf179c7ab4f4f87fa5f9278cd6b301460fec1924d2f9a5e3c647a582871e5534be6978293051a43f2697d113051244f23c3c293220d119e3c38505256a119a60cd84922920a1c8d347a38b5a34ba2f3d1190526468a22fd43f1832187430c861f0cb2179c30186ed0dca190c374984f0ce645043d18f67014246b43398afd152201f47ab8f1d1e9e3ddc01e850508be0e9498551ad8142481450d808124053d9e051984b06423114620855b159d1e8e33987a31ece13b48d68c410aba2b3a3d1d659235a1e8a7b3cf67238a137462091ad86424a1a7b3c0a130aa3d9c82a8293235945063399853228213b43d19855238b41548e291f3309a00f4282930b08cd615626e84e31521613682a91f3068e46b28a0c67301466134190831f1852308c8a08c32b0a74d64c25984d09d24eecab085790b46614c18d8c4518525e7459e5853a77616e419283fb2bae0f3c20f82e30d26441426c584f8dd218648715805826a028aa1fcc190c3e196437686e9287e6014b28d1b12ca2447aa1fcc190dd2187c37691b1223e0a1c8a79191287e59461498f6ea87f01bc142831f0cb21bb4a149651287d6016050911f23620a1c8a7919100de0c7c1424c198c3a186430f86590bce1bb437286430dd23062b27c0172c9d5b86a2081f4a50f0fecb705205a406076c25091a2a4073d5c8fec4871ec147b624591dc9a3f4a1c2334c19a40648146078c1b182e165c26e8d1f0aba15445608c191b6a13cc2d68b8f300a147268fcc0f183613748fd911f23fa46c48f68673068e13b45f38bfb0642347a902d2050d7a61445fd5205981e306c2ab91fca407613cc25984d17f6305c35e92030ce62f9ca9f8bf10d261a2c902584fb09e303ac28c3f9302a1112c27c5db30962b0460b855b09d22b040508a5700fe3dbac26d8152ba9612e2d0984ab00b15d4c02584b8a3a15fc2eb5849a236121c88c541d883e5072706c3e50ce63832c23c19908260b0ac22c5a1245d5866006800b012a5d829f8d6190cee1c0c9f853c78a624f1c11258439d564f1c6a15793865e5e4ac20c4e525e95e46bc883b6ab2f0fac339959724214d261519349250156a673186bd2b5160fe1f7820ab07b01cc964582f883234cac0dd81b0946125c8b454fb84fe09f42f294faae93097412f800b0bca0a0aaf5c5a52bd5343614b8d0ca5f300bc97c555188265542838c12f20e15bee1fe96b2ac97165cb2555ff8b423662677c03919dd52b61f794ac89fb041cba44337866e13f2158c68f0561500e1489402aa1f0a44a8747e580d21f9269ec41b1a790e0620a8380aaff16d4aff5543882a550aa89c4032afd50260319408a83f01c4a0f458f8b2e163a65dcb790a962dda579d5131976156457955138aba155c57b4c57882a315aa39c3e9305d4f6630d96fa97db103c20c8beca5af16b496b85c8830f1b2cb9d818728e6544c2914c018b7a4f625c5cc012e362e2a561cac30aba15646084ac39586155c55f4f539ea6126c7b4583ba86e0db2c1cc3f50e1160de1f9820c8b0b16142e45831b06227942a589e0b06b05ec12b836c9f1b095c7c656cb87625b2ac19c0150016036ac18c5510aae2812c17d3f7041952f60b594bcb05b165c2e4582b8c4e4af2c14c40d1a85609e3b58d1b016e0ffcc12c2e107aa35fa90ecd7f1a360f5490e5309881a4c22b52c0e52d49608e2c1858d09a960862de8540952715fc54958059b6e4a923bac7750b9526e6c0289b8b03f29642ac8a0eb03b50a429f581ba2de122c8bc5819a25a11c2c0bc5ad25cd3cee79d8f3309123cd2697cd2f0b9560561e683c306dd604e0bb81f4803b007400780d6829b05340c5580b8486602a879c52908f1200640090f31c9a33ec1488e1aadd75bac99e58118b061634267533587f24cd2c07cef7210a0a4483244f5866a13d28dfc4a3237d28661ff82cd301d26e64dc8a18b01f0dac109580d87d20832c05c24705b960262ca8cc0b00f0facb9b58058aba155c50e580380ba4abac00ca170ab22a32a5ec4fb29791d8e3b181a8afff4adc23787230c4e0dcabfed7f108e15feebfd8af70aa6) (ReplayFast.packedGroup 6 0x58f60e380992c2f04d4b0b40058a5200143945617808613ac098871b075e6162adfc06f292a04ac09a8ef529bd5396a0a807b0df550aec2b8e7ea78b074ca4b4ed58a4e33da767c05d005a0754044493da6021c0c380893d0c02192c9978e229d7f4f3472c4eb198221af45fc4ea380860d940f48e9faeb2063a745c28d25f9364e7118e5b10ab01a442a4d538e060c0476a4d319a225bc467d4d278e0658fa390cecf1d161c846c94afd809a5392577ce67053234422f0c07b1bc10c4609a80a0830f0a4471b407b8622139c188807b0bc2160c2c486cf0a7e187c38187010af6090c32b860115de0084009977d030e39047258529140a141c2828d7329f2394a2f0c07b0622349c30f81430e061c042bd82430cae1804577802100265df40c38e41067601e472a86e50dda1784a148e4b1ca6585cb1e45e195fa392c7298d9f03b6184c28285e095fb39b47308da30c2614140e885e088fb397c3ed930124b5118e0a18e811d523afc76480310c1e4c7c3f3928d0a8e3a4476294f91b1101eeb7883111a4e187c32784db02861c0c38085830af6162412186570c022bbc01080132efa061c03d8897128201f445f86a1107e487cae6891f2cd227dcbe289ac80f718dc341805d08fa1f9c946807b0dd21b947458eb1278a3b3a03dc5830b1214fc2c6858309b213949e98025002600844a08afd0ce227dc44b869f13de152c03d84631cf12bf67188ec3051a1bd473343119a4e050c6988d5306225bc45748c0f15220f4c1e584ed0c6e017423e87e708a2160c2c4807d15fa575c29f86851bca19c44ea8ccf19721f8436891c48623187c412807902860f741e9942b06222fbc749d6170dea395a5f7c68b17dd354e30f88251bd134c6698812d1b91349e30f8d271d26354c6884e938c3e16342c184b52a3a20943dc90fb09b11ee61ee83cb0f71354e681860f1aa63a4c68e86e91a413a4e68c8d030c3e050c38187010b0615ec2c482430d9e1474685853f0a0a14a46698a051b53195c3004d539a06050ca7c8ce91a161bcc3728cff1a3a14a49424d278e0619da0a1c1431bae33c43c5c4951bb9050e02181432efa529c3c595f51d251ee6098813505c11e2e0a194a700865df43c584891bc11e2eafa8e7c8287050c03585830b1a134424183dd07961e2c0508131026a375c74f84891ba23754b2982e08f17050c035858300361c0c2c6870104861e2c3dc8e930c3e349c30047b9828601b46d4806f1c4e01ac6a9808b038e0cec2c183d32b7e3a8c11c828f06f6294c5c480e50f711e2e0a181c7067601b40378e9f09263a8c7158dad06f60a3c3c54ea3890615ec2c495f52cce53ac22496629d3f37840a1806b090634c62c685830c3e59b2693c64109b1050e241814308ae17ac2f995f50cb63a8c74984871cf9050e2418043013a0f742c681431a4e510409580b48287010c241809f038e02741ee83cb07a60f642c48243004e050cc2d8d27288204acc2c833b2ab2054c0f38fb31dea0b84be896531c963a7c7138d311aa639cc6be823d00c2113c2838d489d3f121c7204d278906010c04f857b0b123a7ca538d2729d53a967478ea3091e3a92c2dc483026a4adc74fd85b30ba3a3c2428e9eb0bb12642438e8cb0b739cc73a848d1cf161661ee83cb04ba098c31282e0b0af5bc472058538a524c129d4d3a90e0619dc727535580ba4d52c27c70129df192c370540f809a53baa00d40f10591c862448e58832f065c39053fba9b24fea6abc049059a04949a147e58056125ca85885d1076071c0ed87430fca50040388d568c0b181442e584d80e21f92c25c69521c1612624b805b281d5ce64168e60ade31c0cb78570b8e061a5468896f1859e5ce2b5acea3092e342ab59d6b31a163a3c2458e78ad675acc68184951ce55ace24384a11a0d599e73084931cb9594636f853eac4f375c2498ddcabeb57d424484931cf157d6747849f1ce5579638187010486115c3158600ab7f18c43198e269d4b3a94b298e9ea9c718243038e84a98b01bca62543f8c1212249b253c387fa084a995c5050c261afa994c5290c761b6a985c35b0295120603385330901413677982970522413238bc40d07ca0cbc21387170f994b5634584d6a3fb138c07291fca56b10342d792e6a50f0fd4339858ea3fb16bc2cb8b42a3db16bc2c751eb87f649d2574cae92319472e3e787d523731dac91487ff0327064c92351b18b76107c97051498072185412a4849850e33ca2f0d4970a5617842b186bf10922032292c06d0082149288fd11f22923d828d3c78329c51e2e3c593c2a347120c22f918d8c86196a78ed70b051a0a1c78e5149a37a12848ee511fa23e3dbc24591caa23f121c24a8f56a23324dc49c83951265445e0179666a22b0b346ea4fa783a214ac2b14ce1859a56fa2f3c63f2655119e37486ed2145117e22f85e715d2187430f86030dda1b943749849216a121c01e91a723ca119ca71445f88be1ba48ee445f8dd218745748d1f239612148c8845f026a430a22fc6e908be179c68f8ae90c8618748e5848519c21e0491f919106520b9c73d914899c31ba437286ed0c3e18742f391cb19c2447c01e916729c64632670cd1f0bce186430f8ce1026a04bc82a91eb04a23e9a670c6e90c3e187422f85e723960cac1598ce1223d347e30e86e91a3e472c3748d1f1ede))))) (q (q (q (ReplayFast.packedGroup 6 0x11f4001865d1d29087e10f80030cba11f46f2421f89b61c0c00184570e0218ac1b38cfb0bc211f400195e50c5a529c0a18e4f043e34ac01587210e524c5a390c6411ca23a4ca6e45e188fa046c727821f1a5511f640a847d0bc2000c6ea866d07ba0f2c40082e109b61c8400195e5294e014422b858d0b060f642c4824309a21a4403581230156044404c92bb2a92508c0a9447d8006136c23e95e49003136c00195e508fa000c26d92b70b1a160c4008d710979200600194a709b653cc95b95e500a2050c1e583d9100212f4ab492c70dbe523ca2f8dcd1b2e37844198dc4908b191cc08481580f2136c00194a70676579495b94f310021a5c25e86410c8619147648ea91cd638d40ed88449003000c31580510af61624b3247b995fa1482394c07907ba0f7c1e988011f611c8626d98108e3f4adc00145e18d36343a2a3ce5d0c86191474e8e8b1c4d061e03694aa8007000c6eb407b8a8e49fc9784003830e000c381858d0e02160c121872900f6187c3208601002652e434984d124c60c1c08783d31f5e247a03dc7290e3e000c03d8e4d1a4e3acc30781431aa638bc3908d570f7234e203dc729102a354c0018d2700f616342c1869b1c620a4468885e109a120560018d270e521c7c0a1872124c6205497b87db26024cbc34d8e30902b498c6958e1b009201ec001829119f601ac0918e008f734f34a28471f8e061c7c73e861f0f7219dc73f47b98e3e39f40018e750e0616342c186971d0239043208693060e1342394c00330211c862c693568e3f000c73a8e412de21a6c73f45e1808601ac0948e008abf018c9fe447d8c8260421b3d3253021061e0018dd880f7000c4a08143181e1c0c3808243096e187c6d440038286377400185e10c6201eca7c8dd125e2503441a930126c6358c0c38d9128524cbc6b741878c62614a03dc5e10c62000c6ee807b02861c042bd858904861474a7183671d0a195441a930126c6369c0c385091af61c7c25d8d03263e58ec7448527127a118e2f286e0830f3a142c4857b0a3a050c1e583d9182212ec021871f1af6118c0c38e5a88c7525409a8dc886cf17840018ddd071e16242bd851d0c62050c1b385050a0e34646c6871f25e236e441a930126c50d9e2f08003028618c495692ae830f0dc41a48bfc8007377403d81430e02000c25d81871cfa343c02e84630c5253e4b8f8d850d9a28040eb850706ce07c43948e651d760a34a148e2e88c701ec0c38e7d0006343c0188ddd02863adc2828e5f0fb61f7c3f1930125561d1498f8fa71d7636c4a148e2f25f639943758ebc830f000c0c38d030522388c7208d532de23a0434a8e7e830f157c03d80030e021c840c3862929f20d9cb8f86cc830f01ec6ee80030976157c390857b0b1214740c3866d0c4a5bc457e8d311ae628040eb83b32562516c72b41879bba16242bd851d00f6000c25d86310abe1c842288143030e394c727850513b633ec3048e5f1cae19bc3ed86eb10521a9472a41879bba18c400181871d8211f468841879bba16242bd851d00f6000c25d855f0e42118c3dc81871a311ee60a185051999118e6a984632e163452231c6951aa63b2c37584628e433ec467f96f105222bbc70f86951aa639aa2afc63100f6377400184bb02860a641478d0319f2157ca7c971f19d2141c666455f9a060e4c68c8505278a33b4a1486fa800701ec2af94f90892378439080031aee0a3c6b78d732de218446c386951b111c8603d855f0892378472d942b051e388c72086110d2a3a02001c14300f637742af84491bc218c43ec87db2602000c39086e31ce11c86c298e6e8007050c03d8ddd0086157ca61833b1bc21f643ed93010fbe1d840ec93e700064ff22afc07b0abe378238fc06d00860f2c2bd81e32fba4bbc09882188abf37742c4857b0a3a010c0a1863129c6157c742871f26c636e43909495026a394a390c55f0e411c7e0a187e7251a3a446c6871f0e4339b41478e371ca65bc43088ec10d2a3b1238fcafd06ca3a8c31287b92a49157ea0a855f0e3e20543758e57028618c46ee93630fce4a342c4857b0a3a04d47518720902b37740a186310b12160c0ca85410e021b843238815051e39ac71f86952de2399a40ace1f1c4614149e2471fa82a16242bd851d0e3e20366e2828f1b991c7e0218ddd0286203440a8d9d00d2367c09a8ea31ac61c7c3ec4815808601b40f3949509ce027a406cda7292a04d4720455fa82a538c6ee85890af614740a188150abe14142848e891b4e35ec6c981e7281d157ea0a88150b0637742c4853f0af61474021807b02861bec6de852919a61bdc2af8da72c2e52522afc5290286157c406880b251a4c042a380012771157e2c185890a7e050c2af93289b7b36f4a4a81351ca94ca6021814319a656fc2b1455f80da36f42948d9f0abe1bdc2e1843f0e3520562c18ddd0b1214fc318857b0a3a010c03d81430486065429593630fd620549948505292e2814b1e8cb30332005c3af8be0a6533a2471186a5070a4ca2a0acddd0c6216242bd851d00f6050c037941529ca4d8c3f588152c7a14142848e891af61a94994837f2df2396c2f28afcac7b14ac2c185890a7e010c0a1949719a61becadfd63d0ded53962c18ddd0b1215ec28e94e3282a14fc037804300f6050c1ee83d329ca56fc6de8da70a52141466986f7000a) (q (ReplayFast.packedGroup 6 0x165cb6c886b10da1ffc3eb89ad2ea20e6c4a389450b56262e2a585c8926b2794c188f4892230fac4628935081e10b422d845711c657ac4d98c11137e1f343e789112452398c4c54935926a0fac4628c11112e115c22d89e711fe57acb168a072ea21f3c9148e63134622841d88dbd812e604a49acddb1b7a0e541cd89349b7b16b41f58dbc9bb716b42cb83eb084a231460883b11bb65b6435a89412ea21f3490f95a70d9e380638d86f892830e6c4a04ddb90c221b43eb8d311222102490f845b0b5a357cad386cf0a7e4dfc2ba924f11a1244690f92230762238c0bb85ad2b4e5b3c36789110a8a373e0ca85ce9b7b5d443e6921f10ab569c36788549b63573448f48e9918a23a26d6c6cd0dfd257e339895e9b531c848064aef95de45da6cec5b70a81363620f94fc9b0f0eb499a4d27883a4c4a44bc8971b0e124c69384830be617ac22b865b2155361e22b90a51a4f225c243849f1a4e42ea6c2c5a30bad35c62ba842e9a571c6c86c48978bd6120c2f9865b08ae42a46b890b890fb45b4245917690ab116c9c24775a15242e42458f008d3f16bc2098774889b17e42f588ef0cee3044695844d0b4a15d424185f30bd6006c2fe86cd0dc61bc4377833b11421a7c85c90d121ae425c867867110aa0a0c836469f88b614fc4f7854b13ed113669585f90bd623bc33b85a50906113422b869f215242e486890d50ce219bc43e89ef0a161adc7f482111f1e1f943ed88290c765a0437490d68d3f16942c98c11004a006c00984570042225c34f89ef09c61c7c2ac8d93042222fc40f95c72452398c4cc4d2b8bf217cc27385dd2836040434948ef918a23ba673c421246130464628c110b4623ba608d2f509ca276428bc457182234ac67385169a57375c2448d271bc1145e6958d851a4e145a6c2c45908b617442e985909a57304468ad0c1090e4362608cc1108ae3452462c8c508ae349c69590a52156124c8544d2b918a349c69584871ae312248674d2b918a349c85d849f2171349e24185f30bd6196a68ad0a5091a42a2676cd2b0a6127fe11f82410f2d233e20b91fc918b27644628d151a4e27fc6768a072f3a33944508d71140e0814012801308ae12e404b88cf031605748004d719a4e33b44ff8a072f3a228427389d899db27fc68a88c519da35c467289ee9ae3430c2e990d899db34546768ce51bba376c2dc926099db27bc4ffcced1a4e27fa69cc4e71ae1349e462859f1b26345422b881f1a4e361268ac8c513b20fdc2cf81f9089a30446c384e7124e21f444b8d390b5216f42e08d150b96163c4fb891f103a19c43378f670836152c27886d10daa58843f987f501c21f0a69cc8c51822249c2cf820508ae364c40f876b245234e429892470b4e27bc2848d8c9b2716b42e54d8d9cf239dc9304d1588ae16a4462859f0aea34542e5881f1b0b34e44f74d159b0e231460889d908ae116c27388a12f3a281c68a973a9823361460884570ba2174c6e88dcf24c136260aa85309b0f23146c2c457214d231646289d89ae311642e08d3581fe1342698c40f0855249e012801b0026008434f48c5918a249c3e78d309143228406e89a29a63136c4ff9359300e272a493c4570ed648a469c8531248e27bc69385092151231626d8457097216b4462881f0ed634e44f78d791a6923262718896913b16ac2d785a909b6116449384d101fe138c44e48c589b6115c25c859f0b9234c46b14899918a28142ac84e311322322462c54b0aa623142718899812e22626b1c9f70aa634d627188bf012e225a698c4db08ae34d44f78d311a731dac914949d0a6134d669a83f70ed648a40c94d3589b634c6439845908b64e14bc492069a5749dcb2e4d278ed648a4298850b248d33b622b845b0b4233b468ac51f1a1f1ad40aa839099db115c22d8f3499d34ebcb2e4ce58a0a141c1c84c1188ae42d2577d18f0a664092333c6630cce0c52500c615007a3ddc99549db82be056c597498780de4b62043c057023212a404347e9814a04543f4493d80b258ca422d81b1e7520ce1fa86730b2e1c2a40ac31b23d51f9630794508a2f145c86790c3091e42e2390c721201614b485f47218a5614a4809471f8bc23f8c2828fec8bc3142428390b08a2f145c8628493216d145e252848d2175144e24293cd1d05087e310846f0a2e144c9f886770cfa174433384ed0e360c841fd8d948287198cbca86768007087c6ec8003294e050c3158051130d050e00181430c562bf42bd85890a4253c20a1c00329e6000caf294a70676050c280871f096212bc3908cff1cca39847368e5d0c0e01742f08e6f0c96387c14898492e711c86001871f095e12c41e594a707b20dc40b9817f0a02579431681430e42191c3258815222a37843f28d191a16341c68a8cf90c0e4f14147885319da613467247e58532192c56081db039e3ab47478e2b1a6a36b430387e4902b000c38f84af1c9a000c38f84b1095e3ec4af2862d0c56050c67d93a91c8a000caf2862d02864d52390c0030e3e12bc40a447d83b6377210fc0032bca087c26d8844843f087c390847d0c9e000c40ad2c7294d1ee61fb87592cb9087e390821f000618ac2bd858908921ee2400c5d50e351ca674c8ec90a523aa2390d4f30005178635293b926761afa23ec21f00061c7c2598de086cf1b2c1b8421f86ce087c7224367843e) (ReplayFast.packedGroup 6 0x4c22b85cb09b6215468a89e4804319fc46280211166239c2a9855913a62744b728ddb0b5a263c35a83f10b2e1c24430886b24461ffc22c85ca8cff008446c89ca88b322fc22c84db099e16f42e0867e91b3165cbfa48d18b32356497185f29193518c40f48a981fa108418ac2a9063a0c522fcc3e50bf119fe01088b3122e3a444e945f9874610aa2f5c5bf19cd145e28b85eb00421c6c50245178a2e17ae72b80210bd6270c69c8021122e106c45988bf08b2139c90384d313a6165c06f85532c4117ae2fc89d9117e17ac27385dc8bd7170c33f8e2d0bd519fe45f84e709a6040406f85ad11a117e62e088a88bd717e42f5867f00421c6c71748a983fe22fc6738d3912ee103c47485970d1637a496b92610b4a1e1a2f9c3e91a6104ce1498a0a804304cc2f983211822249c45f88c90b5a008449688a911b1236e06f8fcc91b3236446848a9826622a42f983210bf217ac067867707665292454c8db12be304449388c90b5a172c40e921f0be604cc45f88a92502557448348a991b6257c60889270b5a172c40e921f12fa4a04454497d91b6257c60889271a7a04ca454d22308b222a420d957f1a8616f44c1495f9822165c49348db826617cc45f84db0bba38b42f988bf09b6134c08080df08b2133c2d488c911a3234446d92210309232669b85f38be6304449388c90b5a165c2e5881d243e4a044be45f3826622fc2f9801b050624b2498c31b05b50a062d69280804b106496a4021826622fc2f98021083a0c6c15496128043009400d801300420a02496c41d063649e246cc0df117e3f3446d48b7819e0b6a099c13311b122861f9970e8f0f225c45b445ba2c21e1c79e413392be304449385f90bd619e422d83fd089a279c26d80250036004c01088a10266035c73f93c3031e0ebc19282ff04c20264697892c8267304449385f90bd619e422d844d13ce136c012801b0026008409a831f026609844988281278634bc1d7818e914322841fe89e71cca139c73f4e6588b60ff422689e7004a006c00980211cca4f0c0c783af266a110420f964288b7279c74985a5251204c4099845708b6228428e96370de621c2749c5a507fa0084acf4e918836350a745cf2f05120a5c8a947af8f5e418a742d10313c327841438f2091b3279c26d8c11124e16b446c492d9ce224b2740d5df0145236646288d89cff22fc0108f372b3d39f620c93489cef4a9c9524931925a24c43398e758b5a4e5a6b1cf1d2145349eaaf883293cf30444938d2713ce13744ec49e79a4e17cc2f5865b0bf217ac33f895f1a4e115c8ea91c313ce47ba693c5f90bd619ec6938c11124e232445f845909a6481c22b84b91822249c0948d63210539c62d692869c07000c7058e030a0a3852732c0130042049c06b49ef87ba27ba72bcc11124d2786893828b22bd22de4f08559116d1c3e2d6870e9ca3105426b4db19eae36c47b04ce781fa339a727c3fb2b093906bf695cc9c7f10349084e2f92be438a6d8c4891ee5349e4af90c693ef102c21649ef80060b724c5c097027d08260aa80b70411247e1fe95c90dea5502477c31b1a4d22fe34185f90be61a4c47792911b6221e43be87ff1822249c2d6845708b6247c20d8225032a60844fb8d43117e57ac4f785951315376e2d2973a9b7b0ff42204d5f881a0fa42164d5583aa3f6268ac09909712826c1492252c3927964f288b691b34a1c46c49e58aa62792503c59907d24ad2502c4571a2a42d24f3c48913b1236e46288da91a3231446849bfa5c610aa4d9c16512d926b620b984293531b2ca2749a3aeda5624288499d8d7a3fb24ccc6bd20bd25b638f8fe89297597493895cc928f0624291494589163c0a4a0c3f10eb2398a48dd2511cc523fe2df966891eb025c0fa48e3a4ca082a44ec41f2b6d226694585cc9087106496b47af9e160a2483c45fd89c6172a226c89d13961ebc19d8c110be617ac00d80130bfa115c22d83b304c611344a588c511fe57ac50386cd0d7a427c82f8287049a422c83a896d06364a82226c8ef0f5e116c22b95eb0b5a113435e89ee889b210c3d7833b0bfa17ac22d84572bd61b340fe859707e237ac8768709089a21ac93087ff0b7a2262421c3b30f5e0cec60888970bd617f44f388e31c12278436686bd213e4354c188db51352246c4218d5f10c2398a471c89711d11ebe3d788a091bf436485a85071fe1228644b89d88f5f22744e588ef118a22844cc83b3249e05dc22681f50f5e55bc04b83cd083a5bdc19248d594123d32450c3fd07f2237a44ec89d133223d41f588c5114223541d0975111c524d640f8911a452398a47ac3eb113a228447a85971222115c22d95eb11f6251c4a285ab1cc6202444c48fb87420eda47acc111346252c1d09751137d228644e8c1108ae116c3e7922911de22844d195eb1cc6281a450c8ef0faa1ffc3e79229113a244422d85972db21ad49be88990b562814731899c9133225c49a84570b92172c26d88990971227648888c51822115c44e88ff11f6165c2d588a10f9e1f5491487ff2db2172435a854b289e23d2450c89d118a23541f589ad07365d4244cc8993061227648883b108b6355445089b30d6a05dc2cb8457128236f42d5889d140a1c7c2e6494187d6209c3eb89ad12825d426dec4570b921c7c4f748a18676304444b89e71b7a22824d9c91107d6))) (q (ReplayFast.packedGroup 6 0x35f23a1c8011cdd19fe0098547010e093c1c782450c9e1c0c380867f0c46180432586fa8cff021c2a3860b049e18bc327867f1cce3a54760863126ca0d1c41b88350f064c0437d8253000211fc293984e8cff000c1ec83cb010e0dbc2a3860b049e20341c7862f10321e2c1a4863126ca013c41b883510761e0c980874304a24d8c6e68013048a0d1c97c8d3f1b72346403a814903c6009c33f809a9033000c1ec83cb010e0dbc3178bf8901b0e3c3178547010e000c1e583d91c16398430582951d1e4d9441b878325e63604a1b836f10be2fe21c7c62f0a8e021c1c78e790006382c73082950c16249c747438f8c5e093c2a380871bea24b4305838f1cb639cc14a863126ca20dc41a883b0f064c043a192f326c64be46bd8da70a4a340a1c7cdcd0c160a54a8c880d12ee0e3c74d8907103125de3058d07124f4d9441b8907a51a3a0a406c80d1bad206641b9631131d203614a94b30c1618c49b28837106a4a349809363103220348388d7290331e146cb480da8a234923c2c14903c60104680462f8a8e57d42a3824f0c5e193c74796b51d4a1a547548d531c9518be2558493094a341c74696531d2a18bc34a8e988c5f354c722424f8a8e093c317892710311ca62d6886110d6487c3ff87150d32172a317c547010e000c127880d1bea37343178d0b1c1638ac39492fd120d18be0018cf11b82076c6868dd687530e54ba84275813a1104274871a849f151c0438df5049e24b44c182750a4a377437183a91c7235bc317940d1c4601144bb43a99b9a09d4292892d1bba260c6b3860b25e607641a287850f061ef441b83a92a160df4249898f8dc63a72483c6e31d5d09d66ee8dc51b9a365c1bd806519fa3744022943712ed093e2a38087000616342c1857b0b12263c1278dff1c1637e41478907069214946cd806504ea33aa483c0031bfe37e41478e0b120e366c0e9837b2721241e0018e151c160f641e5836f0b1a160c2bd85890a4a14846b58509191a09d62498e06849f021c2a3890713b214941a48275049e38dc2848d6e84eb15ec2c483d90a4a14841a4800307960dbc4e98c8c849f151c3198087120e260c4c789d32a1620dc41a8783247e094c127803507ea19cc000827504ee56b4151868b07021e6a4e9c9d32be927664c1885f1d1e4b3c73c89d3808a4e540f1897693a30c7404e4907810e241c2a34983852a0a2c70f4907ac4e375c6e68ddd1b8a21246cb4547810e37d46f086ef0a8e213e427892c90bf39841a38eac909f260c6e6478b9d360d1c72e45479bc2151c6dd8de11bea151c37480870dde52ec3c585890af6147400183d907960dbc649478b87b2000c1e5836f1c06213c42f85051cda38dc3c58ecc90bf3984715878b1d5d213e72d8e230f163a22398c6731851151e6f08df5010e000c1e583d90a8e33fc67a8d0b112e1bbc68e836f1a320d1c42786451c4a196c688861d0e62340a427cd1d000633d467f8cf90f170a1c5fb45479bc237d404385468e53000c1ec83cb06de39847568293120d151e0018dc1112e00bc4e8861d104a196c32287290a8e0a4c1448e1e8e531e2c6eb45478c8a16242c1853f0a8e304c60186d90e523abc7378e39109e076c42f49d193a20a4c6e649d18b121bbc2bd851d00060f641e5836f1bd65acc75849c3873a0be24c1c3471bd50d2600189831bfe38541a48d6a93074c441a3834b1aed24eebce8bd49003000c70b83451b21159e34b965c810f021c4e141ab80b6445a043cdc91bea021c4968983087e1bac2b3828b1002249c40c831103ce07a46f88ddd1b2e06ac6b349278956125c74748199a16124c6834801851618cc32a8837106a20ec3c1923f0e8620046f88cf1273e0c440f38d9690030a2c02d802f1a0a445c40c82e702264b022b3cdf5087e021c38d85c30dd61bc4496823b1306249c4e88dc51be237ac6ee8d530d4a37a4400829719e201bc4c38311026a359c0e3949f0ace3742400c62f2c6224ec400883693a3274c71589d12d6a3a3a4e9c4930956389c68389d180de04d4a4f95f493071bc44c74087938637d44938983010e376434c8de8939704a496e49c3924e3782400c6850fc1021e4008e4d1c8e021c2528e4a810f20047238e4d000637ec3058e1b051618cc34186f10dd619547298e55106e20d43c1923f19de4e7c6b98d9f0a4a20ec3a18835247e20dc3c18e4d000637ec3058e1b0516337c67d802f1a0a021c40c825305460fd4a0148018b0615ec21f8800931f000c30586071c29260ec088d531b9125f62cf947292ef15ec2c4943a92bf17b433b492d80063702493c6f51be9213e1738bee8e631a9430a932b109e1cc43398c7c922f04c47e74907868e2fe2474c04100da078c04d48e7881a0fa42cc88d9ad120832462c3a3141122fe97592252aa922ce27192e6912f190c68f865a857f093415f48838026032c9df4787a0123be40e48fe08cff03140c44459aff6116228bc00f271911666648ccb0a9e2bea226d57f1039004e226801288af14cc85c402187ca568200dc4db28f9004e72b8517118a008400988830b2e0fac271801a802711646ed8012803716b4010840f25cd004e010867f081e16b43c385170036004c22b859707d6026425c84db25cd116635a845890ab165cbfc44598042165cb6c886110d6487c3ff85ad004219fc44b85170036) (q (ReplayFast.packedGroup 6 0x235a492cb07110e35d44928b0713d635de1d989389aeb2c1c4928d7512721c641d9980526b135d64438b079126249458383b3138d2c1e2fa85ed048a090c4f580970cb63a1409a9359138d27ae0fa83770022008c2d085a3032124964499567081e0fac2128925085227acad0911893d726241cd8932924b1f3c91489eb1cc62652484c47706ed23f633082a6913716842798e05245d08ae11588ac911b226c440859f3086104c44648f99a3223c217cc3e5074623e449282f9136923e61f283a3118a5e4c48648e18db20e2a417cd771cc5109e1a3839087030e042ce979d131a238c58389888703237447282e98b361af4bfc427791565e74451422f82ba057c46e422b905e091c121827711c208bc46e88fd131a1024115926b1bfe167c3dc94730cda02dc15c82e312a508ae47c822f04ee23f44c6840911ba0fa445588e1004600440c48245084225bc833936d04563ee417482eb084e0e043e648f984ee08bc45588e10046006447c48fd84ee08bc45588e1004620bc1238019049237341f0841f11f306ec4848199201108be1178d7486931e5cb2b422f91762384011801104ee0624417824704920d241f0822f02b63f82117c32f045e554c478422faf2623e4203832f09e608bc91798450aea23f42d68da18a7e150436781952b2908be27986e30032008c2a2853f045e06ea469c24504863c344694d7790da1f5c2fc43498b12160c6bb834902b61b8cbc9853f11f135d647090a2960f2c1c1cc839511612c1e455839d13192386470839707322292470c27711560e7c499482f83fa09dc011801903fe06ec00881fd031237e441788ad11c226241d2815b1ae920be0ff882f115624241cf81991b4120be12282431bee2c1c011801103fa06241238019072e37f46ba824d1bc238f441782e29bf3008c00881fd031222944698933126e056c1cc8d7484ef0044011824904860dbc1b686cb03150006305950b04ee20dc000948c99e73e0c7c38f8f1f163dfc7c88f89093e33ca6f5c7cd0ad250826f0c953114e056c46b4dd79bae41ea6eec1151e15376e88883b69bb3265435e89ea933309344cc4dd7848a090cb2290649ba3228c05f88a687170cbc1c54dc180e2506a6dcc67314cd369e08f875b8eb6172a54ac0dd1529368e742892a9b3f005400580d49b37596c1124d9793524adcb654d91aa6e1b326c7c59b0f89360620696872d4935f621093a29af710341f492169ae7066c2a982c29adf03fca1a4d6b884203f41184d67884234426a9cdb70f9908860ca82209aa30394b454d4badc6134c0ca8d498d06205a69fc5530b9134be1fe85a31e4a34bc217480da462587c4064d398b56339a698c4fb036e150a697d1b119ea3872692c3eb2c8d1cce2d685950e66398a083c2a90192041cae54d1f876207ba471c3e911c617ca68ed2230b9d34662078d1587ca167cbcd4d118b764e8c00992e09a1713942ed4d078ed648a4298925d0e11340e2078d32934716740b289a299ff0dfc1bd913299fb40ac1be9018913f232c44f4cfb85a619e267cc095011e009a232d3eb270900de01b846499eb02ac023801299e348c4677c3c304311aae35592cb0d9904668658fc302323c22675c3eb2f0d339e2ca85c899bf14c46a48d1a982316dca1249b7a73a54c2324c649136d004e00992329807004ca0e4bf7802658625f7c0132f192f56009953881df004c0774a0b80265522502c0132ec1279e009951093cb004cada49d9802659c24e9c0132ab1263e009968c8d83004c360498380263c3a4bbc01328451d7e009875e927b004cb99427b802609ea493c0131ef5241e00996b090bf004cb69482380264fe240cc01326bd040e0098102901b004c6c74801802635423c5c0132c991d8e00996108e03004c94a467f80264a5a317c0132b3918b600993308c03004ca0f458580264ce22a3c0130c01009e009802680b301640e481450ec61d0a267c031091624f20d5c05b2a1e06aa1efc12b2d810f7608c931687b30f6477e84871df50f66250849521490e3e2cb85ad0b0909d6278824f8b3656a210fc04508e1021e33f880d071e18bc12785470c9e021c6fa821f0df616341e5858307a60f6493184d11aa63ec4037827487b316342c184d9099e01cc68982ff0202527c7d8421f8026091432780030e060f742c6870107be0f2c2c183d307b2189ca1b93250c020db431686cd0a021e2c03a84d9099e087c9eb82e329b63ec413ac04504e91e2e001858d0b0615ec2c4878b052a381c9e28d9a8f1739746d194991aed1d0e0178059011119fe009880d071e18bc12782450a8e193c04380030e06163438085830af6162433f8e070c621d0c3c5833b1002192c30088230c060d249b2804f106a4c049b1963b08fe366c67a805500c64ffc0a481e31a96040c94e48018b12163400185830af6381c3a18dff0e021bec31394370d9a35ac28081d928ca158a3c5c24f101a19fc2c4858d0006160c2bd8e070e86021c2a3838f0c5e193c1e583d90f161b3c29f8c8f30761bea3c5c013049e203433f85890b1a000c2c1857b1c0e1d0c2a3862f048a1c0c3808e170c96180430184788e87000c2938529309e385a33fc087071e18bc00183cb07b219fca1b836d17f2004c2a3860b010e093c31787010e0609141c7867f0c4e1804a1b864b101a1d0c8798e5d068a) (ReplayFast.packedGroup 6 0xebc1b7836d072221c4122888d0dc6028a1c8c1550d6a0ebc00c8023037622140bb956f0dde0e44469488d911a229467e9020914b0e1467f9126911b459467f902a910b006401181e3037521c61ec82ef126e0f0c122824904860ebc1b788711d090bbe1ec841d11560bbc4a7888512550bbe1fa88ab010622341ec841d05de25bc4978985065e09341cb95b111490bbe45582ef110b099c1ec8245226a10d444242ef91560f6420f890105de24ca442c88d07b210742fd85f50d262212455c88d07b209141218955131224dc126910b221210d43778e84910b17ec2f686791bee2214345919f0dde466a452c5973071223e2d796a4911b0f6420e841f0bf617d42f693410cf222344818df7120922364ad85fb0bda19e42fa83d92682223c20e888d1bee25ba446c3f50b5e07ec1ec841d0d7a22344bf89af065e39f2446c5fb0bda19e42fa83d92682107444686732bee25c2446c5af03f60f6420e8407111a20cc430921f0e2635943678981114713cc9c2488f81060f6420e841f12d224a44dd898505de2682446c32f07e239f21eccdc907b1222e339895a91030ebc220457f89d61a021ecc57f0ce60f6221dc4b10a450f6644082470032008c12483d9075a0fe4453895507c207fc48181bb19c50f66440824704920f6421d83fd0022008cab781891bc23fc2440c57f08820f8c1fc83fd1102254c05188d704861c644b48955082a16b42cf8dfd10e6207c443c7150d2e172a442c2450486368a440c6730afd21fe339892a8eeb442489882891e7d15fe2fd85ed0cf2421a265c3b3013111de339896887b3371c1f042f991560594451427789ca4d62115c5b92a6d020e06a8719045656e406a822b070209dc49285ed0022008c2ff824303120be436680831156229c460899911490be61c085ed00221684a9b857f08e6147a041c023002206242f685ff0d9a0be404183d8870313ac9ac40838bda004400c84830106027c23a877485f317b42ff86cd128624cc4ed899c8457008c492801101aa08ac1fe81890e3217b42ff82f90b763644a9b85d708ee132c45588a3118205941c044cb9c06266c478815b07010be613b8011003e035411583fd01a6008c49281890032090c0dd82f908724db4455887f1ba23e047be83451f0d0be60118019124a06ec06a87190bb609dc008801f04560ff406983c30bea091c04c888105f25f7c08884cb2c25220606a87190146008c4928011031217b412285ff048616dca9a87cb1b2215dc23b85430dda4bfc4a18933114a276c4b6422b84ee035449282450022091c00c80230492090c00f88810312034c44285770aea15ec2be83e1083e10740dd97ab111a150c11584330dda4bfc445888684574db4115488d81aa091c442857d049215ec1f0841f083a5eac2ff85ed0aea364413b8011003e22040698719124a17d400c82f90dc21be4219888b81325f7a442d56301a9220606a87191c2d09de06a871904ee561c70b427781aa0fec13b85fb0bda091c121973f0cee0b8a17cc925111621fc446888484ef03541fd85fb0bda0c846fc40d5924a035413b888f2ace22c44c685ed0022008c2ff86cd031e0be44e743819bb23fb213bc27701aa22d213bc9250bda004401185ff031222043668277117623744cd815d070122ee45d815f11f3056c47848bb9fda1af447c488181aa2494ab3888b10fe346444042c190d221b43cf87d705820ef421448b58b460ddc449477584863bec76f93731e0e142c4cd43d98022008c0c785ed0bfe1b3445a899113ba0be60af899c823b0f643ba40d78b46610206acd750226381c06a8c110bf617d42f685ff17de0be445d40d5924a044c00880191c0e026c06a85bb1aea30442ea84db0bf617d42f680230bfe007c33b8bef11760704a1c92e101be0f0c203811d01ae567c6798946823b17ec2f68677048e090c17180b7023a1d5c3e992c3138d381ec208c118bda004423b85a10b46382a45dc9250022008c00f818f1c2a216c217840301ad0be6aa786e3182103562f6801101aa11dcc2080d50bda004423940d59c36044c008801f05f203542d198411c0e24e217cc9251aea22ec70d811305f216dc49280110032008c00f80d501ae168c201842f031e553c27986e3253a150a70dc9250022008c2dc8e1b0b46216c00c8023037655d44e388bb05f30be44ca4cf3848a090c37886ef1e1a33cc49591192d51386e6ba8113124a091400880190046090c0c48e0b0b42148cc2086ef0136381449f4e0b8046249400881890bda17fc36682771c06382a6bac1131aea385e2dc85a32a6a07f44928011004617fca98818f10b613fc21783cb08064b6c2c84d759aea38560118925002206242f685ff0d9a09dc70592bd1c05382e4e788f91335380e117896c84ef249413b88c0924b380c49f892502261394703c5f50bda091400880190486027432d8e049c07380c9a588ea9c07380c38c89c707d2103c21687cf2452491c703946d1bb1381e492893f1c061dac9148113048a090c298924702aa381c0fa86f51c09381e35a8019293e148c6ec4e05a09a3bcc837828920b1380e49f85db1bff17d42f682450486418c83c828b0512437ca508f0a884f418c8518345084d37f63b592292ee65eb26fdc5fb0bda100c6fcc677301537de3458673232935d62dc9530960f19cc48149eb8ce6)))) (q (q (ReplayFast.packedGroup 6 0x3744293951f038e4a742df853f09e64af26e8d08d035643741838f09051200bc85f90d72caa404c6e48da31fde052402d8dd10e7a02240e381c09ba342340d590dd060e3c2485f8dc928b1368e84681ab21ba0c1c784828921ae016c9fd430780d604a4a4441aba11a06ac7ca80ab024a3a1c6d141ab81be37b41838f090952046c34c81aa860f423409480450d32439c183878d21ae42fc247908d1ba24284a3390ee9ba30a2c3198849109a3fbc0f190129b93129c86b4dc7892a435a6e2d4b321ad1e163c287e71daa179a609c5450e42304a6e1d0d70c9e120c85990bf096e04d46e190770c22439c6e290a1052a4184694984a9b8b184487386311b8a01047f787d90fb64c049e88fc305fe537a6e2d48f292a071c0f49013292e141c7f74dc38c620a2c14790612142010c6948449292a438487590130a0a4d8ca4b87e7039a4a347f787e506ca3e5416694929b471a6c8704d778c221a648734d758c6250fca0688351fde4c040c39363202534c603887209a2f075c0e88fef19ea404a288c59d02ca1442687c45f2edd33fe37c91a30dfd33be11982310aea33ba67ec00f0016070267dc043281533ce20692111bd6565a673c40f0b5a5e62671c0df032a5b8a63ec09703e530461f5968697df0fa43e687cf24461dac2e781cd0415280620c95c293e7353ca8948c587ca231244ec3f911390b9632582e493df0e64bc941878082061a4eec5bf1a61110e1fd844293b71684aa749cf83ca503a2afc48f0abd26fe30b8c7c93770d2c8a442238b6a088a4dac61f2ef126be1e589ee934b000c707499d8006384a4cdc0031c310d061f68340856b0ae415a427b8bea09ea176c41105d90bd60fd82f492eb0fbcbb8497192d650ba4afc5b12a85249695c981887af0f5c7da48f980065342460c3f52d7922de00194d6916338a4bfe489f8c324f6242fc3b12ad11e3e20996e88903092442f447f89e660821c2d6cb1baa26a2177c9bf0b910bae1e18d3a84f3100c45b412d832a0cbc9a34001881610941738001025a34ec1238df51be609241f0908f0486418c21285f50bda17fc1938bd50806020c4ca88eb11e2227a096cdf31bea17ec2fa8247049200041f0812d0d2643a2096c24520f217ec2f68019003e0bac8478fc5022204b4866869719f6438a000c0010d160196122907904f243bc03283850901019680a847f21460bbc03288b085df090c831824520f2000400c802312ea10840dd8d7703ce0a24785406580ca0bba23fc27921de091483c837d090109e6000824520f218e412190630bea17fc13c847f0dc112064d288b112e20196000824520f218e4121906305ce0194877827908ff149c86c90c100d239ec3c787ed08fe468c24990de84f30a2c143846721bd019621083eb0486418c1229079080e006401186cf00ca23041be8385085640543e681bb2446079c785828924ae2402032c42107d6000412290790c72101c48680652d0e495a032c24520f2019413c878f0fda120486048b1848a41e42fa8019004617fc1778421038a1b8480a90ef070a26d429690d885df24bc0008dff219a1a5c47c90e2800322c487483c3000210dc4cd82ee800322c41e1871b0106000406a88e5124a1bd44af89388003020c19d824320ba17b400885a3085e38a400086f50dd61bc44af90e721ca434c3528a01257a42ba000c33b048641741229073049242741b782870dde1b8c86d90d321ce0df40008483093e50dc85748b1878617ec2fa801f1342267499686930e36108445880d51bf6168c1bb959e9163020c48989a5102e066445883b12bce249447249a18bf617d49a0499d8bf617d4996908e933717ec2f68df893331a2c1339156932348f4ae7411787d210342d78a07085a045cb41498d87d2480a4c4c3e511652616207981692eb1a2c4ba4981836615124bfc4e325a925be1e18247048623e4171812f12c724cc49f495f848a090c839905d0516436a4aac68b102d24ce12282431c0a1bd446a48f98bf6257a478c3f70b2e480c1a58fdc915b0fec453c245048e09246e190791b8a53fa392c92b07ee165c123824307f624bc18d82db301602dc3368d1686c71aec35c85e284d7099c135872481ab23ac499895511e223ac21280d50726229c1b188f8914f109445380d4910b1ad444248a78726229c1c9840f11f217cc45283ff06c21f3cc22922924b2258a453c59f115a102447c83ff114d25a6929925892ab109406a83b1126623aa4a9c2470492379c6f483e0929f1034acb48a7ab2e229a478c8eb11e20e4c499494781fe250e27493369267109406a824312661ad41b981550a6224de3b587cf300d24ce2cf97f8924b0924121836f1a1e0db2478c8eb124a109406a83b1084a0354121840f07d2167c47848f9881e23e2492c0230032070447583e913e62494207842b0f9a487c6b288ad14122432494c4091f3d24962dd842501aa23ac970840f078623e61f482490486167c455961b11c523c6455956b11c5237612282431bae4bfc46bc6f5211d234e1ca83eb29621c22460d57921dd20be816838523410eee41783bb2aa522ee1979552916b165cb6c48abae6210aa452c3e927ee5c4a442c155308921c6175912887b316b438a439185461a2cb5f42f98ab2339a117c22f05f22302117c22f11f2266a177c3d9083e0bbc1e182490486) (q (ReplayFast.packedGroup 6 0x15c830802b216642346708f9521ae1f9423090e112463fba08cc7450475015e01d80570e7e0216946802b1d0642ca02bc02d20ee00ac859803b006208ea01dc02b032e42ca016c02b216600b47f794bb1e1200ec830908d27a63f0c02b80852142065c09940858076418411694bb1e1200b47f7942702321bcc80987df21ae43ac0a287611a1100ee846803b29763c249e98ce11f8604547ca403b845a52ec784802b216600b47f7803b0c8a42349e98fc300ae021439f8741251a1e0c95581192142094c83092d10906435c85f85071f4e533480996ff21cd094e1498964810b00ac8598197010908b6a5d8f09005a3fbc0e49427202506ae02a90a0805b435c01694270e41046601590b30de6435c72f90ea805b00b402ac6f521dd00b66e38fc3005a52ec784864504fe428402a8119217d065e25090d68233191401590b30062122c846830125a2439c32d906127a2186c3f391a721d500b601690be81671bbc87740559bde37c41499061211a0134a5c977d05fa0d6c92a402da9763c2402e8483214200ac85990d708f61f9c3f7928d0e8a397c97c90eb29f24182015c02b1e1200b46dd90dc805b00ac784805509620464846802d264641da016c055005a1fb441d80b320c2182c241828b2a150466059906100563c2402a84b1219642340d58d7720ed00b60158f0900aa12c486590d7090642fc318802d26c6157c8098fc3030e04a484640b380aa00ac78484b121961a6c870865d211900ae85f802d032e4374129906129ce42846f7804f0606404ca139077051a052486b81db048637c408c8fc300e233d40098f95016600aca8f8527038a08b428c94f28233094c830819721ba00b41819013284e41dc31f90d7092a539c850828d10a6439c320908d19c23a847ca90cb00560462181c02d032e437486b825320c2539c85081db00f206540f990bf107a41dc9e0807306064232129c02f005a065c86e90d70c3a013c23990bf095e432c12990770512595431f901302323f0c0388da284a7065c86e90d7005e509c80981d1211a4f4c1834197805a0154241825320ee42fc318851b21d6435c0cb9061052e343441681db03a220d48509013260201d4b2093c8832f00b402a90d704a641dc85f8631090618ac0cb8afd29e601d48508501278a404a129c05b05220154241802d21ae42fc28d940121d508ee97d90d6832f4234016804f1bde065c14c8297214222dc8304197832e4b348734197a17e18c41228055090600b40278def21ae065c85088b720c208ec7ca8253202607449b193150e85094e122802d009e0524724827d05ce040c3f48fc28477435c02a8483005a146c875882d1a1a20d468b930127a23f0a0cbc02d03b63434830862b2902248c7ca90e10056181202ac0550726193c01694370df5015601690a100aa19548304055a14208ec83b80551e12094c1ef802d009e435c0cb90131c9250b403a85e5279211d42df85152ca1094e0e38d0d217d08ee02a8f09005e0f7c016943721d6181c02d823b038e435c25593992a1508ee84680551e1200bc1ef802d286e43ac303864f21ae12aca8588370dee1e0c21f946904a5065e25581d1157d015611d83df005a013c4c3931925b207a483b901300aa01ac0508fc3217e42342288311025e432c7ca848f0abe029401a8abf0fce065c3ee43df805a0f7c850865520c20a5c1458f09130e41da32ac62b15f90f7e016804f05320a541478f0920c241dc67d862b29d605fc1314039a1ce04d401c423d8c6242fa016c02d217d00e634c90ca805b3fbc86b823d1e1200e486e84ab00ba00b4850829926663b3a016c03921ba18c47f790d7047a3c240eb84ab005a42346f783df20c20144a7690eb0c0e142442e94990522404c83b8075116d0f7e0eb8d0c847b435c11e9061217e00e486e863107be182c8468fef0e7a428442687ed1076195414590770c22439c34c86952196594c870484d807243743188045211a4d8c8099319292a12c409490cb0abe3f0a39ec29510990f7e01c83df21b908f686b803921ba08f41efc493217d08f686b90bf211a34a4870803921ba08f41eec69b219508f601c90dd0c6218ac84694811f2a01147f784b1026a0f7ca62809d1f8641dc036823d2812404a01cc0392119046624883dc807300e46dd8f088073435c01c8fef005a075c47c8fc30c3a0464a7484af104a3e5487390bf092a533a08ccfc300f2432c08c84a7217e015c042873d26024cbca669077276e439a47ccfef21ae075c01680391f86015c03c88f9202601d485f9077092a287c08c93ca943f1874a7484af104a3e54a6790e691f33fbc86b81d7005a00e40ca807921ae01dc183cfc300ae01e43228ea1217e1c8408c849527bd0c0e03c90d71f8633847ca811500ee15143908645143e3a8409c40399fde00e4005807100d601cc8098f09217e41dc0e4802d1b92418484694b92efa435c698849506064c542f34039a1ae00e483090bf278241dc0288fef060e3c2401681d7092a4234a5c977d29b20c0e02d8def25f602148508113060623e2183c307211900e67f7803920ee371e9e9908c807342fc84683071e1200e46e88dc705124ef26e8c1d721ad372684683071e120a240178071202642fcb2a90d69b4742340d590dd060e3c24144802f0c3a372485f90d72caa404c6d18fef009e) (ReplayFast.packedGroup 6 0x25bc18e86930e36608c5ea80828233091c12183c92e6901960118119087e019208cc43f02320002117c933004504ce37484648233570438d403180024a4469d896f0645008e0008245048600c41698022806300042fa85ed048a090c09a84e70cb60982011c5fb0bda19dc122824300460bf46dd822e804700c408c8243048e0b8c1ff8133000209141218129004608be1839062804717d42f680110046196c04b818928364fac7f8851f045d00c600085fb0bea17b400c802305fa04d4094812f060609cc32d8097096619ec15c828708ce11940e0888b23e2473c8f190e10062412a139c27306050c1e86f828b20f109ce2fd85ed0cf609ca181c24320c50bf612182450f5d0b4e09787ae84e70ae41458fa904e6480215cc24522aa3e74139c2b912b509867458f2f22020a4489142538b5a08b2128c41912fd08f620c859712fd08ee90581992d1508b627192868357165caaf8e6281a70cbc3cb400181a600040d5806580ca1c6a0d5c00101a61c6c00880190106579c04c8962800306ac0698893045a0004032c0d5138d000646584e3219a37fc49c90cd1bfe090c8318df51be6091483c85f50bda17fc12488eb0002019493582d117aa0b4c7cb899521c6094421388f10f020e4c204923f076e09cc3e986330c7255da116c0d3035607f420189c700020194b4941ab81a60caa0cbc4e32199034e0cb83fb0022007c1fe80d3087a224cbd98f96832f094c2fd85f504c21a4c0cb892f0d16254a0cbc26104a60bf4935822d035617ec2fa8693048a08ec0cb868b12f108ee21f823a8357241448081ab087e08f217ec261045a094c17e843f1be50bf60ff890103562412130c22d0bf617b418d867904c207fc5838de284c317b42fd831b0cf208b4129824524d6098417e83010ce64a444814301934a38c41438e6685fb4a4448042618bda17ec18d8679087e08f443f8ec2845b094c2fd85ed04c20b9c18d867905fa08b49358df5087e229c4968de51b9a19cc143892a845b090c0fe8de313d619cc23b88a71be636fc392843f04590bf612982fd24d61c646f942fd8e3237d2130c21d04a6224c2fd85f50bda17fcbeb897901ca35146a3926a84a717fc2f685fb083e17d420e97d7134210cc21b88931d02094c122890d120226644824253915a094c072868b1fa5094e121892f21460a1c831423d848a004400c8e3b13360a242658d208477091400881ff24d6160c71d899b25c20a24a4a8d20845b0a1c6e541ab8bf617d412282430d261a2c0cb926b1cd238cc1438e10832f267473582871c6904ce122824312661eba08cc2470486100c17140b38b2e3492042c5b72e8501ee0e981cf1e0101ce7e28ddd1f2d015e6ea804d0a4500f627985bd2ca100ee46b980e80730fac4e140378c0e3c42018c4851d064ec440d402d80be02943a8402b805642cc01690dd0062127c86b4031805a00ac01e90b31e1200c486e8037007620da01bc02d005600e4859803728ae437202acd7125c100f6846802d21ba00f487083dd006e00b486e802b00aa42ca01ecd2920c2015c873861120ee00b486e8633005642cc01e803727de43ac03d90d680af00b486e802b216600dc34c90cb00ab04d486b8d75217d00de01b802d21ba00ac02a90e100ae3c246e1908c80af015c83b802d21ba37bc6f88299052e4234850811920c1015e01690dd05220a2c784805720c101568468037005600b486e805520ee0a446e18f0880ab00b486e805520c20a5c78486110109015601690dd00aa4b340424055805a437401590b31bde37c4005807300de3f0c78490bf0532428402a82cd1f2a192405987e480ab534c12e826106ae179417b827e806f00dc78480551be237bc01690dd211a0a64850829120ee0a5c830811921c21a5432490e6823318941678e2104be002c1af94d480ab015485f40858d2a439a02ac02b216600dc784802d3006437201cc02d047a437201bd0d7006e00b486e90bf0c6200ac8598c130a4a50347f74037a1ae00dc83b802d21ba00e483082952142261c7f7908d0c22439c85f8631005642cc3ec87db26024d8c9e8901313963f0a01cc03720ee4234a62802d21ba184401c4037806e418402a90e100af34a48464055806e4184021802d21ba00ac859869b211a432c09a90bf013a015494687e51f2a0b34a82405580d21f9c9fe4037805a43741458085106e00da01dd28d0bbd00de0159485216500b601590b3005a41dc01d8f0900ae00dc830908d00aa3fbc08c81e90266028409790bf1f2a4cbc9d88e96826700b483b803720c200ec784802b216612d48658513217d046602a8fef006e418402b803b1e1200b483b802b2166428414390d7217e21243c2901280ab00b483b803720c2015c01590b300aa42841438dc4806f00dc86b40b3a8f2439a01bc03b1e1242fca8e824300ae00b483b802b216602cc7f794e729f2046487585270a8a184c28285e700da05240c387e70c5e4a3401b40b38166015c01590b3026642848758613250a149c0cb413380763c2485f8057005a41dc01590b3089204ca01bc0371f29065e0169077217e015c01590b302323fbc05981339d7e43aa08cd0a1005a41dc01d8f09217e18fc02b802b216653e48758505278a33dc8094057805642cc86b8487217d00ee0d5803b005a41dc01590b30062015c08c87e280af))) (q (ReplayFast.packedGroup 6 0x2072401c5ad0b2e115422985cb09b6200c3e2887310371c4c38a86cf0d063002401c4511ba51b0622a845108a6374c3f946ab8b5a165c22a84530d5607ec20d87c510e6200a355c6ab082a24741e589a68d571aac3608e2909e616b448585bd121e0e64406c32f1b411aae2d686ab0f9a487c401c7f10e251aae71488030796264c2fc89c0879716fc71484f30b4a07f4406922f085e147c10a86c707860f2c23586ab25c202bc15c480d8b7e13cc0c1880526360ae439248058b7e13cc2d281fd046648c467882b907a64fd2401c90b0bf224523fcc4032ae11fc636788a28f0b5384169473d836605dc68f46c18b7e12b22cec4fb036e05bca22453b99de03c607b80f1004d14de20f830084631084081823084e709cc9ee45358e36232a256c3fd083e1492227c08513f908ae20f808328990216042822b101a16c429a81f90b3a113c256854d106a14dc0ca86d92362243a256c5b10d8220140428785123246c40ca853b134d113e40685b1045614d42ce81f90d821ddc3c2844f28aa269a227c535083620342d8822b0b3a07e436087771a861cf43fc87f110060214227845508a2153425688350a1e01e40ca81a702aa22bc1d981ea8a6b206c40685b1010a08ac3c289d711da15342d185190a69206e40d85932ac1206e38c80849007021438c881a8a6b0214115844f08aa1144a2681550a1e1fe4401873d0a6a07ec36c890e9037136c2ed480d903627d239ec45508a616c43f9453788aa1144406422b810a1c649158537045623ca29bc81b010a14dc2d485b12a6e280a29bc73d010a14dc1d9822b1242106c38c81f908aa114c2cf87c50f8e21cc43597750e251cf604285bb2a6e27b229bc08503f2206c3c2822b1406277c46188230b621cf449091b1032a167c29b473d8b62106c39e8d42906b16c429b481b9036021604289c890371c643c2844f21b242d43e5846f0e4627b43138ff10a1243b23efc9ed1c1222f229bc45508a214da3a8d2290ed614c44429246823316dc9d24085810a570427483770af204643a845738ae61ce62968d82810b021439c88bd123a16d400c89aa8e73225404288bd0f0a275c03f84e103fe20642aa855b13ea27b401e85a109e626ac043839d269e1ce426284c301be0f744ed8521009e0ae4a1c4743810e1642042c085081e4a444d5897b0d161d0c47683e9085a1f3490f87112f8a1b3c4c089f48e8716ec4d595e7132e0f941ca97af2e9627b42d8881b13e9021648e81fb081a1d44af3899707ca16d421687430f9a166c911921f13da495c94d819512ba19f404286730fbe4342400c59f1001208e411855b0aaa280a411c8c30a9a231a40dc1b32ae9157e2019213019210bc068855e9033114485c480d8d8253da3eec1951add1d7e0b483c88ea324743a881fb0ebd1f669c286e909791e162728785101a1f742cf81f90fb224744f6979d0e86265cc0385b10f9e27d43b597130a6222f40aa83b12d9d20362d087d9267e2472400c40f07d6238c44288aa8eff15dcc1045378d82201429b453b88aa114436c853a8ae707ec22a84530ae61dfc11247e99a96037c1138eb90efa1b3c43c972d09ca300239ec7790e6a1cf2042c9f5010a569a3f1c5a30ba91f7e29691c48fb31f643eec4e526b227223edc09703d91f660fd98410b261d7a3c2d8410b4623b23c0c09702711d8e0fd845508a616d46a58d8f01be1ddc0c2475f8b6a1d0a3a8c59f11d91d0e22a84530ae61d063eb98068e7f1684c20473d88aa11440cd85368e4b16fcaba4349881e0a8c1f383488e031c048e6848b23c11c06251849723791b0622984550f8919fe1fb858e8cf71564731824f10d615b43ff82f8877b425c1bf900c856f0ef415b88d88cbb35e42ac88988cab4c3c0c246499e820a3489a4639952a3242318c2af016918be3178f470512443a317c287051a3c52316c0270312063c06497e48c570134bbe462188060862309c3972b5518461e6926c8c0f1f543ff87cd243e103c2d68597110e02ca302c83f1082487c91496c48c0318043028aa902ca2bfa302c15b02be2dc2300cb5315c2057464645ff8cc659822fdc131007e01ac99e8245122d17d6321845f294117b60918fca8bbf1884332822e8003000467a45d9800233e22afc0011acd151e0008d108a4b00044064519800234ba28ac0011105004e00080128a27000460144cb80022fda23bc001141511860008a04889300044ec44278002274a1efc001131d0f7600086c0879300044c1435f800225da1adc0010ebd0c46000893c8607000449343018002241a17ec00110450b4e00088188207000408142b980021d8a14bc0010e0109ce000867e849300043174247800218b2122c0011001090e0008600845f00042a340278002009a08cc5bb1a69000600088dd127d035610982150786020e2ba92e080cb106491b403189ba4a1a011c5a10bb1007e93d801f22a20a247b8401f852e0a2c7954019a5da4894905401185465cba000c93f000217ec2f68245004601940088321087a10dc33c888b1bc60c049354011800208bc09780190232004200cc023045e090c008c001045e04a419180230062019409a85fb0bea17b412286790e36020c445830100224cb499b4011848a00441238019003e0c644f2868301aa244c4a588e48487000409481350bf617d42f685ff0492) (q (ReplayFast.packedGroup 6 0x2134102884b04722a641d987190886222a428c4f710962a6442888e517b9222e06c888b0cfa229c7c948518e3208e41d98f18909b212c27b956516f113de11c884b09ee330c1f58a99109a167c948855f1a4a3f742168bdd13e218343e687cf0b6a35ec911876b1b061c5411382251a3614c435286350cbe038c07080bd11e521361f592910abe2de42d195e7308221342168c950f9a1f3c2da922324520894731819519ae05e494d95ef26ee07b2426d29117b915862d1890f0806091421780150ebd13de66184f7109608e454c840f300e1f3c91487cd243e170c0e38b79122631cc4f892472cba16e4345866d0ce219bc38886a5195e1b5c3fb884d10223254bce977319ae158484b953128ce420a27bc84b047213dc54c8cc3300e1f4c3ab88510b46188405b8245267e06c426d90f12871244e4458b79114e33a2425ccdb10961b0454c490f88065f8a486cbb90d7a2f82485c4e31309241e1d9928290634da441849058502240e9388e6291af03242bb83c906be054a425c84b11ae330a480c31b1b0d235e11c8a9911ae037464e8901189e505c3398b811c120ff466e86bd183e5fa4126905f2be6416a480c3b3083a0fec18d95851b7a2f948db8b808f4f1e9c3fb48f3828a1b6c3fb48d78472240454c823911e6138c2cb85ad0b96207c3b588d716f1240654c84e311e60ecc70485ad0b2e2a642e5881f104248a43ab89011066312c7318c2c920305dcae380b7024201e40fa48f38b2e0ecc20e83fb063656146de85ad11e623e693a881f0bf923ce44c8b1c91e31dac90e472787061c9c3fa42cb858a0b2c1f048ed8aea564a445cc47017e2de2425ccc31532212c44588e5ae2231ca46cc17703dd222e4458be49097212c33e88a7064a421a453c673188d212e20f823915320c04409964b18e610643458cdb09c6135a409c17501a24f0a11dc40d047508e611c8b0286c7204c1b146bf8b365eea1e0c6bf10961f8211cc3c10472229a45fc153004d229e1f58bdd138632ba2afc40d114d08e69488238810b168c2af402d810a00b21b1c08506c509ae042826a90b3021466f4829810a2162409c0852f15002604280088e5f0214397471d810a1c72003c085000d1fd604287f48fef021440945e3810a178a3f0c0850fed1cae04288288db70214395423987821094443823909ef19f419394b7188d08e636d8a990fc216e42cf8a99084a31ccac8840b25d632547ee8d250f9e0ffc35a866d0ed66034b898531016e335c0aa85a10a46148419493d5225a13dc17092b705a60f3c2c284e5047201b4769485198e622fc5ee47e198e632bc5ee840b25d606646a846db95322de42d184030432103c05b984107d610b43e9875711ca333a1e0cb0311b2330c54c8b79110e23c44768bdd010a0fdc0fc91b70836235c3b487730862488c90f886d2dce360cae692472cba18d432f860d0d4a1b6c42887e1047e09041e048f195322de44438c732e222f74476c5bb0e322274a98818d1fe2056c0ae8c9891d705749e348e580fe5ca246cc8d91986221c47295210e3254fc9bc90d9037e3c2c0e8901491cf1c64b6b48e595322f7438c81bf202a0664b888c5e91bb53d439193a091b3221c28c8cc28ad7167c7554341a4525eec983856b0681231e262966a910f336c4639291110d235ea0c8c46918f2a642718c731187165c01248bd88325faa45bc07d0535221e4438cda915f0e74a9648ad8b5e08b2453c4091789221e2cb8887153216b445688a71532221c45685ad0b2e2be427185cb103a488cb738ca2915b16b42cb8bcf07d6103c45948a7881a22561f588b2822f045c473488799b6221c5ee8a99112a165c44cc4e31a7922562d78a99045a311a449d275103d221e54c888b110e2074911955518e5222e11e8bac910f165c2d685fc910b574c13e80752895220e2108d7d25c206b4081487fa4b249446b0485da9c2493cae381770aee03241af8083079a054c1e44853837e401a426c76b1a3602dc1ff83b106526092394c40f242e4a0234ec0330185181e30392ea8c0b1814394869c9093102c973484187ee261241fc05f01ce20d63b58834907b103441bc5972b2d20d604283f70b3e14c41068145006653221c1c41b03f6488c90f83830f81015e12e950100ad208ea5385229033106c1f2860708591f1e30398068acf0c6c22ac3af2669114e28a97e0889f0ecc0f74085810a10544d5408588aa114c22780852c1e21cc2d687150b3207e440f85cb0f8e21ac2b34805882a206a36ec6df0dba08ba3f9c4f32f791f7e2d8974a88a3060c40280010e49021604289fd08a223b2313d601274d15ce31392bd2fe21b32228c597103216b422889f50aa6152c3f985730fbe208c36089c8904727b448e889505d70bac10b47f38aa622f22b9c45508a607ecaa2841b0ae51b061f5840f0b5a1aae2cb88b288a31aac2d6859708aa114c22882172d560f0c1f186b52c161c2443087f303f62472228c6ab13da1b040d9960b080e11423b1c6bd11a511462d6845508a2114c2a286cf0e2621cc6e98d8e8ea702ac0f68753007e009a360c6c1249e15d42bb891d0b5a165c22a845303f6106c3e288730eee36aa360c5ad0b2e1b0440e88610b96398c26d87631215200e0bb94bd2b8e14540da808b03d91aae40c88bd0aba1aac2ac89b1082a16b42cb88030d82) (ReplayFast.packedGroup 6 0x14147f890b5009e064202cc0592d5e583202cc21d3042151424181c70a4e3b6c5498d1313da0414014809500b21bb43728467095e07c40268a030c760224a24914f22b24404a8c9142811347748f2911b2a3246f202ccee70052071c2de8527116a53cc02782610c76016423d87eb0fde4e243a281a90112051477140599ffe446c02c8f608c77411481e901f2a3e3bc229ec8410b7a516c04c801b0b8637cc6fa863b0a7a5a3c0d785bd2f6e130c26286dd13b217644bb846d097518ee04c884128b6430486c81b5035e16f4bdb8483038e149c9c2802b0c764c143f587ef25561e442b184e3219a520c4c38a9305fa02544ce8659095e1b3446f81e50df1267637b97d30975261e17383110d22196414186fd21be41e40f38d051e1521062e184ed30aa516c86640998036170c0c680991559206694687831cb226ec85a94f320c511e66cf807100da3e3c7df81151e01026600d85c310821c6c860818d1fe243642418527013240540a281cd00ce11ec3f59389035220644ce40998036170c2d388410e3643046f98df50b7a5edc241852700e6261c9c781bb09f614fc2c884c30dba276430190df08f20ed4a1480992e3101ce6cf807100da01ca4c7cddd1f89261e2cb9291130e138c4c74841803606342e18841155b23dc38d8ff09083006c0c685c30b2e1c6c27190d91fe22bcc30085570aba21045564a1d831a26e47f488f791ee28d450e815b14fd2be67d68edf022a3df2570c9773041294e25e84b90c3a4af2522c40311ca16140ba821a8ec71d8c5214923948a248c5284a4587420e6c53c4a0d80e24a724aec5c312b927962e189b912bb13b4c2a90c2926716bc5a1492d97e6233c5c84921af6e279419c8a52916b3b6c2a084ed09f62572181c92d0605225654a8bd4901b2fcc1e5c67b17d5006e1e5801b112a165c4068921116a362c55485a509e624ccafe8a450aba2832499c3eb081e16b46ac8d0305de207c367839324525b6435a851d27361bea45ac597116924ae914892a916b1d8c56b83eb081e16b46ac82ef116a2be2490c933112a165c1e5880d003624841f5840f0b5a26e46ac82ef15f2209c3eb8ae095f32a1c3998a7895c3482c1ca8a12916b492c40e43cb912a165c00d96e5101a0f2c45a8ad7952e155c54848b58762170c6ac8d03103e1b3c9148ad72db1203644a8a8a879726e46ac88270fae103c1f58af88037100c1e58217112a203400d859715162bf445a8763949229043b18a3e925729247318a3e80370f2c00d8afd1255269e06f8d4a80370f2c2cb88951486006c367892bad2e5f344d3401b8b5a3ae46c180df10f2006c6a5480d92420f2e4958895079616b4b7284f30b7a57f45218a41147e103c1ca880c87970f2c495c89515c2600449597f30e821b3c45ad6d1081e16b41f585c324ae366c3bb8393245222d456bc6b51c011d063a08d82925724ac56b889515c2600457ec40f0b5a1b3c8d6492b912a2b84c0087851256103c2d683eb0d9e1c4c43d87d715f310ac4de8a150736283a3a0c74110f52b862e18d2a925715144e3840312565f3410d4ad7934a4e12554caa91d8d269e2018177297a269a55fc57729812aa6ac696aa952b0f549f14a53ad8e276250fd77d1417529c25d4a05adaa28e2501c2611ac61bb42a24925a54624924fec6e30dd60dc24d8c693028626c24fac40f0832315a4f8c1b90572161405a492b830224aa4e3c0c9138d24ae0dc81b7125527b616989eb89f660824f2d2c513bf010425d49d98cae196411749d78dbe151233dc15f0cf5274e25b89cb8dd21512380c7011b6127262c39206938f034415c44df89be32e24e0c579016926c615682e2930f103c2d68989130d1ace27c86b293572a4cc1043a987ca0ea24bbc1b512ed269e10d88e5819223923fbc6d30fed265673184e3252525fe0da8540912b265444a897e934b100c2bb84fb0c4210bc068818e90332064571497f932a57f44bf499b89b6352a4bfc99b132a60244bf881d1343488c90f92571b061b3cb68499db01225fc4ccc999103d266e4ca899b112b165c20d85af1129266e4ca893f0806085c6608c830b7a398c4308db70b0e55fa4ccd229132f33047318c82932b1b045e589938b861c6c76c498f8b86165c38d802525222b5c632855921b1261e5718c930b5a0be441387d725d6314a493c5bf0b3a1e141ad892713070f3cb0f858492ff16b42e48cc10ab22bd24bdc2672ea925e601396970dd6254a4bbc1af004d25be06482da92c706bc0b481ee927f538449f495d8bb212ea4adc58507c1254e01385d92bd1252e37684ba927f05dca5e95c70192009c0da8d1e927b0b6c16f86192a5124e66c687851b6a2b8c6da8adb0b7e12b46da8905160124ce20185a50c421146228842e91770e6445d492f8b3a53841ad892d85a606e4495c2b90b0a231a493c8c705711e162ce878492470e545294921921e2476b0583cd2c1a06cc08283c90ebe578248cc267111f1a2cb7782808e7716bc39d888e922f0dfc34f4915802e002c0c749138d062a4a479c0411d3d0b567cb82d5211d23960688026846335ec6c1410387d65dccb0e405588420aa4201890f00aa08c4081835f2d3648c202ac1ad02d201521c6c38d10e9222e1f7820c90a301140fa484d8df21bfc2fa889690971be467f84f795d21bfa11cc4f710a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16362de81fd07f6107c08292e1095a144c4e381b712424f0a10dc5bd2e565edc18d81fd07f6086c27985a5007a05c49448791067223ca10dc5bd03fa269410d98212ca24e14163934507c25b1c2c68693062d23ce18b858d05a1086e2de97b703fa23cc10d891502964a74b63982113ae1a4c54948f38b7a15dc79b965111e64e123c8d6150d2515ce0368544860715cc00d8303075e1e4405148cd804a2e123c8c57300360c0c1d796e50ace0fec2e194e10882249c1e683cf0d925ae44c388cd09da1e449a8889500d61ba425d47918b862334276801b060615cc1fd83af08820f341e784db0d925b94b5c94e1124e24fc2cb8939233a01b42a298210d9e2a4c341879092735384493859709761ba42a293db062e06543418938919b006c1818573130e0ebc1fd8441079a1b24b7283cf2d725384493893f0ace59cc4c78fb709722254c2a895d0dd242544668ac2931f4674050806d13a5261e1fd83af29c2249c49f85bd0ace529410c81430aee15e418b974d0a811e467b38790928b009440b8baa9273205c3c84895a6a201c42a246258aee6084ba6941a8ae7189400d8303075e5b947e3856707f6149c44a80d1059a019c49f84452146418cc2884832dba0f342b990c120f20db485a806908f60a1c0b78d010fcd225600d8303075e1894b7d856707f624fc7cb8219278615dcc10974d030e263a3a2cabd0e762aca312c01b0606538449384370b2e0ebc1fd862501920b343a283df059a02dc00d83af0ace5b7444a80df0b5a138cb0185ca912b225403b96e300f2136c09089318eae20846c9489580da2354271884190821cec5f847efaaee20823a2c5bd085e0dcc2bb867b8dc614fa312c01b07f608642bd85790aee4f0ca708927127e16f47e3856703fa504c36f85412e9a0c5c0a1935b11290c0e33d801b2a7e0c0a1e5c2e10c4a0b6a181c67b00360fec18181c70766204c4b196dd00ce428c83c848312a603248608f9704324f0c99785770fde60843a281e31e160a3475343038b7a19ec0fe88c7060613cc2d288a327e2343c36e82ad2c2a19aa181c67b118e006c18183fb0796428c4d298212dba41e41468f0b121701b48ce43cb8b2e138c01283ca91e726c49ad97630d25231e18196dd00ce1fb4416c4f313491fb6241907921824cbc3f6883b21b216f42a09385271e1b9c3769495143e43b486f826110590c0e0fe801b07f616fc20f8db5095a4b8403389c7036e4f0c49083028cf707f400d83fb0cf60aa420e92830dd6213e9c286b18b121ac41f047919ca22f0233dc01b0cf60fec0b885a52512239427981fd0b7a11fc45193f100ea01b437186e90dd64d14b8c851d0eca10dc168823d109e2faa3b2c3fb08820f3ca5382dc816b009c47280b48d2b0aac463467b8b7a08f4271801b0d2a31c42cb81fd07f619ec1d9881312c61d944bc97b701920aac463833904324f0c06f85770af660849c283e1032a078c3748d13086e5ea4c078b848ecb25742ab8c6a8cf708f4271801b0d2a31c42cb867b134a16bc2e588210eae23fc1e583fb11e6242c3b2879111a9242eb8c94fb26e923ce03c88f32bc523fe2de86eb0a7d19ee5d1867b156913e627c86b12d8e08ba47bc6dd0d5e5b1a3c8c6e90f225df21e5c92d07962af2406c00307f60b14a7f4791a71e15123c1c6b10a7d1d9637486452cf2151234ac01b07f616fc20f8db525c2587c4e381b7278618b40268695055224c234ac01b083e16fc97089c727860fecb0f8db5036e18b40268041095a165c91881fd0b861a5421f95d311aa1d94128880c8ecb24e400d469580820fec798892109d90bb613382ec86a30cbc0ad83508c0701049b540598956127c7a8401b80b22a2c00d84f300b2165c2718993179616bc2e59821103a065491192568037006c02c8a8a80371e4400d929100b216b4bfb84e30b9620749118bcb24ae06542a286cf1ecd09561fb825485ab15dc2ba965084ab21cc8dc887880c70be49458d7880b31e44a2d80591f8e0cec2938067090616f486080630fce1e0c84782b30d2a0b3c16a9063006a4c344df825521be42d430189d9095e0c4490446958b2e438c15889d921be1a5434d876491bf10242058a6c8f23516ca41463b8c76155c3c848b58b320fa4485484184a22ea240cc40915a91fae2718e748ec75dcc40f46378be2179436f86cd0ded158e0c688f71fe1040e40f88270fae040a04cc46b0975022602293f280b3016427985010036149ca2d80670906608404490d92182018c3f592ab0ac6071c9c7809926d63fc2031c47b265e4c1403190790c6e3f1493190e881331fac955856303b25a9a044c4f33042120c01e85010a4e23fc0db81b921b24a4486092a120f24cbc3f592ab0ac65a9c0ec81db1fe25dac78540678b86210202cc01b1032516c04c82b30a4e019c02c80890b2e1d8c2d781951516248c20683eb1b35016604c88190b7a516c04485c32c4a06cc47f854500b2161c27d84db09a22a2c08285d9097a248c2334841b0aa5c5a40cc5c3011261542768ad721851e460128a748c770094538453d8a7a18ec24489448c7742ec2518efc8a7b429485584971df506a6022804f03d90226a2d88410132006c15985270a7a019ec10854509f6120c0e390d921824054033847b0fce1fac9558563011243b437381f303de02540c840899032) (q (ReplayFast.packedGroup 6 0x1482099d38f1b3e12ba039c5bd25c206dc169405180360144a9f8051003601cc09980a28237046c37f4303a2ba462c147912a84070f8435886af0a8504ce00d83b3075e01441fd8073060616f40998447079e11b447982031b3e55d49c784afaf4206ea236d1052e4e560a101c5bd00360c0c02883af0766080c09983fb00e6111c25797b7079e5b744798d9f1f9611b44ec977f0bfe0b72257c5c309d910ce89a91930516442a101c01b076601cc028830307f604cc22383d10c4a5c9c99e94871e6104ce00d805107f601cca3a411b896e11e425e41118fce4a343f24073840613cc0888051026610cc9c2865730421b9422f86dd09865b7418184670bc2046c25a84af1ac6148c3158149135201cc0dd411b860616b42cb85bd00a2134406f9727267a046c3ad42938c5e0a4c490866b050e3c8c2828f2c8cd73c6c2828f1285270a4c14690ff21f2141487a462f95da19ac31782891e8519ae89f91390a0a44da32bc6df08be196a08dc28d2296046c7ce420380360144099811108661acc32b96dd0cb216f4bdb822f0c9e0fec2f082030b5a044435986590b7a5edc32b822f0986165c03c84b509a2037c3ad42038b5a130c15685971ac6080c16784db0cd6172c34187ee8d67044421980510b86212c30d86e50cb64e14320858709da481a219c5bd00360ebc21986f30dda1e0c359874489f3196432b93850b1613e23a2c01b00a20fec6f996c713b2019a31bd7070c6e0a3cb844637a0b20a1c8374479808a60aa088c05102225b7409985e12146437c1479078822304cc00d8051075e0eccb6e811108f213cc3f6447980365b7408883b308660ebc099830307f611b4bac8d6d3042162c35882c5263a11e2236c4bb097a53cc26d8e050e89080e90384b902864af4a79804b05c504ce00d841f00a20fec222801b022216fc20f92e11b1a04cc2798203030e525402285230dce4e12101c5bf25c206dc27982d3270a11ac4a541338036165c6c680df0406006c1d781110b7e107c97081b71b1a01441fd85bf03fe0b4cbdb83392d8e276431b84bb08da08ba088c06700a3006c427801b07f604cc06f811100a216f4410807900d602c42cb85ad02864d9c26d8da69043223c09980510222006c18183fb0b2e17842d691050a260eccb6e8f1f0c9e1ba432c9697270a24e405884f329e619b425c84db0b96208439b86a28a275b7401d898e80a3006c4478597022204cc06f8051040701e41014051820a36d41fd85131326151437489ed09760144420451387f61bac37a93850976144c27994f31081211e8629095051e41aa3adc4e31b4d0446099811100f2037c2cb820288cb1bbc37486590cae0dcc27c93848407138c498811e8223006c21f81330b7a5edc2328db52cfa07d42f096dd02222354101930b1019119600d843f026611942f096dd131d119600d83030b2e223c2de97b7086e10fc09983fb03fe4b840db96dd05a6119432786ef0dd227649c282ad0d625bac12b82e309c619b435188470ffe364a232d7190976138c027893f0387070c76f8ef903b23c02099c465111e006c4a28db507661784b6e875b0b5a165c0998f1f09b6193c37485cb270a208454987370d061a824a2c46500360c0c1fd89872eb2251423c8d6d2fba60842a28d9f15261bac0a194a4930f006c1fd830308ca5b74447813309b625143a2803b301e235422097df0dde1ba41e68d9f2efe151494e8370928b363400d4841809611b449c4133826612f2232c88f08ca21043adc095011e01e42cb85ad0eb66084b7184fb09b617642c285cb10421d5ca8395ca8eb716f40d789770b0a1314ae584d1016e136c3ad81209083119400d8d8d086e10fc44783fb03e607d40da96dd0b7a5edc2f0971911aa2764026930b1ad25b1a2f0c4e31081119623296dd0036363421f830307f616f44ce847900865f740368545304255d4b7186e3029a53cc26d85e10e3e425c37489868bc3165c0128c7088f317846cf806d08f11786bac8fcb037611e6c1089d713622a4a232d6dd0036363421f888f060616f4bdb8597133a5c6446a86ef0dd2276416782c5059a15149c284650cd6572c0ca938f09f613cc0a684db095e1a0c0138af9128a178423c499d89c61d122f7c5e50bdd24b62c586b0919b17c432d488f8036223c427c41d0636159c15483fb08821bac2de884f0b1614fa447c01b0b8624b406f888f1b6a0ecca5788cd30aa13b44ce41938eee488c3b59229103a064a4ced6dd212a3bfc146906a919b138c2cb88cd083624ca4c9c441083e5d32447c92d01be223cc2a85c309da264c05086f52dba4314c07895d1dfe12ac6074993925a037c00d843f111d263eb8c86e92e9a1512447c0a10b8613b4c2a895d1dfe42540ed893f01020a344478ad8927f165c0128abc925b24fcb6e801b076636d4496496d92da435428590a8930f433c147906c925b170c276985520d63ef484a8841051e43143748825005658a486448418b2e2102412d35b10491d162d68597119a1d142e5873b103a2c8c32e87f3125924fe05085c30b2e13b47db98550b8613b4050801b087e25746c68ed71dfe425416681db20aa0a4c3a2478984021e2249cd52b05bd249e3548dac924318bc79346258b7a1892479c3cb05c217fc33b462588ca189426993eb0dbe1e422c6c5bd0b1a5d34c1095751349) (ReplayFast.packedGroup 6 0x46244388fc880ef01dc124478b8b5a172c40e92230b7a55fc7b392570b0e369236fc0df2e55171626e8bd288db072c464443b873a0e9c602418b8b86062c38d846d0dbe0fac21d84db21b212bc2e285590f1611fc038938f253a3fc40eb8f0b0f1a423a3c5c72918e1062e21d818b09b612ba3c2c4dd16dd1b7e236860715b515ce36f8572816b161405a4453801e114a2fdc5fb27251d7e0ba875e8ecb16645f747618b6e226a1ddc3a3077505c6201817086a30fbc1a8472d875a236238bc3ff15291c3e2a58d38806f0a3c01b4627882a189a2f6c01b047101ae03585ec8cd70fdc6fe426b847e09aa331c3950e2d0b061f382c08cbb0fa44554649881a366a002c487000918ee1fb91ca84f70bf413d4627833a2382312c5a1136d17fe14a87ba8b3b0fa4394418b81fe062a2b8c01b14cd158e43987771b06573492b81850d9e1a0c0ca80df0c4d152626e8cb888db2bd423685c30e3643642ac8bcb0a8757f4660446d88da10ea289c41b0b7a488c90f8227044a037c0ca84d327d61a0cb80854880d3588496b80df00d111b62df84e309b62a2c07f846c898716645a4447b95ea4bb464f40098ec20022226c4e709a510ee21d88c30b2e2b6c62d85ad1a46482a222c3750cda4f9221dc8c318c50f061ff80b0861b1a941e0430782ba321215cc2b925c106062df859d0302032c06280f1057208ca167c6bd07320cbc0af8570830316fc2ce81810a760ae407881108437139c903418188020604109418b8036061ea2d94ca82671a2c5394111a4620f3c4e08cf080cf1bac2a240518dd6150a00dc01b00ce54fc0288067120e006a028c0510036019c27988ff2505014600d80670ace006c033841d06360aa402885970b5a044409985c90b965fcc26d8faf1a964e1c18689c88267207440f92a712550446948806682175ee4c1040b1a452061a034c68309a5019e00d806701625b740288a57076655bc293907921464364147828d050e437c78590631b760b3c16690b52182438c7cb8069090e044423d40b18036019c05896dd09e636d402883b3007a04cc23f93850d9e1ba43718a572e32078c21d878301be3ae40854133807a006c03383b32dba01442e181330316365cc2a84ed088a26d4317410b9482246451e40b18b7a019c22697b70036165cb6e8db507f6042c18386e913b24e14b4b821b0cc602c432e430780a2295c97f94f3096e136c183410b80ce014400d85971b6a042c37493850a8a086c0ca8683102e291a085c5bd00ce1134bdb8051003636d452b85972dba0ecc31b971900860b1416694f3011e12dc3c584db101a042c98580df03de572c4bb444d80a2165c4ae98550c7511162e1985509da211a1e8c64922cd0c1e028801b00ce36d42d685970fca042c2e580df0985086e00d80671b6a01442c38a93240e037c26d810b8fca106c3f3406780360fec085821b2dba014483c84f300ce11fc52b8307088a428c20f828d206a3c2a183d3850b7a0ebc37687ed060e0f4420f961f2fba418a10dd6dd0216014400d83fb043641e42268513088a428c20f828d0e5a3c2a289c01b021601441d788c70ac511360858051003641e46f9821b1b1a1134851828d051e3c2c86f80a1096a1892226c5970216019c00d83af00a236342d6810b1be616f431287ed21b2136c2c397f3089a172a27cc04525790f465058260843729642ca85fe830f55ec47841338b2e061a085c01b07f616f408583d109e6086c23f93850dd611044c983cf083e04cc479421b8216006c2de83d1007a086c279805103fa38a42d2847f095a228c2cb93f1206a1bac37484f90eca12ea1e8c10b0b7a006c02883fb0b2e17fcb6e85ad0cd6110484183d1083e5fcc9c385872afe20742e584db0c4a1cb4289466b8dd61bd401d85450e1e4bfa2ffca4f303e16363458842821716f400d8051087e10dc2cb810b09e600f410d84f908fe4e1437486e30b1a5d34039846b13be148a2c6c051003616f4b95878309b657f43f244f98142062c0c3421bacf255d20c5d71925a223520c3ca55149e1374012410b80a2086c00d843f0cba042cb9397db0e5a062c0e18a1a8217163432e821b003610dc21f85bd00a20fec0ff810b00e64b84ae985ad030e293c52c8a2508cb0954140418789f25f740c384650c6d13e6b8c88d50dd2095c27c458d8cba037c028821b0b2e006c21b843f137216342d685c9103a488c90f81850bfe4a0451e45ff803617fc02880732ba6235412b8a1c8cbb01442cb85bd00365cac2d6866b095d163652a8a59141e289426e865c8437006c21b83fb0b1a38a42d2847f289a0864000821a8b1b006c02887ef0b1a1cb406f843f2ba65d344c78a050a8916363f7801b00a21e142c689e48fdf006c028859703fa16f4b9585ad0c4a19ae26d87e50b96130e40e921f0986065433546af8d5e256a3f3c9330fc91c0e38197468fcb009451e4783a8f61e0a3c8d2b71b2a0b723c1c5bd09a6506c9f587908eb7198c32086928e8b107c039470f80da5f7236dc0e301c21b6a36ec1e703ca014c4bb46b3868e4432358c071253d19ae2a289ab0d9e1a0c387464787aa054c2c2462fa0d65f6484a45ffa95e36d4050417182e223922f0c4f30bc2141404d45e1808a010428f450580da55d2261d3871226205a257c5bd08db134c26893db0986191c34944478dc6))) (q (ReplayFast.packedGroup 6 0x566a11fc23f04821f02478c4e511e124662d195da92270a8c4af48ffa4e24a02479c3f71c8123c62ee938091c31a0c72048d981fe506a464c68b1c810ae62df82b8918f16eca9b45218b421482461d7a72f8117ae2f59454915f1af44d148ab87ee341a157c3c7055e567a1a4c395065e0d2242cd23b2b4d0d761ae97529003420c842849f20f91fb68e091e909423d92393c5b50e5119565538af702ca2b7a13ccb0504f2195433e871927d22b3a32ac7190caa1c9c55c8ac12a7e2b6c70e868b21d2498c83c826715d51c9e38c8a1b2a7e5c4456d4655ab0e0c84555872715b6195469b8ab88cab573c439887909d21dac3be86551a351c9eac38aab2a6646dc55c40d387e2034a36bc14510b11496201852484f32bd436b8279081e0facc0387cd0f9e487c9148aeb1aca08e43938ab925222b6c34587112d7e1b3c15188a3159e2c0449787ec8e4f601c4d087cc8daf2bd413c840f160a561c56795970b3616e4274868116011b4e0ca811884f309e45828af515562bac2cf840f07d6565c5678727300e5fe469287cd0f9e19b490f876b1aca082c1068b03016e1b5c3a88ae316020ffc284850b0da64f52393c3eb0b3e54cc56d872925d616c43e797f916061dac3a886b50dae03fc69d820b16022b8c11b83cd02aa142c28483750da753cc8544279960a22e457a8aab15d62ae42cf827907ee103c2da971b159e1ca49268b0315b65eec33686d314360c7436b8ae3297e02dc560839b28e51b5ebce839510022c02369c59f07ee4934bdd866f0ce216d4394827904625f9c6af86d30dae038439387cc91370fc43cb8c63054630e2447c833184521c62718a72909f19cc4199369057d1a7e34f8b5502be2dda34fc15b02ba324a2acc8331871108693888328373165c00881b90ab2108440e921f1aca0a049488c5a8ab308e469b8cc30c0e4a4463941b98b2e213c00881b917ba08e465781bf308e066434f8559102e1a5c66b90110f6e19f20dcc5970372213e15b8421103a211e90f8d65178106e62cb801116f22f741fb81b919861f247558531192a05541d781bf26d91f262d687690ed61dcc90f881f10da5734bbb85ca8dab0e9c5964331883260bc3e486d10daa0cc2420c19d03362ef23f0c19d0db2497a3c5c24d1f011d9635e95f88bd71df443c97c4884316ac69f40fd884203f2198c3310fc1150e1d3839d180d11ee03a92c888771a0c9c540fd81fa5c746b5438381f6210215bc41b1ae5004600880690f8e2bd213cc40f00c60fac9268383056e5972031c7cd2421004603485c30e36004400d8069298d004613c80110bd6018c20783eb0b2e16b421d839d2b2e30ca21dc42b0f9a1f3c91192291066211a031c01100c609e415480cf08060c74170866d081e10ec98142f9873a301213cc06904f2006c61c8253151509e6034801104f201a403185af193e11ec3bc92230f6a207417c8cc12dca320c3f8878e84f317ac5e5406384f2018c2a1801b0f1600443b2929116311d962d7840d115e2d7a2a1c06304f200440dc92910b32006c5238b9d08db103c907427980d2018c00d8011151630e45b385992bf61dac9488bcb0b5e09e4b0241b987d216642d7840d0eca1724177846d0585018e3e3806916ce0044031842101fa5c8c0dc8c9f0b5a10542a18c3924b24a1c43087e789b6487c40d4543863a1f9a031c06916ce2f2c2d780630a851f9e1548ef48f170f9c1f48b3c8d2348a4419418b849a19cc883406980d216b40c5801b143608b4567446989c658120c5c069002217ac55c8101133601a400885eb1572165c2d68d3d250e2b3a034c0112522062c00d85ad00d22e741168a4680d3062c2cb806909c61e2a034c41b08d2136cafe80690ab22a5a234ce710ae109e626d85628317004418f841d08d236f41d782790cfa062ca5b8b9c8317107418f8dbd075e09e494786eb0b5a1f9c40e886105f220cc0c544698022165c08085bd109e2f0420a887109b6171422686830d1e1a44bdb92d713b208bc2ac84b708d22f6a438cbc11632165c2d6841d0b96394440e881f0d06488c914831524b2211a427c011083a040442784db09ba158c91488710d060c542268c4124b21e12438c817032a06643dd8ca6909f165c2d685cb1a7a207440f922324524bb4423925916bd212e4048832908f2e749768c3290872b3c50d960515550f7601e83dc9083023409f48218202352a406c40f24211f9e91196d124ad03e620180cf063a49a433b84030552033c1e540f381e603e4013476587d21f9c3b2961d0ed2074c68e47ef878649d23f3d20d07d21d940ec961c8f0738fc59b4279863e0aa413c444d820211323b8c4112ba1157605b93c286cf06549e3434d83f21dc4afd427987fa033c13c834d27850046008836714e6006c1298c2286cf165c00883670717094450d4367802216342ac82510b5a15c40998a9705460094032803d09b6037c3c1418b973a57f462240118b2e062c0088adb1a6e2ea41b38c6b0aba611c62d43678836139cafe80690ab231c2008c5970832062c69b85bd0fce2ae4140868b004a21d443b92d709b61ed43d28559095e2f6c06f80fb09e655d40089385032a2e7436783fb17821ac494e838b176a0ebc1b347e78502009443c84db0efa1f9a3f6ce6315c51f9e2d78417044e338c11247e5832a1eee27396e28f1b) (q (ReplayFast.packedGroup 6 0x21dc3da87a5083e1704970923114f2065406f86d905d909be13782f0899b01a426684ff030e29ec6da8a990b56107c52f82a30d16492403244cd89fe169c03485df099a19d459b45df87660c940d645a780d2061c64144ff80d224fa26ac22d166d0f5ec1c9247166d0f4e74294931e3d06b620f8dbc82d72cec5b48b6b106620243874069830e01a40b58d370b861c6c11985ad076203dc0ff85c313f203fc2e08d3b1ade27b41e683c307a606b41eb84db133a5c8406d84c509aa4eb427f968e87af6024661828110f21ffc46f416b830e01a41eb816b0762272429b969f0d6a552c140416b80d2061c2d3801b04720f5c2668a8305021b6443a873510e648a400d823907fe0ec42e1871b13ca491c54686b51a5a5a7c0ca848102d5169e1eb84cd14c64ed414044cd8b3209421ebc73d10ba107caea8db5075a0fe42e189c9110a14dc2e0800d02f65a7c12b92310d861b2c37186ef06da07d42d3979707ae5aec266864d0bbd272620f8325243521761d6924f02ee571c42e857513925caa2c7c6b50b1d1cf639e8b6682d70dc40b5835a8e7b1cf42d68401042e602411c885d0b861fac38d83270cfa46646dc84e311bf171c2a58cc08fd720743eed21f0663359464f40698662061c034868d83722bd2034c3af03722aac034841f1b7a0fe42e0972b25c2587c08283df2786355cb6f46758ce61faa210ca2708420a02229c833144d0cc61988187037234dc57a438b9aca2b9a198c1b90b320e2a0a3c41905460fcc2cc81f90ade4b5cc17838f103a207c413868d0db219d43e0876b13fe0cc40a3820a830f1f74629818714061f7446f8b55036303fc2e08d3b1ade0f0c0d681b10a2a114c08883c894172d642a58b56816b1fe4716890f02d215e405a499d9a760f3c6b78d412b362672501c7dd127f06e457147dd8c0e061c5018a0501ee24fc5058b4d168a2d2c36c8d6510ea1cd43ee8d2c941724fc1d884250b861c6c69d89ed079a0f0c33e90e3114e35fc439881f1aca47cc62e4a0583722b6a501c233002127e61c289f787fe27924f9d27710650aee1f382ba93db0ffc69d83bf079a60d246fc5ad0b3903de92795c70196031407b4233846605ec11981b3012207b2424c5ad0c75201e36c8d65100e34b240cc39b12b5163e75a9741090111b62cc846c830f20640c3858f0bda29f4271884925d21024628484989c6102c974458f9032061c629842526f627dc3e6921f0501061e1d8818710ba163c46f89ed14520fac21688490f9d27b642e92eb0f9e28cc424c3ff084a0ca4058458f87d6165c2f685ab084a138c459858f0b962124204866d103e2d141949826830f10940c349e587621b2c42f86ff0df20cd4bb449df9aca2a1a4e4d39303e9266e2d6840b07ce4bac97287cd0a96221e90f8d65195920660dc8a1b0372138c443899b158e17b440c92e89337165c40c9596910f102c27185c300224ba444348bf87fa5fa2393c09103d222fa1aace630d7a05941aa470787e21c1a214c40d25d61f343e79223044e20fc1124387881a0d062cf9596867b0a8c339833c867f19cc1518340867b0cfc19e82b52a110cfeadd833f057b5cf415e42bf9836272415f832118910afe64b89c9057e0c7462442bf857e266c66283e508521f34393840f18ea0e1c6584727998a0f9439349c9856619f4b2c89c9063e277c64b82b32cb219f44e9c24d2a06274a4efd49320360994a91843f0521274e892843f2225272615996590cfa0afc38d81c713360ed48da49b180b226c24e0c00f001607124dfc9bf13820a5414391509383448414790fc937f46cc889828b22790a4614889bf051e0a6479549bfa2a20a347b84059937e01643f649bf893212942538f54852346cc7a58291227926ee7f48fd503a23b7a4dccf652d6e124c7ac49b19ea63d8a4cdc9b1133630324dbc093011a009a4d8c3a5074e32223f0c7e1100e5f124d5ccfd26d526960058188934753e4131809103e9112603a81f286bf025cb1c4233ac1a52f407840f786be15dc2ba92e104660f3407b80f10892054a4cec09106bd1f862d887e08ee348d43b845f3acee17ca4cdc3a317fd1e3e6c188750f6a1e3a4c7c8bd10e5262e151806501be4e5c18784db2bd91c9e5ef872718e910a621488632ab5252e1ce895a8f3b0efc048894a8cc7093460442bf84f233141f582bf131e2f7a15fccc507d60afc38d85b51962198c64b8d4f07fe2dec394879d18e9198e658866318ea0c7484748c3863a0aa44f9479d863a262c4614663865e33141ca82b3081a07ec1f589f902265ebc4318cd90f9a1f3c3e082a52536198c5bd81a310690afe6628c4905561034b2c82bf19610aae20682aa857f312415f8c9707d6493c2c9898b2b310afe1f5839510fe25042148b7b19b21f3caf7879d016e0afc60d499387d60e541a09656931f32c43cc8cdb12b6262e1cd8c1a81fb0c7415480fc816b033c078853b036202d24c3c0fb004d257e273813e92bb2a4c2de981d135516a6273898a877f34ec6b783cf035a06c41af82492b350e1e3d987a1243e1a2c94082672d7e16a417883bf01be0e1c0ca823292b7103cbe4494b9ade03fc0d681b1049204da4a2c08b004d24fe6cb83b11263025c922438389ce0e0a110c0df044207b2495c16b02f6009a3c0c4e70f0124860ca970c8557592cacb42418556) (ReplayFast.packedGroup 6 0xfdc3b592292dea082a0d1c889034629820b5c16b000e4a444608a472b5e2f2c196c69106231f3c406416b82d6067e2cb88c882d7001c2cb9291118205ac0cf8a232b5e2c540f5c40f2b2d067e0b58007252223040cf8849149221b4ad787d7101a2f320cfd291000e05ac460854b0aae067cad7831103d62f243d2880c862316b45e7863b0abe48420f5c8c1012e3f1c22684e7062212e20cfc54b153216b412a92871482136c402416b9182067c003859703d656bc4a7816a83d728d42a581ea82d720240b541eb8b5e08e40f58452833f165c0cf833b11820fcc0e3832d24b20e1c430886b139a488c2188a5c865b23041d885af0a9649641c392872452136c2b1841b0e79067e00388c12b5e16bc0cf841b24b24a1c543886109b65c6c90f881b1531067e2a588091531001e52a89450b5e165c4b085c9103a488c46083b1000e106c6999257032a0ef459c4007928a165c4b08113000e08e42d785c9103e48a4271867f248e0fdc30680a8800f251408b8a550b2e258446083b105ce149c48b83f90b5e172440f92290ed6207491188c1038e491cb2e83f71a3635fc30680bd01720cb40cf8c35083634cc96b818524ae1adc0718006833f16bc2e4881f103a07ec20982c32c4227fc3e0819f0db623f24b0c9450b5e165c52a8961167e152c5a085fd934220742fe4961867623040e385af07ee138c2e5881d103e488c3b592290a62491c284896114bb495c1788184922f170c38d8c312146138c48b8f6694ab22b44a24311897a18741884a518b5e11a24a2d29104a62e723fad257005a06122ecc5d901b213f2153c6db054d1f0e89d8b9c8da3069c324464b8506191425e452f8c960a0a02ec05d2766496a054c1fb0b922074911881f08364b5c699818524ae27fc32f86350da214bc3fa947f01521f0a460c9451182287a51ec7c7167513362668530911f165c1fb888e901316bc41981eb83d64a1a232c1b9002211944044a25ae362d8250fc01110112876b7c864b8c961512138c05b051249041384a0f8b322aaa501d767103d27e624891d6906f3db477685331eb511662e184590a96154c207883693db359456549c987e6166410549a789c6286a4a6d1c90a6640da4a2c33b2522248249fc3df0425118e2f48462924301a405988c18372119455c48699aaa3bb2424c833173d20de41b8ad088cb5c6c57540f583722c02059c6d700d202cc07a8bdd10d220241fc85ed0642486c1e683ad10be21242cb85af11be119466b486980d21b5c05980f517ba21a41d683f9188e165c418879f016e571c5bc486981ea20223cfc3f30546105c0fd925910c221a443587c10f3e10c419688c12d22082a464c5af0a2b212c2e441eb89b648a42b140f58166004407a86d711920eb40f5859711be1a2cae788170a2a21ca46fc68b004a205c3c2819518f914563b581951b12347a0f5d4bd02ee571c06280cb0a2a25dc04581ea919303d436b85970b5e1cd409985710546009403284db134d223e3e4820a81eb02cc36b806901ea00423b8c4190ee20f623fbd273106503d61d6888f0b2e009426d85c50fee03d447a80970a3612e2453c0911289223e2cb8251148d21d600081f290630a8c41888329093353c2f6419387ee064a3d2c55710922c5a303c5990b2a2c6a059c60704721b5c0348bdd0166330c40483b10f4a2de2059c4170472330c4048d4f114e02ca3d2c41707d2281c4c6842d09ba05543e687a5199d20260dc8b028e7b16bc11c8031106632f404b873c8f4b025c9118dcf03e1181e36b86070f491fde2628d968f6b0fac39447a58dae01a45e580110762170c3d285970e361ed40128549098a16f41d894bd1f8e139c257809701ea12f407d84b90a36276412494f328225aea3dac7b50a9200923dac01109ce12bc04b84bd01f64b2419183d1181503d627384af012e12e407d80f529e624ac1b947a58b2e1cd4545473d90c221ac9118431044a2484298473b8ce60fd4464473589c61cea268c599082e16bc16196210b92017c073881f24521cd2262c4f30b7a139c04b84b908d62b8426280f509a11cd692c88348daf02c4629464d9c0a1bd43d744cd8fe61da221dc55709fd02c650280690c9a10ec1fc83b10b2e16b45d4841b099a353c1908b4901621ddc40f9257030a172c0ca80df09b607bc0f9813d06ce022c0638426899b2ea421d85ed2e361334536443b97521cd421d86d71846106c2d783b10e7a1374635836791ea025c0aa836703e51cf62d792868daf16bc12a95cd0dae21c4b0281328daf16bc12a95cd1b0618d420d83f70b2e253452e84e30f921a1449991ed1a3614c4338803302b21b5c36d87f6887710ec39ac38518e110ee3d2859707621ed492781771006106c39e84db11ea1cd4b1092d701be10ea3dac5af166a19cc1fa928710660e3c26d88610a26152c5a647a590e21cf62d785970b96207c914888e8e6b152c2ab8c6c8daf3084a0b8a6c8c9b1f1c63145a7881a3044a2a41a3882616bc2cb85c90586588440f81a30ed620d40528d1a89ff165c41984dd2abd0bc602f86d704150bb62cc85951695061e0ec81d3278d01a60c3806905e201a40c382ed18c636d411c8a73099b165c2d584e30b96207490f8d6518b50bc669b8c6285db2814034c0691a6e169a034c069047a13340c38a7b14a2006c54c828110ea)))) (q (q (ReplayFast.packedGroup 6 0x32cbfb85af0b9638fc3e68cbb0f0a488c6e787ba87c7001c5aa438d864604ea1c4c40d104e1f5c90840cb904e1f5c47d80ca85d7018c175834d2f3a2f6a1a6c06316310d26bb68c26861f2724660816519050bce9758ba885d7001c5da42518b1a1fd20cbc40d0b5e0f942e482ef104e0e843eb80cb881a484459040658096148c378846080c7019403180cb047206cc23f409982f216949be851f0d8e4f5a032c0630196170c0328e090e3609440cb8217078605e4276830108d6025429181f50de60262128c06500c6299c03180cb1b7257bc05b821707c638242d5830f252201a4537840114d9019617585ab252201942cc846904a2308a032d2910b8201a42d58b3d16922d7c34582a30856019436f8b6685d7018c9488069146607e41f78a67026629cc4898a8480c70d24179834925220bac034840f03f20fc42cb8c5b18660a8c03187c1131a0d0c7ee42eb8692032c1758b5e8693032c3cc834925220bac5bc8c470b5a07e403483f1065e39f46394349a52201a46b2887306920cbc20a806901960bac914834d03f234dc44d434d90662cf21a4d291085601a2179cd37193d0ba61cb838881974a4417480cb0bbe0ba406582f301aa08e2179c2f3252231c40348349087630ea1a4c59713363302179c2e925220bcc11c80cb01ab58340d9891d001e05d43a980d485e70bc403442e98362032e17482f3069a36d494880cb0b5a0d2461d8c652c12581420c87e70ed10d262368c4481970bcc9488069069a36d40fc82e9019629d45348a8d06922a1a1a6c2f305d2032c218929100d20e341a68239083e17049708195089a30d41978d65268e5dcc439444dac12221c3b4434d80d20fbc2cc8c6518761064151834d065e32821c6d29100d20bcc0fc82e9019629d41c68a988863032c2188238871b0e34534443185e60ba4003843108da30ac21dc42b186910c617480cb000e29fc2158a8685e72ddc174c2e925225e7403442e985d24a442ca80cb05e636d45a38251145d0bce948806901960bcc39942f1926a1c3a174d29105d201a215dcd6516b9032e15d9291019634dc3cc81f900d20bc46598c4b18ee0d2466342f183f20bc4656842b9aca48541d442bba52201a40658b6105761e645be42bb9aca21ec3eb83a90861032e948806901965db41f787690ed6487c3e7881f05761c3c034843b2c16101c0d9960d08560e4c2d695a70d9e27740f9809101e110ee1d492eb18bd032e69b92910b2a1e640658b7885e34a446328ca105e25a52218cd3716d110061ca895a857734dc15d879919850aee6b78195100e327a065c0cb0b56152c6b7819508021e6c40e85c709b6267405b880716722d145ae8b27049a0aea200d21f1aca0a045a2438d950e263c4ef432d89c6349a179c54b047109d62a5827485e330ec45e8ca0858316ac21d42b18ce60b0206dc9c130664a6406d4207820204da0d3c38d1ac9068e40e881f243e48a441989ec828f0fd491640cba52201a2003c5970346032c19d8007016601a405888c1070a051c2a588490ce61a2c20c83f50c09068e065833b000e01a45ce40cb9182032cb64833b1182032c00383b101660ac42a8854b03463534c0980971999068e15881a3034e23040038385067602cc05884172b2e152c39a8a8c834f0cec46080cb02ee001c05893c3016e20c40d141478b561452065c5970676001c05980b103460bc40a3854b1182071c10383f7070a07c497592650195051e20b85ab058617240d388270fae4bac0a38b5c85e30cec00380b30562152c0d188c1076202c41c283f90f3e2892158c33b000e02cc2d585c9103e48a441981a38676001c05980b111820e140d1858c840f0cec00380b311820e1451241f1ae36328208dc22d144503b6430886b244610c407640cb8b2e10342d7806301963472076c2250197488c0fd8227047e0bc2003c8c1070a4a440658007065a2e72003c8c1000e044c94880cb01d9001e3e39291019623040038597076205dc200811b249e4f0c2bb8575089a0bcc0fa8d1f27266074308868303e2212c2d685cb09b6506a0f8ca3b1732138c728411b9736094c52140cb800e032c08d81f11182493c2c9894e83e3311c2d38c328237032c21285c31182001c38d8fc710060ec42d78597134220742e584db0cfa615415889d90235032e4608007076205dc20081f12b8e0314065820701de022c0fa41f19182001c94896c90b5e07c411c8571089a212c38785cb09c62a322b8c00704724a44460844d2e3630c2226c1772786541400e81c50e5907c60f885711182001c1d88177080211322b8ca8b0b5e138c42585ca83e3230400383b102ee10042cb81f1089b493c9e1841d0e5a15dc2ba82f303ea0654c0e83d52726352418c41f18b5e17f453141a38a965c6c61a416b8b5e172c26d88210ae103b65e595af148d02ee08b8599081a16bc908898d0f9a1f3c911876b0b9e089cc1b805f028a030405d816701da1d343ae400782d6001c9488b9c800f05ac00388c10346289cad78a3c83471f1c1fb85af02d6001c2cb82e71182068cad7895718761f244478193041a058c22641a39182001c0b5859703460ec42d78a690326152c2ab9257111e2a64532819502aa52f42ec81f083470fdc2d782e71182172440e881f24461dac105820d0066068cad78957187611360ac87f4877b) (q (ReplayFast.packedGroup 6 0x1cec635430f8ce620cc447873b061e33a21aac5af00610d3e18f95c90d060f1c1dc42b1856220241a742b186aa0fb40048063086207e4158884910c2487c5e18281065e10545d587c107b20c7c1f142b180c600241a78355033e155c1c68097076623d40038413035e0644026843102ca07e4158831f0cfa19cc22d8b8e8563181c1f682b117122e14ad58415067910c6031860706aa067c0048b1b0aae0ecc58b88f516260554ad5839716190d3e2188355033e00240318007089a5e742d7834f08da00c4669446d8aa220cc430922328aa32a2226c44d16fa15441a78b70889b155c2a5834f16e510c60318355033e20cc430921f0ce600241d9800708622f842a896ed071a2eac04b88f5063e54945c8867d08b510c62a58bdc86ab067c0048063000e0d54404800700c600240cf835514160ecc2188c99106610ee1c48860886316bc2ab854b191e106c1b3435596222edc1f983b30aae152c5d98bb9012e23d463e81af032216b40238673071e1b5c18f835e84eb16bc50185c8833f067c00483b306aa19f413a8063000e22fcb6e843b0b5e1134218883310c25e3c5f8444d8cfa1cc48d7911d229a0a1c5fd443b976a2e3c218c24d0ce644721aac597033e002403183b3086210ec2d7846d2dba0d542268b2c88db002418f90828877165c5e08b1917b610ec5c74355800e0d5222ec4ff165511362e48763212d0d5612697152a46415a158c2b106aa28045d2435583f209341f6839712ce0d545d542b1961e0ac4589443b82ca184a218c0070cfa1cc48684413876607ca1f1c68305420ee6080953c84eb0ff40d5c3b32b91067e004819f0b2e06ac13a834987fa0eccae4873b18e509d62cb800907fa0eccae482750e76316a13ac4132cdd06ae2cb8063000e2ed45ed8bdd0d7a13c441982750b56219c0aa81ab0ffa143422e8348871f1a2c4c542c18ce60e3a0cfc19f0012018c003834f05820e3441988670ffa13fc2b685ab163a2f844868510871b24ec58b42c197722edc1608bb2869f0ecc47a80970e9607cc0a481c485631a2c3b84009856230e41588063179616bc004822d15150c4620d96210a5a3ae2004c0070562320c004831119860bc4660817927ba02dc4278c0a8623327c1a78c831982265c35e88670f56302c0b3c3ed049a059a158c2b107720c441f5840d0b5e1aac533431187c6002415880071852165c188838d188a1af44698c328623001c1588c29077216bc004809918820c4462243e3800e0fac1dc85af056230a4623819718650e360bc8ec7071a4f7423580c512ed0ee603182b117390e360bc84f3042e4f740f781ed078a03140458726813305e4279809927b90bbe2d682ee8623398c2ab831110d50ac6158800700c6002441e8597176a0e34b5586b511a62f021c6cbb517b61af442a434f82f23b1c9ee804b018a2aa44bb87da86231ffcc1642b1907a018c0038bb500120c440bc93dd178202dc1ca82b110650c4641e8063000e0c445ee434989b619f42e28673012e12fc0fa86f323f10c465da82f117b50bae2899223243e0bac11c42ef881e0bba0b3c397069d02ee5d58e630dad002600480630176059c1888101179616bc06f8c63082e089c3bb92290ab107ae36b976d18c9059e05d8b66822f194c3fb4103809e12ea05dc0bb0206059c2d7800901be103411392230f9a4c2408b81eb000e297c1d08a4c83d7040c00481eb0b5e037c206822707d21034b4341eb80c62e740318009000e2ed408081ea8207002406f8063163216bc206822724461f3471f8b3c8197398c5b04009819630e403180090196040c06c8007179616bc54580bf2c0a3de426f8ed119060254605825d0f150c4661c8bcb0b5e11a454542ab90e61ddc40f82eb0b91040e5b380cb8206018c06581170f862e742cc980d0ed60c42081c00914ce040c2e182aa8207018c0048a468197018c0818b1909c62cf41f380ca8207002451940cb8b2e4ad2060c5af0b3217242c680c08013040c00480cb2bfa330c19fd71b193d0c3e019815705862182060c81d2446495c40f876b0b320fcc4e4983701820514161d22303f6106c11f87f482d706d4c1041038012018c5e540098012059c16180bb0b5e044c4ac8429184502ee0b38387058500260b380090196140416180bb05e6140405d859902260c3c623810302d50c3e1f485af17ce0e84324852d0be50bce0038c2881770fa42cc82e7081a16bc0fd8113038e02ec71f898d0f9a1f3c0b0815724461dac2e78227301a27fc01642c3907a2cf20f5c2f30f9e2ea4207833e82cf018c0b381eb00bf018c5ce40098196165c02f85010011059e2cc8b1880bf0d340038063176a017c3ea87ff0ade17345ee84c50b89017e47d8b8e801316bc2e488270fae207c3b5840d05860ee40e38e3f00120f949b7400980be001c3c18951241a6034019814502ce029400440cb81963304065800706920c3c3b9886d000e265a1a4c0cb16cd0c3e18783488713488c90f82eb8e72495a0cbc3950da1032e17597f70196065c1c48c45081a05944c6438985d65fdc065819707d210342d781131c7e1f343e78a07131a488c3b584db09ba05940b081570b9e089c1068ccd13d202dc016809705ce0e320cbc007185216bc00383890b92172c71f84dd0f9a324c64592230a96173c3f28c9481972cf4bfb83e3032e) (ReplayFast.packedGroup 6 0x131409d80b7301a1dac40f85cb0e3633a41a689f717690d3634b8ce6861f02d42cc85c50b960c3c40f42ff80121e745e580090f3a02d417f85ad17522f6c31d92ea85ff02d4004879d17520d349758bb505fe1f3a1a6c40b0b32002419d92eb131a3f743e781550d6a208cac743498b3a2ea2196c3ff10bd0c3e004876b2452563c9069247256e526a17fc3b107810bf665c85511985089e06f822685e70fbc40f9239104d089e2d78599044e24cc3bb84db0ed659ec0a042eb9982131466142e9877e03344ce42cf8b5a166473b42c19b2e249205ac0b500120fec19082c1048e033c1098813059704dc0b482c380be261a160c009016a0ecc1fd83212b0a0b0458c859711bd0b065a48009016a0fec0d5427589f62b8205ac009058602d46a788c3253609d41608bca84eb0b0c00480cf0806084c0b48e2d0b26243c123827507d6017c01380fb0272136c95a42758586002494d88c31a9e02d413a8bb485871f1c5b342c1932e0af66318861054f487cae7427597522f6cbd78bc084e30d7c1c1824884a70cbc17441a78db2069a017c02f04e109462cf83bc84830f541ae420d8b3656aa0dcc9a704f1067e00182ca823716ec29241178b361d9207ec057141d03b62cb8278818f1b5c62a4031856600c2060c33b124102ce19d80b281630cec058405f818e090202bc1c7037100f61f882ce806706dc4f8402581fa01a2004c03100c6002408d8e09004a2e742d7803d000e299c59e8c2912b20fdc27188cf23da172c337881d103e1dac914888b307e491c05e80b902ae0d0c0a34025806616bc08d8025001200c47048b3d08360ecc1b340338062017a012c1130062002408d8e0900c62e742d7803d000e2cf46148c4107de13743e4888f041a172c0198157004a207201ec5991679009601282c2806300c402b85af007a0304b0496052c0e1da426d82ea8183015c018811b007a57f411c88330876030201ec05707e6166400483b3007a23d40aa89f30415015e01888ad0236002402b8e0908a6218490f83b3007a108451480d909fa132c5168d65047213cc57040578012046c704803d012e0ecc0f98597032a00c41fa867310661cec72088610d06488c11180df0f02015c05b86d7109e2c8a02bc41d063e4aa40d5403d8062015c528803d022e2a4202bc03d006216bc004811b1c12045c1168a30807b044c0188007007a16641f9805706aa0c3c5fc4057800e071c08d8501006200f408b80ed0012015c12683b320a20e5cbe1831f26ba3162076c3f30b3216bc419841b01d9045e1aa8030807b0024018811b1c12001c0cf83ed04a2045c1dc85970e7615443398b231662390420e831f03561a0c1e3803d2c25094641982c1101221841c48b72833f2c945a9811789ba045a018c0630062067ca0b8a46833f002408d8e09069900c6004811b1c12018c00383b3071a00c404b84cb11ea07cc0b68251176a0fb42d6819f11aa11ec9ba4251863e03cc4af403184a2094cbe1831f0b5a00c458b8a01174d094e2d68031171909465d985ad0061067e5c28673071d051e91181fb0836061415387c08237051c08d8c4482cf16bc2cc85c9103a488c128414782ce046c0a382f30b5e16544ca8a668327488c92b853307c5059e08d816700120ecc1fe95c905e624146114167828e046c0c9819f0b5e16544ca8166833f002408d814703260ecc2d7979d1cc6218490f92812b9a0d3c59a41938b5e001c59b819307ee25440fd8595033e297c27185cb23da207c337876b24520ef468d820b07ae02f405c81590a0651fc0c284c101c61cba0cfc00712a2044c2d7825503260fdc2ca888f25021f240c2925702b2058c0168d1a82cf289c1f78274828f017c08dc25300c6046c0048147033e001c5248a7f0b2e0fb41fe86730e76390453a868314b2213c05b9289042615d42bc816902ea0bf426c41478236067c0318167115a051a0b3ca49106621841f1922328aa2a1a0a3c3d91635046e08d85af033e08b40a38e6310ce1eac35e8a5702ce2a120a3c00714f9046e004811b033e018c0a382530d7a398c33988670f560af451c81550aba213a0a3c00907660ff42ca8063000e28fc33a84e30ce616b436b81470fee0cb420e86830c9e152c6de97e9170e2ee433e89bf05fe257208dc19f02360d4c1a48e6305e221841f1c9a104710d262d7800708d20d221a9c19f07c6046a13ac2752eda152c1a9876887c720cc430886b0ffe1c3c1a9c9a11531046e0cf8063000e0d4c1f1979d0b5a046a1a9ca232f3a28fa15ec3f5147209341a982bc87c72c441ecc5ad08d109d62ca816504e90ee62d6845c871b5494a4981f48693135451542b190ea07d2140c09710ea23d20cfc0630012067c1d9838d012e07cc0ca859707720fb45ed86731066390443086832446088c27380df09a5067e0cf854b056200241d9838d11ea05d40b4859707fa57241f183ed05020d244a980c5251215e433984131c810d260cf82b10012165c2a583490503002415883fd076657241c688f502d205d4031883310c2487c1408bad12a603145d29289082a15e41ec84138d06086a1f1c0090766025c0f9819500c6001c36b895517690e3603180090562001c0cf83fd076657241c6867d0b2e0ee45ed86730e760ff41d995c9117e2fcc62e824d072e444a1dcc00719250e362ab859717a6))) (q (ReplayFast.packedGroup 6 0x16ac03485970b922074413921f0fae359415d840f00422c9a065c031019617b207aca1707522852065c31b07f6224c2b7401180d20044bfb82390b56172406583e5081e0bbc1d082f300d20bc459740cb806201a4bfb8011047216ac2e4881f01ea002440e921f1aca48a40be83fb063649d4065417d802208e41788cc08267018c50f406980ae01a2058d71b047101a60348113006205f4099817d0b5a02c4034811309c6165c11685cb1596207c0d18415245208e43d18e630d9e228c568417d80d2044c2f680b109c616b407685cb103a487c6b28aea82674a44107412da52200c2058c069025a02c4018800900aa018c2cb840f09c61e8c36c8bc0816300c4004805501622f2a096c0690b2e1f1c031971b001200c42718d3d193d02c6483800880d3016c50d80630062002402a89070f8e02c45214063801200942f6403180ae04cc5028031041234dc09985ad034a04b403185ed00d2107c2e08537246205f406f83b303ea132c03c98550986369a031c063158e11a45504069834a04cc1768209025a16b4018806909c6172c40e921f1aca3174bce8b44825b00c469b841f0b8204cc03481ff149e4b845368397025908260d282090266130c2d68133006201a46318227881e2622104c13300b61f1c53741ff8266082450841a5826600c41138ada8267015c11e8133006234dc14b8133006234dc0348537034a05f4005800d0b860ecc23084cb008661542769055212a0d147f341a5801217b40188133110a01a41d982f1150e5a6452c4133847a07fc018806907e200942d68729151500c602d803081cf17b42d58a23149209546b28a40816716bc15540b1ae362a0a018c0b1006208f45d440b1948e00c601880b1119e02ccb8d8a84806316bc0088031119e1b5c438859707e208e42e5881d103e48a4384870b0d760e24054403194e616bc2cb801115320a5c018829d14fa04cc44882f12502205c54b88730622069470480e7106a28ca14ec5af0f6a2a2a14bc05714350a065898409116503d6008823905e203d2113c1eb00110046008801b001108560048acd2c0e2a9a107c009000e2b2450988ad156d08262f6800883ff016c50d40af82d207fc2e0835b0ebe2474057815083d707ac0b4875f0222005447241eb921e0c041e684030426235c21741118b8205d40b4875f05a604420d5c3ef0676092ca539141027506869b89525042904eebb2983e81fb195418380c182b6057c5b440bb89e222ba05ac5750431016e0128465004a015c55c8d37004a015c55c929100ae009457a802500ae02d402d80c1143e170c38d802500ae03b41f280110b562b6c205908f25ca02ec22c40c180b61edc060405b804a015c55c80251182015c02d8ae3004a015c57a80fd00ae009409d8acf12d20e84560413b80ae2aaa07ec02500ae2aac454868319cd016e02b8025016a009402b8af5004a03f402b8aab143e0f9401280570b5604ec56d840b085a26343e787d30f2622e45608fdd00b6349209dc05715b6172c20582f28183009406080110ff2245495f8d6e81771edc19140b5818201a455b40258012009419083fb0766110420381ab016a068405d85af03d6136c26e820929be04ec43987770ac61c540c282250d06236ca214209804a002419083fb03d602d405d84db076611042038227027d07ae05d85af004a002419083b3016a16642e5881f03d604ee3b583fb08820f34ac78d1b1afe5e0c09d41eb817616bc05a8599004a002419085cb103e1dac1fd83b30882101c49980df03ea082409b40bb804a002419081a107f656145e985ad017506861d981678b520a041af40bb8012009419083fb035656140b385c5016a02ec430886b243e1ffc940844b175502ee2cc80bb0b1a155c5ed41678b5a00941d9800906420fecab79585035611041e7805f0b8a1e441e6832d02ce022ca6f82970a461b1c4d186ef2ea60b6c74281430262048c3c68b8482cf0094004832107f656142e2805f076602d42cc81f303ea11840aa81b502ce207c2e3855117b9059e914876b07ee5974107866d027702dca5240258012059c18e8025016a166408081a1012e139c09d80b707ee1f2468d41a18012059c18e82a90f8e00942d780b50b3215242e5881f0fde0b3a0b3c1670f8e00942d780b50b3206842e481eb0ed2218429892470a1233020f5d21f13420e24ae6868b18cd068640e881f243e1dacae6868b03d5059e28081670f8e009419f82ea82cf1f1c01285af016a16640b381a10a4e02cc2a489990b95059e3e38025016a044c2a481668343044c05a80250f8e318c4e282fd09a1059e2d785990b96207491187f324ae16bc2cc85cb103e1dac40e921f2b9e3d9c36b897318ce14b4c1f888b034205840b34269924e23343664025804a0bfc5e5405b8d3619bc0fc977306860d2c3cb829d053e0a9402d826906c50bfe05a82ff00120c7401285ad0691009600482ff063a02d42cc802505d21e6426d84e7061e16b4631928110f21ffc17e85c6834f099c0d3430f87de16644c242ff85fe00243ce8bca85ff0c3c17f8315016a166404b810109ce04ec05b980d0ee621b400482a90f3a5eec5ed979d0cda2ed490c94f309710c562d6800905fe1e742e280b5020216642e5881f081e135c34187ef06290c3e2d685c300120bfc05a81010f3a1664187809709ce) (q (ReplayFast.packedGroup 6 0x100c4b18dbd12a60f3c4b740e5880607f44b18953002a1aba02ad581294900de201801b047207f410b890f01ea0aa402a85b70b4609142eb8015002e06d44bc8471010e080c07289d702a21a3c996830b0dd21b8c375907b20ca401c8428801006e422a02ac00701ea041c201821700aa1b3c29a80071502292c54e89031b05041e00d823901ea243c072c10701c903d60f5842301e904ce0038a8114ee2a3c54497af153903d600d823901ea100c0fe81330b46091400b88f726b605460da85bd0bae608437585872cfa1362099c0070a6a02a207ac01b0472260407a85bd112a504c31040f5803608e4487869501cb25dc2a240dd800e2a04544820d15390126201857709f62914496401b800e006caf380dd000e006caf38a9a8037006c02495d901ea04cc072801b25222ed4398867d21a20e243e698068267012400d808501ca2ed4b8d8c7e81eb320c072c0490036576402480e52455039e2cd959681cb01242d1801b01ea1bc407382af065603940bc82172bde148c1e1950500964d0c77a40f58092006c29380e7252204cc072c0f501c904ce0bc95ef2a0a4e840f7801d038904462dd888281cf4a6c07380f588560f94b9b87cf122232b2073d29b01cb265c3ee886080631af401840af950e248c4a04049800e325c00d804907fa107470480af2fd20ecc6de80e5000e19f4b2c89d300c9039600383f1186e313435e859b006102be00d8907009101a6003824d2cb219f482d4065800e306a024c05700364a440038bdf000e0fc42d98197196100961d08a5a80370094af3801b18a60094af3801b0b6201242b093cf09b61064398886e80930094af3801b00925c445da4049804a579c00d8a7c804b001c00d8025018e29dc014c00701b90096003801b004a3824014885d1902326c0f5859b1aca30bc43983f50ce65a8a014c007005203740038a4b2e362a22014c007150232045dd80e50d1656f2012c02500520ec4927859300ae163c1f580ed006340a43844029800e006c64b4025800e006c01280dd015100960038a81177632241f5975d0049006e00d80310a3215842d18d99005201246318069042e05e4af783c3046e5414055939300ca0c02034c42b18b900a601885a30036146407383270d7a140429380d70052021c0ba8111015e422a024c0310036039c03493cf09b6168c6cc80d7009201742d8939680bb19cc6224049842e05e4af783c32a0a510418081f500961bc429140298b46035c04388dd0a320c9c9e785bb03fa071c9d0842f2a0a0f0c11b8235060217ec264802900920544ae98f3f226245f43ba91730c7e122c02e4031800e31d400380f5084a14d401840f5800e03d429a8e090266359443992291cc6018a099c00700d232d207ac007151e5bb4704887312222a72076c0071961039e0f5801a8063001c2158a888037006c0188ba925d61f34065d21f2dd9006e00d80312536109419383f1081a420c21683890f9902a60038a9a80370fc401880a90036103421687cf2452398c63840a9952e166c35e8031081a3f72008c007002100c6018956518c600c4ab28bcb2e2202a2059c673187102a60189565151500c6003803117a22ebc7048be300d3398c2d888fe806300c402dc00718e900c600381fb0062039420b805b1c124a6c61f82a30ce61c1c3bb95511949016e018805700b6018e0038cd880b7105c07285b309e2398c4309223243e08a40ca844f02aa1ce41274057800e3312018c00707e22a3c53b8a4b1c1216cc54e86bd0b36551c94040258816596ca48401b8b663602008c663186d0026132800780624a440048007118200c448080690b86009400d83ff0e36004402b805b13ca22d4073405b8022002400388c100622404012859700c6290c07a8bbc80af00440048007118200c44808069004a165c03185ab162a288c1f582808023170c0048007118200c4480871b00d200942cb80630b56006c1ff971b016648a43e38b5d07ee59744f2867103e2152c054400980b6002402b81330022505c614400980ae0024076801101962b8a02bc009002201a402b40cb8bda154c065400981da0044018800907f60c6cac2817d236e2ed20bec01101da00241fd8031063656142cb80691456226458840ed81da04cc00888b5190504ce0088a7c81db00440348a2b0d822d4202bc0571545004602d8011026605f402b80ed0b5a01a401881b91086172c45a881f102a1a320bec011052d04ce02b806915550046008859900c616ac004803102fa04cc008817d116a166403185ab09c61fac2e5417d80220024018817d06360fec8db9585148d05f6031812d151504ce18d83fb11f1004600880630b56002403480310b2e04cc0be831b07f6561427185cb103a0e2458c417d80c604cc03485970b56138c2e5881d243e16ac11382ba826701a4519412d88562a1207ac4150db2138c3d1401180b600440be85ad025a16642e4881d103e487c3b594ad01ea032c0998d6513da582450a40f58b5a16642e4881f0ed652b441387d7103a487c03480f52ee6234410a838b0bd904b609980110b2e16b42e4881d243e05f40348d65154a0adc0968b1282fb05f42cc80630ade207c3b5983f24525dcc4ba92470d6a0d0c0d5905682fb018c2d5803100120aa4034817d083a0c6c1fd85970b92207490f92a71aca5614589417d80c6) (ReplayFast.packedGroup 6 0x592c7ee405388d200140f9800500be25dc0488053057e05ec0fa405380be00140da8977012203340d78271026e04040fa804f009a0b7c2f792a1286601da024c04906420fec0028441079e017c029846903e5014e4bb8091019a5efc0fa40499a6e0614076971b069d0016002805307620ecc0618027921e091c06784030596084a002c7990b7a017c0e38049036a079c0f28977035e0924487805304e204dc0808027256e096cb6e80770dea196c44b85ef233245d48c091a11ff246443078507000901de29e980f0479009e0f381af036a09240f282b30dba0b7c01385ef0c4650949508939231a0fec21440498092014e1d882be8093090402481ed0322139c2de85412aea13ec3918053040e0b7c0938076840f17bca1980e58a7a0392029c5bd0a8213ec2a280530492081c14240538b7a15042bb8e2d0b1616242c3957503da03ec3a5831707fe499c184958a804f092401382df2572014a0c8c191002e10ca0c8c0490b7a07b478b98212aea01340c885771c5910ce024805f13d6009c02681ec8483012409f8141019a017c07d8275004d01262de805f012e022c45394bd09f60afc297846500925e0c028843300c9012604b805f114e52f404592d9012213ec32385bd057e57841e287910482148c0289175232201247fc446980be02444bb89eb114d119632b8fba869b079c3934281850223cc1a44303853a0d7c187834d0a9a0c0a230c3eb2b3110a6089871b04c2091414e82a305a60abc2da842888bb03b41cd806488b712cc022847487e707641f94459a19e14ac85d44578b66066c4754453879e5e140d54007800e59fa15fc007057d09e60038278889f001c31c444d800e2c2a225c007119510ee00397ce8863001cb2c4421800e2aea209c0072b89100600395a487e7001c95843ed800e32da1f3c00715a50f8e0038a8887bb001c53b43d9800e30921ebc007175d0f560038adc878f001c2b243bf800e33721dec00718c10ee60038b648753001c6404395800e32aa1c7c00719490e2e0038a9c8713001c5f14367800e2c221b1c00719690d7e0038cc886bb001c63c4355800e33521a9c00717010d3e0038cda869b001c6654349800e2f621a1c007163d0cf60038bc6865b001c5dd4327800e2f4218ac00714950c460038afa861f001c65f430b800e267a183c007185d0c060038a8085ff001c57242fd800e326a17ac00719390bce0038c8885e3001c57842ef800e2ac2176c00714d50bae0038ba085d3001c62442db800e30fa169c00712910b3e0038ac48577001c60f42b7800e2ffa157c00717e90aae0038be88547001c5ca429f800e302214ec00718190a5e0038b6c8503001c5ba426f800e2d6a132c00716fd09560038a36849f001c60e4245800e2cca11fc00714b508f60038c14846b001c510422d800e2d3a114c00718f5089e0038c68842f001c6684215800e31ba107c0071885083620d85b50ea221cc3bb8d83044a1b3c36942098b6a1fa2055c0ab02465e5a101c40f12f907fe6cf944081eb168c92780f483e316ec9d1931b0a8d07ae287956b0a190716661971b179506e659680bf17cd06ae1e194a28347001c84b8ef9201207cc0e8827881d3168c9d540c3800e05f466240a78b3e0fac98494730cba1ee43e687cf0d721aec33787a1047e1dac298815702c20d0c3e080a701861d1c38e87950e5603a4344826e832f001c5bd4185800e2f7a0bec021000e0fac66d8c97080232c20bcc007192d0086010817902fa0e1c20781f907ce21fc64a83a1067a31cca998b9282fb05f42d8840f24b2218490f96ed0e2a1a0c4a3894302022ea20bece3f0f9a488c90f81852b9a037c341894282f3103c0be8b590ce605e458e953316c62d34151899282f319cc1f382f5169a13a41bb81010b26238499b402182f2068c2078197188e16e42748681015e24345dc924710da1f5c0108b92832f16e4274868107d216d4394819718ee5e7462941a3834605e20d2c4e911b20dda0d1c5b10346559c0cb83e90e525e7463841a38b620fa43948c53032f13a41bb8101283505e60bc817d015e2d020becb5508562d7a0bccb19081a2d5459683a11282559c5bb40d58e42115c01540af89d20ba204cc01b0472009407a80d7013229f420780d5072a02ba06ac941152d009600380f5003608e406a8a4b002a2a04535840d000e006c11c802512823834b568a9c804b001c01240f5803608e40fe81790b4a03d4b554179800e005433e81790a6a168c97a84db01ae237461c8c83198232e435e859b0ce64344856849f0e0905e60a880d7003608e404c80d5002a05e4073cb9d081e039c5ed4179802a0fac0bc8c29081a10b448d8c4482f3054406b88dd081a168c00a867d25ea136c71f87d30e6e039c666805d21a21a8c24f90ac82a3001c29a40f58e060f72072c0071c0a305202cc9b100b203943f6849d238d039625491be80ab02b41014049800e141c66c4015803608e401b8919000e00dc132801b047200dc1d989631026100c0fe8055086e005404384ed02a24a242bb857512fe1abc29f4015803608e401b83b312c6204c4bc80150192012494493850af6039202ac037003608e41d98813080636f41e780f509da01540a8c963019223944bb967d2dc503d61d98963102625e407a80c92afa5292083c4030b0a239416d40f59026))))) (q (q (q (ReplayFast.packedGroup 6 0x30c38d8126839326ec10381c903ae4032103cf01039a3b92093cff11e16436483c81d707aa0b3c13382f0815f05541b287af053a09145f692048043081c0108127000a008410380af038b61042bb84eb0fb2176a0d7c6e9270902be19080052b0e05f405781c5193d049e1d881ae818760f425e4021800a0824103831d064213a41bb805f0042030c15e8221132d030e01083770b26017c27495870412081c18e840d01860fa421687cd0f9e488c3b5821481872d245bb95cf07d621cc43d92290fae398c4318b5507260862010c32101862f2c1bb857d0af615dc02f84e92b0e081c093802104430ec410cc1f503e63704495412784122f6c18e8ba900be081c190816b08462f04bd78bb507fe249409394bd0b0a279a10ac40d301a082c05b8155044204e2057c0af0009084e2098227082e0c9a104c2090b420012104c3770009081e0948005026a203a0fbc579287906c655f92f4834b103c42c40b58b46006c05a417f8ce633b20bdc3f91101030e0da81a51a6e34ec0028d6f03621e641e683c30e3610c433e80c323f605ec1d881f682f705ec67b817f08e23dd20fbcfb303e907563779814838307047998f38838321f4250849522d106debda81b722ee12ac8bc41b7892a125c8c541b5834a085a0d6c67307ea10241ce9598832316ec2bf4171988a057413c414f988e471436c8c32821f1c6444e410789ca0822034c05b021e019418d82e9005205e4083831b00d104561fa870b24b2166c132410f80b60c7c0838115021e0c6c17683f5047e10741f18397073e0c0411a96cb071610542cd870b10c2488c90f8d651532589418a81fb1c82360c341837f06f2088c3e080df0542257418c410f822a043c18d8f28822b0c7c18d814e821f10fc1d78008820f0c7c18d8107087e10e4225814f083a0ebc17683f5047e07dc001824b04ba097cbf48301001e17a412a83b306720f8c11a83e10f5a0472083c31b08620454225831b020e10f40b895b32926548c08782aa82e35fa4a4995232b665d2414894170489045618d831f022a053e33982ec822b041c18f823f0636524ca9195b3021f5d241484107863e040e01480a8809b013446a92c926e9032606489771a3d037600d8919047102d6a9a8a9880e73c147c981151f8101c6038886903b6076476e40719dd240c40eb8fd6807b19cc59e401f8ce62e72009c41f1a76004c01e83fd1b1a564c2bb85bf1b6a107cb0f919d1b5e007a01ec03d002636d413c841f0b7e4b84256851907fa271c10981551a6e0f8c11f839f125e037201ec0131b1a00f405a8744807b00f40098db504f216fc20f961f1b1a14640388103020e01cc218867d038204141ef810f018f0ef445d80c6820f10fc225410387fa004c0898d8d00e2564c2bb801e80e7004c2df84ad0a324a441ae401faf6206b40098db504f2107c2df92e1095a14641fe84310cfa0ebc37a97e9303a007c15b829f1176093a038c1130026107c2df92e1036e12b4b0f851907fa271c1098071035a3cc44e784ed020e24f40814071807a004c6da82790b7e12b428c831b077a0d7445d892f018d00f60098d8d1b6a09e420f85bf25c212b428c82e700e602d401e8071009e01340a7844b10ca019421f807d1e1a5c14377829306c5053e20f80130b7e4b844e38d8d00e602d4089851907fa3cc449e84bb09d902d6020803f278500f601e8519010710c4ba2403d822651aa009cd370472006cbe3896b007a07541fe85c112e2004c109403d9a6e08e400d841f07fa00f467e80d1016a4b8201ecd370472006c13c92910a3200f444297c712d6020c1f183dd2d3a08fa041c3fd00e205240098191016901c628c81b5278500f620f948b07fa107c04180c91a6e08e400d827925221464a37800100e251340da88e502e2164c1f183dd029e0e2c20882a10a9e00f41d7830083ab34dc11c801b083e0ff467e944b11da4b82041c219010615d4b0f41c1a1363c140ea8fea8107084c10c93c90105004e20f972b00264b820dac1130192107c06882b90472006ca26822b0aea587c0e0814f058e5ec40d681130472006c37a827d2eb2603c032414f883e0ff40fe81b52e564b840a7801307c215eca2641b5883e0ff42ba85830f1251320c8c41f2c46239208ec32f02b65e7a080c2cf03360a8a03bc17d0769014e218867d230d0126076920b00ad009e02792bc800b01240298191004e030c0da83ff03221e7403b80530092001408e82a902021e4438d8215040e085a10ac31307a21a0c15182bb0bd60a7a103c701113e58aa08ec1b5032201dc08e827f058219144228216823b085402481b5032201dc0028207048204dc0328f1f29d20472120c05f01f624ac0fa4215832201dc002813f05620502103c30f042a08f4b3a8394836b01dc00281ae832301dc00282bf032206be49884e711ea05ec529419180921c6c0c8419fa1be428c78590b50532128c11e4191857e0b0403b911f042d049e0668f8c80ef017c45382010122091c04580970092001403b82bf07fe109c077836d06e2067c35a964b080e3f7402b40778122091c045809700a60124002805f00ee030c21380ef07fe0dc4377908e80ef014c024800500ee040438d86ff0dfa1aa417296c3062501de12380970092014c06182c113520014045805f084e0ffc04880ef29be0c0c20083710d6a) (q (ReplayFast.packedGroup 6 0x5c4419683972d321a2c13640c9819201340d38005009a02a408a833d2e220ef208ac05b00ca00140548103009a099cb8882330d16562c844404d9c9e0c6c11b843f00ca14dc08a81f50016013208ac0050206019472780691b6a08e40548537012a05dc22781150751069e0cb91b7030905de20f85c125c206540028db5047202a41fd958500d2069c1cb83950ca605da0d3c1770ca6069c1ca41778d16094cb7697030729040e0028102822b13843298114819300144098015003605dcae380c9047108de2258235800a02a2119c32d072e0ecc893422d8b3e1cec07241cd839a1922115c3eb07ea0b6a113c22705e60fa4137422787ca0fbc14b4223820a08e2008c011075102fe08980be818704cc11c40bf817e0ba2057c13305e90296045834c80f701ec05780a501863d6a110c5a128e254c210ccd83042b5d9c43942098ce60c1a0c5c2ff03160f9a0f0c67317cd06ce15582cf048a5d6c15b40bf815202fc0cb40fd952202fc5b740c181fa03045a841a393b6013cc224181a826175a09dc13b207646940e78f5a827704ec81781d11e8904ee0e981db1dd504ce099801302a205ba099c197020a09e409980ed07320cbc0d1964b07e206042df81f902b615ac09d87690496018c27984150f820a840d98ced086219b41fd82dd063601a421f810b2d3201920d9c44b02dd068e0828133033f5e7417788bb0771031e1ea80c706b904ce0998178830304cc0bc810504f24a440c08057080234520c0c105252204cc11683b9076a0914b6e969882df03dc054413381ee040a082d60d026606cc0f981ef0082041413a83c8826706cc2a286eb036604cc3bf953482671bacb1283b10f3206cc6da8725089604ca08acd650d162efa07bcd3700ae068c20580f7068206040b7814e81ef05bc0cf81a305d219cc0c083eb01ee0d4c1dc895b07220e7443082ef070a045207bc19f1c5203dc2cd806281ef067c07b827902de068c174867303020fac38581ad10c2032c1f641a3a522016a0c0c19f252206040d181e1045a10041a041e183c2068c0cf818108160d041dc964b035907860d1819f046606041f5929105de0f5492c886107220bc20d1c19f02de060459e859f25220f6420584311a49067e0b784310cfa0afc843416f9a6e1c6c001908e809310c4b2597bb10da1f5c0244125800649ba07fcb1930522de2075c3ff1fba349435a844481cb1a2cae788172aae20fc43940c3815e123c7b440af80f60294252848d1eb9029625484a713f101ee4dc96b7095612548e940618aee52d2019c3c32d41009e3118026804304a4a0d4007800e0e9c1cf8c9e800f0be4605400380420c741908003026a04bc09480070b7207dc4a1868104f21a0c030807b1ade34ec11b8143079e0b8c02180331982327c3f08cc280f7001c1bb832100c2008413c8003026a561c18e85770b721a045e58cc118c62d9c20b845707ee5c3c6618db70ed101860018007026a16e4340958700420c7403083eb081e10b43e687cf243e1dac03d8b192b9e2d2203dc2792e262f6cae78c7080c3000c0948007128604d42ed802104f216e434081f72b0e04bc03c831d1ade34ec11b814326b6103c0ca83cd079e0b8c021826300664bbc4fe802b07d610b43e787d10ed61d9c030807b2e261b5203dc1dd03c205742a78b7880c3335c36c8cac800f000c094812f00f2008418e83210566044c03d8007043a35bc21094df0e3606540578f9720f23f141db8061014a1f4407587670e9e07743a4869c815f537c113829d2be20e3a003c0650642015c0018135025202bc03d93ed0f9e0c7400383a7025204d40cb88a528364facb2588ab00c502bea0d8e2c80f7008413c4003804209e4001837709d201ec18e80af104a1772057c00309d216e4340807b0186249402c84e906ee203c2ee80df01fe1a0caab8bd2800703940018155018601ec010831d064204941c9836506d21c6c057816f04c2501437b416f853a0914093c59f11c502be38d952f015d049638d81250d960daca1b964f033e4b2409341258df2225c37f40e58006030c03d805f0642561c06783df01f604e40728a1906ca1c6c42640e58186000c02f83df00f622c4ac38021064203940928075024f1c6c6b1911f0479049621081a281cb033c00180c31c5a15dc0b794e12b0e008419080e50a76608438d844d20290396001805f01860f7c07d8e2d0af215d40b780cf29c201ec458958707fe0c7403a84d901ca260c0a182e281cb039444b97cd07b5000e0e481c301860ffc18e8321024a000c16682c504ae0d5c093813901fe0b0c100842307c1049e010831d09d2049c27483210e350496010831d06420494274871b024f2194093412580420c7409285db2ce6049a092c3ff00420c743788375079a0ccc69d9725095e0f6a061c02106420afcac385b909d21a04061407b80420c84273807b057e561c2dc868104f2030e0c683b5038501ee01080c304f2139c2ed8125027203fc07d820903864a740d1807b1dca084e0ed900c84131bd425e42078c9a2352092c0c309ce049440740c387fe139c02f8021063a0c8406180b7019e0b3421096730e361ebc14e82030489030e273813901fe03ec49f820702aa030c06f842104264a741048365042a193414e829f04760a8a10ac2ef240a0c42104d009089a12f42338544840f) (ReplayFast.packedGroup 6 0x175c55f80d5047203c403bc077179d05f6136828502fa00940f385b9043e16841bb85d704721bac06a417d84da09d414280a503ce07a4379852307621bb406a823902fa331c5b589b3190d09d613a90bb219e08948554285804a079c0b04281a1b242d412f90de84eb09d4122825f214909d685c8233215109c6373862484db025c1368239083609c40158d8310f21df4a2986eb21b214ac860427183ce1b3c06a426d804a079c135c77f3081089ec2084e5283505862db854100ce15dc2eb415787fe0b8208ac5790229054e8b79179044a462a062d16d048a45a205ac94d2375029601280b503d2168c21783c5274204c40628061014902d601280f503ce006c05a8067047104ae33e8f9b1f323e8c7d0828b03c103c62dd92e1079a50e4048812b01e201840a940c38b764b841e69841153e0d6a05cc459201d02be6dd8522804b00940548005076205e4032802501520ec415f94932f860ba2012c113004a0ecc02b4025804a02bc0764025815200a401240af82ae02a421283930052089c06181f90172256c05740c3815200a4137842b0185055e054842503ce0e4c21d8029076e089c3e6921f02ae09bc1a1842b0b6a360c6ed95cd04721b3c06f8683280d055e054802902f202e60328393015201e419783b70fa61e4c3e792290ed61f3420487b9125214c468d89750f8219840b08157017209ac14d426581aa08e2131c483078d008e250802284c3194c011425f893e008a040c08100450976270802284b7126c01142558aaa008a129c4970045091e24a8022848b124c01142418922008a11fc48f004508f62468022846f122c01142338912008a112c4870045085e242802283e312ac01141358ca2008a010c1350041060e0c181f08133109404c4025884a009207ac11301e9083e30e845a839b168c9d0804110b500b64c8802d2f21061e2da859f030e07344714017802e26920e0c51726d506de01181c125a606da0eec499004506d611584130eb210c435f8062834f58bc97541818646000c19441778ab6008a0b5c44b0151051e5f38c0b19e62e3a0a2c61f2cbd0476577852b0a5240aa06ac0d51b5104668118aef0a5a45fa03fc07f0045042e33e8177003e3e4a084c1f5038609e2038c787021201c2042c0852109016602c84bf004504260e581d3039e3b82081d087210a1a6c84040fd805205e2060c1c70181038e231810880f712f403d802281c314f40114085a1021a64844402381c2021464580fd0046038c2b58b6e810b021401180e316de03f46bc8ccc810b085c38c82170f96085c2d083f90d960ebc37f86f90c861b8419a86ad0d8a0dba011c0fd0206042c10b8719004602140718bb3118e069c08e410b842e043c5e941038ed2488cb738ca680471da4911821702061c6408c81450472042c35e802319a50516a2a8ca68233021413c8119042e231c38c80e316de056c19d8085023b06347f8411982061da43d98bd70c4e329a085c77310da038c9238b6e8207085c38c8ca7042e16dc0718b6f07de0cec3b687ab0ece021413c815b073204741a8824b02062f4c20f91b1118e54d40ca82d503ba01e4ab981811d622ba470241038ed2488cb7340fd84f202160a283b3010a13dc37c4085810a040c0a280fd0c36196c2f895610aea364207ec085028a55bc1d980e30216110c18f950101fa036433e8f911f0e3e4c7c0829503c1042e0a283b302061aa404293592ade038c2dc84e92a6e175c6c883252f9615dc2bc857b0bca18a41fd95d72f4a00cc0b597a32a2e5b82042c10326b205141d9884d07660514ab7810326b21b0c0428ca7021e575420e810b0db200aca7786e5028e303a085c0e316de278c5eb823918da044c116408587f20514aea83cd10be107408193592ade0ecc29385b72a6a15dc08597ff03020cec0e386e5028e021484b90992122419c1e3860910225432042c08502320eac3df87bd102220e41e3906d290a42a20a3c6372e320dac09a804329510466867906f078e202c98085e72175040e0818118828b051438c810381c62dbc6da8ca702060d548149258828b1c6408cc0e316de040c92c88610ce60d242cf8ca705020ecc345924b00d241ea081c04d041d038e10b922b0e3203860428cb8817b103c2fc87cd243e0e8c2da88c51b0604643244085881e02140da810316de0fa421689d5126e2f4c3e687cf0b6a5c44911921f046e48a438a8713244e0894907980d04161a1c34280e301c202f40a281472cba1cbc35386710bc5040e0da80850206085c21280f504f22f4c01c8ca6836b040c548408582062a4410e8c0f0206085c212808516de24dc0da408581ea09e4050807d1dee0ca4042832a836b081411b8232820708f40da8103036a16d411e83e90006329cb8d8c0f0736423c324907b199e065403341b5836a2f4a11ec2172b822dba11dc82f226904660ca86cf023208e2119c11307d20814c06820b17a603f408998070f9e1f5c11d887b046508ee10b85b104721d440828ccd1af209e2119d229248e569c11d8ccd046609442858925215108ee10b875104721b6465342378b3e2dba119cc8b2eda33320d3c1552a7618020bbc7c3148d04562c085d681fb03f46204103870e310201bd5872bce00da064c5b700c26072026c237000a02a40818065009a0324034843f06360454b88833c822b))) (q (ReplayFast.packedGroup 6 0x1fc0508f0081b7036c05480e7022e04661b984790211039e06d80a901ce045e28d871930a1039eb6680dba56e02a439f94f28193089cbea88f0816302a40098a47123202c454240c1823a046205dc25f032d02461238245044a3bdc8428dbb20f901260018140805f0f0caa6402380463c0485482372171008e1368023048e4292010c5d30e8500665e781991945000e02485b909d21a0400c8091005e057c001802103d230f46638b6b11421dcc4368019000600bc0af92591879024600c802f03d2335c5bc802f053e00642af80210a862292017c04906ee000c33e80492b8200bc010829f02be15dc2d08091017643440bb818717b502ee02484e9044e4e140948220812315dc02495c10b6e0a7c001801f007a0a6c20683f71aa610b2017c02f0092176c001867d0042012427590d902ee0174871402f8f96012200cc0e70032000c33e90d10122000c33e80210176066c293829f20220f6c721909b03b23faa00cc0210182024405d829f02be000c073867d0676066c2d985271bc603247778db303b6075c8198fdb06ca0da41b083590302405c82482f705ce185480e802f051200645c540c9838e06fa060c049018213ac0018091004202ec0cd8527038e0a7c06d80c90a2e0f6c25c807b0c3a52e495e86cb06e6090c09c40e78176149c0108003053660a40a792230f9a2032064c0030cfa40fc064904281b7012427585db0042071c14f8003097201ec30e804b29721bbc37a92bd06e638a40b9900d306606f2060c0210176066c29381c7053e095414e81bf0181032634b8816818340ec81f82411dd902460f4800302be008405d80c3012203240608b3d16a22ca408b8b688183057c01080c1033616cc20d93c6819360a45048777074e0e8c3b58b251af22ff205dc0c90176008414f8003009207a459e8b110ce61c34ab38bda81930a7c0af8bcb01760a7c0108003019238a407340c987d6252c58940bb8176032409380db0726103c14f80030b3e007c2304127824e0a7c001812e824f00841d38126825f05fc5c140db80420a7c001815502ba2f6c365968481930a7c0af8bca81770a7c0488bdb0042153c14f800301925c4c3b9886d017649645cb40c980420a7c0af800317365d7c5d8409181b60122012c0e127e604ba010c27901920084048804880430324010804904f2009437a956c804b01240af8181004a13a40a240518b6e079c3e584f303ca01420a2d38300b253d4a30412f825e051412282531ed505167af81f123b103ce2db981d1b390326010804904f203cc27480c8825f3dc48fa824723bd032602485db053e01dc06486f500b2559c23840db8b42036a079c021009209e427580970bb6022c079804909d6025c30e807a81e70a7c02484eb012e176c06489090115036e1bb8048819327040d4808b8dea0162010c04904f200840458091812e0712045c1e9000601240af8181053a4e0c9c0857b011607cc08480db032a03240a288d500060a7c0af8146811701240fb815f000604a40978091011618c44a188a712ee0c1417d82a103dd036e084872300b1008613c829f0006008409781f303d2036a010c02101e50a8621384050f110086024802106ed038ea49951d01c6546a079c27902be01240c0829f03e604244e0814901e613a409c426798e232b41338c16853f057c9488180853b13a4024429b82be000c05942819e02091477e426f84de42d20c3ccc1030e2dda137d0d900463c2a12dd4f5043e05020c3c40f07d2061a11fc2810ba6054e0a9823f2156085c85d423f84b608fc852425f82b603f2119c2e700d2115207bc0f7030a0664076419f833e0bbc1b3979d05fd067e031819f075209bc07e8d7901521da407b92232dce0cb20cfc19f00c5052e2fb814b2d8d054e85b90a704664312062c153018a08cc12f91768533420c294907e852f4f0c7a7818e852701fc7854291868a400a145d64904e9080e1018b0c84e33dbc7b982451ec109b677e82251df5093e05181d52435006e00d8238849b511c990422b84ea013c42842218dd201ea0f4d5c10091057e02484e926b1045e1fa824d074a057c35e87b1022d079e2db85a10bae13cc33d9844836b095441b417d9df2425c0e8900881e3537c224827c814b168c00d95350471015e1fc83ad1d0101260528057009203dc193404988ba000c02b80490b3603dc00f841308c1015e0528057014a000c024821d0a0211740da40a58092000c03480f7030a0ba42cd873a8093012403182bf1c5201a420c8003014a030e1fb83f51679029634580f700ca10c4b258e410e161ea417540498092018c099818508361fcc3e692c300ad012606180f7057e000c1158049070a0d7c1b1824f073606d2024c0c301ee108405282bf000638a402440c380d20afc07b800300c638a41c2844d12aa0a8c1758a01068502961b3835f071228241df404984f2012402b40778766009601281e703d209b40618077287203c4b60804504e901de0618221008a11c41d8817d014a00940f381e90ec201dc06a86eb04e101de03b8238844300940f4828b0a461bc4110428b818609b40be81e905021bc45ed82858e3e25b2061c1e7004a02540f480c303d2079c012817d02c2025c11c8095050a0e4c1db88470f990a160618bca82170364085426d82fa029401281e703d20ec437a86ed0b72) (q (ReplayFast.packedGroup 6 0x1074014891f002205ec0054011802602a400186190cce19e2005c0090c8a0a0c0058029297201d4a5d8011002602a400180170366062c01780f7202900be37a807080530024ad1952f0096004c054800307f6159c96f94772f010046014800929761914ad1828300ea071c00980a9000604fc09b94e9086219f48b8917b1e7a409c8cc84cf0dd24382004c03b001226d402583af002602a4001817b079a00441ff80a30dde0dc4374804d003a00bc046929d0a8a0152017c04b002602a4001803b001226d41d780a30dd200440268043013e4b449ca857300a900260258065005e1bd4004402f80ca004402583fb0076004c054800325060494229802f0262048c3ad84d280cb012c00980a9000605ec1d781d50145015600980a90006223406083ec802300eca8e80130152000c025805500ca119c82780670dea1bbc8ae916300d2093c008888d03c63fd41a58509015e0bf2034c03b2a3a00ec00980a9000601a4810888d01ee0bc2034c01d00da4a741b980af033d019e01d951d002602a4001904f00ca119c02a804b22ce55bc37983af033e004405786030475019633e803b2a3a004c0548003209e0e4c025806700ca0a1c89a86ef22620d1c10483f9302a1102033c03b2a3a004c0548003209e01540cb801d233244bc37786e9050e465c87082ab05461854352863d06fa0fdc2cf8e410e761a144144055809600eca8e80130152000c218867d00aa0e4c0518dbd0dde1ba4c0a90e1209e44bc1be801080ab19f421880130152000c8cc86f522c1014e00e801305460b4c11682ae8077019400980a9000600ec832907b051a3bda027d4a70c560162025c71b002602a4018c003211d00a600982348043000c022804a803b004c0b7400d801a002c01f82728027004c13c801d02a201340cb804f010500760a8804d086219f40898205017e03640188fa28027054400e80130042014c0c28029038e02ec7ef841f1356522a029c069002603f40cb8113003a08e42b580cb0ed10086014801301fa02ec0cb8113003a08e40e3821d03360084034859f1359008680381c11fbd004e00e81c7002600842268852803b04cc0c281510052071c00e8197017613340cf401d822605acb8880690052071c1fe801d00a6228c063841d1b7a3bdc485806680a701a436786eb00a61e3c220841d0779014e3bd83a88043014c010804f02260074473405381ae0082027c02102260372023c1e30a81008603482e70026029a00ec1130026008400e801b04f2013c02381bf0161013e009801d0226006c0df90070042044c00e801b04f201f411c801302010076010811307fa004c0298087009e10c433e801d2b2615dcc10938f141a27ea00ec27900f2044c02a80732a0a00740dd404f810e044c010804f00a605ac03c80d1017a02b4bef40bd8026283405e40d18226008413c816b00ce02c205ec27907fa004c0fe8109085e072421a857b0d625bf2056c2790b7a0084841805503ae00a44168fdf005203441fe81fd029218b4108935300ea4fc447789af0b22131c7e6805a810f044c010805304f205ac2de8079002607f40238437021202c40a4938f037602f4014818f052e5094a82934505a1014e010804d086219f40189086809f008403c83fd009e3824026808704ba00c40294087897a12e430e92bd02ea5fba027c113004205ac03c801304f201fc25e84b90c3a021c95e938f009e0722043c4f3035d015684181d1200d011e21f816a8043044ca9d80db04f20294010843503ca006c2d192f5014a1744a9d81692bce0054a9083fd03fa6104acf808700a9008606d8279022601e400d85a325ea02942e895212a76011c00a92db1c12579c1fe81fd03e625dc0569841004224b421b81b681b74d64272807e817b11f46e640b180f205f40e78212814f0614b88805a8133188c27c4037a9e60b7c31193e08063000ca358068805b00dc53e8a85005a2a2c0548719075e00c452380b114665c6c54c820d152e036c86c8ce5216900b60188a470b6a026451983e9081a2244054859f150a5c6c54c820d152e029c47194730c92058c0ac802c814f2a141cd8a56813300dc53e83eb0152579c13c8031148e270c5424037817a09e40788a8b0062291c054803714ce02641c38a32806f2a2c0188a47083607ec05482b3006e28cc05383a114ad03c605487190766046ca9f8a7314ae03c44bd8a84823702a40528031148e106c19d81fb14ce03646dc867d1f5646d415a838d224902f61f88031148e02a408d8a8b077602f454b411b8062291c054811b15322464519820d2f3a2a5a08dc9ef150900c6542811d14fa00c413c811b151602a42dd953711762a5a08ec0a90236043c54540318152046c5458031021e29f2018c0a9150a046c5458db51532004c519859f07ee16eca9b8031152d046e08d8239023a04b453e411b823a29f4542811b024d0476054811d04f2579c51983e9150a04a411c881914ad04a608e8127820a09e208ec11d146638a45428a970b3614e454c81ad125e299a08ec9bd0b3e346420783e9112202a43dc88e3114a19743068155152e1ad4c2282390b621f7c0d2865f0c6a0c3208dc0a91a3222ec51989ef152e168c54c84f302360f0c2288f248237168c08d93a3030658d49d04099abce026208bd03d0a5a479a025c04b02810056af3801481cf) (ReplayFast.packedGroup 6 0x52fcbbe40a3855a055a04ec02903ea0114a54408fa67a0492020c1b914ad006604780190abe1ee4020408f833a21040cd8b13081e22945ed408b81e208e2044c18d264e0fe4b6d40838146000c050407d814e11ba03cc029014101d62cf83f7102e57340e5821480832abc0208b62805301a4014801d000601cc12d4049809236ec014405789e60532024c029003a0124041806729e900a600e8028806b007401a4041833a066458e4025804a02241454027804e0282012c0250212549c01140258dd600ac37886f5008219b400580252572041c11c804b219e14a485d404b850207c412990b88083007402040478786114a020c0470082054a023c02127e50106a3b810e806701c403385e0805300a4098402f8c82043c0348047009600bc00086430006015c0c0832b0dde00140ff80330006060494880790022010406f810d2bba0a145ed8075023e00b203ad77b0ea901069488a93270a08e402080d480af19040878069008e012c0178022808f0004001832b0bca1904034805300ce11bc2f780030002044426c80a5021e008c001807703fe43ec42693d507fe09a2000c6410bca17c400180b100b60ecc08880a5109a000403484d9017659240ff8056808301b44e0809c800302c41d9805b109a19042f285f100060ecc0fa94f903e6016c088806909b202ecb248001008d00ce15480691352029c4da86ef2c92148c019804102da09ea02bd0fb008f015c01995d4805f36eca8a80530dea0422013c07100fa011c013805500c200bc0458016806b1ba402a402f80fa011c0138071009a00bc04e95dd008604bc038802f00c203cc02a803500ee1bbc1b9801120aa023c7fd91a900ea46aa047d05506e6023c3178bfa811f1acc148407d804e01c4036808f304215dc029806f939609d2023c0772126011c021905300823f94013806f2976429430b906921720a1c2838c1912c901be03b80950455011e0138071005e027425a8016806b01c42798047024d009e038802f004e01f4282949e804f53cc829802700ee424a013c20f2176009c1078071005e011403b8527038e182c14a8035295207bc258826300c22044c0e883b027218ccb79403583c6608403084b10e45009e1078071005e01140e391d7004e3ff40f1982120760184258949f29ea490c0378fa523b600d48a2402780e200bc10791d7008a01dc0aa94a90962009c8e8869b23b104e68a38ff321ee4bcc959826281f3195c2a24099aff22d9a03ac5090696324a013c07d00ea009c03080710132011c02c4035806a0dec2ff409980aa1ba407c807503c601f401384b92c9101d6038805500c201d4045c6e90a7d01d603e807501160264097808b00fa026425b408b80fa022c95c84bd03ea04de37a8054811707d40458054826701a40174131a15242e410b90c2802b186c22f86f8800b005400240f381e60012097c23f000901460288004814b0294002412d82c20012094c26b0009049ea2e8004824b0934002411d9a16001208dc277000904560e68004822714840024111822a0012087d34d0009041e0d1800482034d2c00240fda642001207cc1b1000903de087800481eb1f8c002406180c20012078d5c1000903b60c8800481d354d400240e59286001206ec0e90009036e106800481af041c00240d182220012067c0f50009032e46e80048193361400240c7a7020012060c947000902fe1c08004817b189400240bb9b22001205ad537000902c69ac8004815f57fc00240adabce0012054c7cb0009029ea988004813f4eec0024097ab0e0012046c80f0009021e9e7800481070ddc002407da706001203ad2f5000901ce340800480e316dc00240698b720012033c5a1000901962dd800480c71394002405b8e32001202ac5db0009014e2eb8004809b1754002404b8ba6001201dc5a3000900be0028097000600bc85c801d0d02430c12d8217215100be002809709d20014001868104b600a601490b7044a429a014c23d03ba429200ec4e90009005e06480048027151409d823904aa06d411b80b480230974016400b89760382004d841000b004c054800b0012012c1fd8005083a005c0fe80cf00224f0a00bc197003a06140258005236e002a002c05b0016004c0548017032e1edc014800501da22ec0314029801205e200bc0170012002c159801300520c2c0724029802e00142b582a70ed1005e00e81848023052c07c400980960ebc00980a9001600bc00281c7003a002471685770aea00442a0844c8023004c0548003200d00260088005002602a4001800b02f600ec0d585ef04fe00a41e686c90cee19949f08407005e00240cb80f700a6005c10d8261201d00ee00980a90016033c0cb800302f60f34364802f00220014004803b01ee4024802900f051e014a01dc0130152002c00180cd00220024a6f827d070611cc070402f875e002c00980a9000605ec01781ab079e0ffc1e586770cca4f8400281c7003a00ec09b8a0d021100ee00281c7003a4e3c0df80130152086c9ca402f802602a400580cf032e000c0ca801110ca0ebc01483c10eee495a014c005003a004c054800307ae0a8c7e8833c802f16d4008800b000a004c0548003078221cc3bb8d43250208a2008c2330095001613c801301520014005c0130cfa10c40548003210d00260258009002602a4001952f2b46)))) (q (q (ReplayFast.packedGroup 6 0x2d5405b871704b2196a017d223252200a65b3840f2e9e2c62010c0030042330401482392dca036c5b34029800600a400c802d003e09e403f819b1d2209543bc876703be02840aa81088053008401a8cc08043106c01080d7005100860108b67003e09e40458539193d00a6001801f04f205dc016807f00422d9c06e8c9f1e020664474900c8043000c280801f04f200b4102815d0042018c03f81771e0200ac7f44021800601a400f841b04f201846bc84570ed236dc11c401f800600b40678b67003e2f2c01080db067e08e2010c003005a007c5e580cf16ce3304bce8c830762000c20d85b507ee167c00d819524ae4f1c3bb81552452011c38486b50509007e001802d019e2d9c2cf83f7193e1054010887324521c2435a870b0cde19c443b873700ca07e44e2801f2522318c345802900e601ac26d8c830d421ae406982a50006193c0338105001208e400c81350b621bec3d387c508c613bc223882b0a3900a6001802d019e2d9c2cf83f7004221cc91487090d6a1c2c059899707fe0ec4b4f84811afd007e001802d019e2d9c2cf83f7004221cc91487090d6a1c2c05980af00aa265c26d83b1003e5a7c34580d118c5008600183310445007e439887724521cdc38489970d421ad41d8864f0dfd007600c92d325461bfa00cc019009601dc03c4019803201dc37a86f3002a079405e92d304dd006600b80790dea0a4c13c4017805a000e00e806900e600fc00180211ab9000e014801f003a000c00b813d2faa021200bc069003a00fc33e805f0052007c02c89b7002e17bc07a806100e6000c1c1804f005e048c16480e526c200640c68ef5079a5d5a00cc03f00d2007400f8059024603949f785ef0d0619f416c82d7016e00a4049801700be19b407a80bf005e09e403980030706013c077828306de015c1c98c0b0406006440b401f803a00a4004801f0bb900fe02e801f007d017600e80290bba002202bc00325fd013e0609291003e050c01fc01d0006040a00ac029002a00140504015802a00fc00a827103e2091c8f0403f9ede47dc12991dc802b00541378029009e015c11c803f112e47fa02bc61d00e201f2027c0150052013c29580f90471005601480f90472225c00a4051800209e2027c04f2082018c8228051208e091481e4051809e410402884b51b7640e4822822520790146027904100c63bc482282472079013e26d8054807f14cc2949044801f003c01f8114809353aca1b80888083000401bc181001500aeb27885680170104017800b012a0042005c077005600c402e8049294e413c03b802f0082136c080802b00d2023c087808d00e6498c4f080370015012603b8031005601ac83d8057008f53cc08c404180620124015804700ee018c0204049808e12c4840404780ee011c018809c808f0314015c02f005608e40239081096a0242023c4db00aa01840d7402b9b76420c83e802b044a41fa015c4b500aa1ba414c802a8083460c8b5918522b60fcc7fb403183c60012017c01d0266028c03d401b805e00140f9801b04c200c411c80b90dda0352018c005025a07ca00dc035025200140f983b103da006c3a58063009e192c103402f800a07cc017811d02521bac11c8c050db200aa017c00503e607b401781a90e4611cc028846304c900be00280228017000406c832b00823e12002c133001600143748046800b0124367807702660004018802f0076006c056800503420cac50e8e84805f01dc0f78155005e000403a808796ce1d0458c40758a620fdc3b4876b243e1f3cb9b8d83179500c63678133005e0004018801b18162e3c1188b2c806304a400580310dd201260998046806304cc01880478a8a0992018c275035211c4239847f08c500be6b7943500ca4b841e1802f00760014ac9402f80ca356ca6f8001030201dc0f7943501564b840828477008e038c017812b07a60102017c23900161ba406a400b80aa018c0054015822e4772005c00b00d2029c10f827480170154018800b047217d406a400b8efe03a2000c0b100c6005404f800b00ee012400094a0802b09d4034800b016a087a005c01500b60ecc37f81f50a36002a00ac05b0766027c00a811b005e196a035c0670012365a02bd08300ae3f7a02ed0831fbe41ec02bd08507e641f2025c04b1e06433c12390ba8093186c22f805b0df100d60338008803f01ac93e801d00ea00d4024803b010e031c00f802b21a2025c045404980d601d40518279009202fc02b801f03c202cc01e80ed081e0e9c452805c80af01ac93e8035014609e4024801d00aa434437a909b03a6076c0ec90111e0a3fac0a480932862015c9c24075809201ac051807504f1025e29490bc80eb02fc341841b01e201d404b40a380920074001813702cd01d61f580d70b6a028c03a974a812f02cc0618b670b3e3902035c049012e01ac05d40a3902e16d40cd974b074e2cc2035d4770092007400181330126028c035808c8147190416f80a5136a028c34940978092007403380df012e12cc28e86ef00a9025e024801d0c8251dc06f84b908d6196400180310dd21bbc37a811302ce025c27a8173045e19a415680cd0492007407d80fc812f044c03380970312080419b822f00d2585206fc01d00c1033600e800305be055ca5384b88177007400184b914a6033401b4091a0fe024484140a585be) (q (ReplayFast.packedGroup 4 0x14c40aa810900da002c91492470d6a00744e88043008a19ac29182851925007600c82c12cf6000c1ff82a905c6095ca5480310045004600b80030032004c13c807f0142001c77c400f8006002400c98070f9e1dac2988155021202840048019300e1f3c3b5853102aa0104084400d80060b9c00480110032004c0068155021200dc0018009003200440068155001d0036009868b083200345b383eb25d61ca40d387cd0ad2193c90f80990e221ad436786fa801b1064345859f07ee0034298400f80f20422006c7690ede1dcc90f873710da1c4435087090d9e193c35a86fa8003002400b800100f200340078017000209e4045825500fe3c02007c003002e0004054803311461ba4025400d80d2000c00b8001001e00240658053003a003404d806d00dd007600480cb0045003e034804d002e022c000802704f10036006800e8003000406740138026046c00c401380d2016c053811b00d2000c028805b0192000400e802d00560634b27804901ee4a7444b8012805b016c02881c30002020a00ec0030002028402d801d01c1001600281f2804f000c01681c700c609540734015800600b45b3840f005e06546ef89d7165a2c640438ceb0fe6035c0c987cf0fa62ddc008808100320054013826124521d5c35f8e63024200940848f03007a) (ReplayFast.packedGroup 3 0x15dc01d92c316321f346db819b0471002e13c806707d25cdc3e7876b2e262f6c01c8cac8013000c000803b00360654002800300360654033859307d25cdc3e687cf24461dac3fd922924ae14c49238bdb04a205540b2850b0a061ad41428bb529e60ec40f5400580520fac91297368003002400c8013000200340058b6716920facb9b92910f9a2c64911801501fe495c13c81950009002e001800100260034005801f18c609e42cf83f725222f2c20d80211906056cbce9843043233043f88238801701a400180010012014c012801907d6003c94897370f9a1f3c9118011000a065400592570215002e00c80050ed6))) (q (ReplayFast.packedGroup 2 0x1f343e787d3243e1e4c0038279020a08e46b296ed18b5001e00b859307d21dac1058155301a02dc90780670076071cb89869f02e203ac60b800704ce092c45b400980060014948840f000215dc01d83eb1692601c394868b0f9a16c490f82390e221b3c9c24005800200ec0048279001600140348003081e) (q (ReplayFast.packedGroup 1 0x19c2bb803b003e33045b382792f3a35e464187690042487c5e5929113ea0cc463182390d161c44367853e800b000c000840f000a4a4400483e92e6e) (ReplayFast.packedGroup 0 0x2601a400180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38024 : (runProg 6 (evenMask 217) (s38024,get4 s38024 0) p38024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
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
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h38 h56 h62 h63 h64 h80 h84 h91 h99 h102 h103 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R Z7265 u108 108),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4649,(R Z7836 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5352 u84 84) u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6362,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z160,Z3978,(R (R (R Z7426 u16 16) u24 24) u80 80),Z160⟩,⟨(R Z985 u84 84),Z4833,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1791 u39 39),(R Z5593 u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6556,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4190 u84 84),(R Z7500 u64 64),(R u103 Z336 103)⟩,⟨Z1181,(R (R Z5022 u38 38) u102 102),Z1181,Z1181⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z502,Z4398,(R (R (R Z7659 u24 24) u64 64) u99 99),Z502⟩,⟨Z1375,Z5178,Z1375,Z1375⟩,⟨(R u109 Z2319 109),(R Z6208 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3488,(R (R Z6932 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,(R Z7332 u24 24),(R u65 Z30 65)⟩,⟨(R Z745 u16 16),Z4746,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5419 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4032,(R (R Z7442 u16 16) u80 80),(R Z192 u84 84)⟩,⟨Z1042,Z4907,Z1042,Z1042⟩,⟨Z1833,(R Z5656 u91 91),Z1833,Z1833⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6630 u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4227,Z7552,(R (R Z379 u16 16) u24 24)⟩,⟨Z1241,(R Z5073 u84 84),Z1241,Z1241⟩,⟨(R Z2185 u108 108),(R Z6028 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,Z6807,Z3319,Z3319⟩⟩,⟨⟨Z525,Z4450,(R (R Z7687 u24 24) u64 64),Z525⟩,⟨Z1424,Z5217,Z1424,Z1424⟩,⟨(R u109 Z2356 109),Z6250,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3536,(R Z6976 u24 24),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3827,(R Z7376 u64 64),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4772 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1653 u80 80),(R (R Z5464 u38 38) u102 102),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),(R Z6456 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z264,Z4094,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u99 99),Z264⟩,⟨(R Z1119 u24 24),(R (R (R Z4943 u38 38) u84 84) u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5718 u38 38) u102 102),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u124 Z2975 124),Z6680,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (R Z4280 u38 38) u84 84) u102 102),(R Z7587 u64 64),(R Z405 u80 80)⟩,⟨Z1316,Z5096,Z1316,Z1316⟩,⟨(R (R Z2237 u99 99) u108 108),Z6094,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3355,(R (R Z6828 u24 24) u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z562 u91 91),Z4515,Z7742,(R Z562 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z5249 u38 38) u91 91) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3589,(R (R Z7077 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R (R Z7409 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),(R Z4801 u91 91),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1734 u38 38),(R Z5527 u91 91),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2688 49),(R Z6508 u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z302,(R Z4142 u91 91),(R (R Z7481 u16 16) u80 80),Z302⟩,⟨Z1145,Z4981,Z1145,Z1145⟩,⟨(R u56 Z2049 56),Z5954,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z6757 u108 108),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z476,Z4341,(R Z7638 u24 24),Z476⟩,⟨Z1345,(R Z5131 u91 91),Z1345,Z1345⟩,⟨(R Z2265 u60 60),Z6170,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3417,(R (R Z6855 u64 64) u99 99),Z3417,Z3417⟩⟩,⟨⟨(R Z590 u16 16),Z4564,(R (R Z7786 u64 64) u99 99),(R Z590 u16 16)⟩,⟨(R u93 Z1499 93),Z5292,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3639,(R (R Z7191 u16 16) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R Z7296 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),Z4676,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5358 u84 84) u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z6374 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z165,Z3989,(R (R (R Z7430 u16 16) u24 24) u80 80),Z165⟩,⟨Z992,(R Z4844 u91 91),Z992,Z992⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,⟨(R u56 Z2794 56),Z6564,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z343,Z4202,(R Z7509 u24 24),Z343⟩,⟨Z1187,Z5037,Z1187,Z1187⟩,⟨Z2152,(R Z6002 u108 108),Z2152,Z2152⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6791 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z506,(R Z4422 u91 91),(R Z7663 u24 24),Z506⟩,⟨Z1382,(R (R Z5196 u84 84) u91 91),Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6220,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3496,(R (R Z6936 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7339 u24 24),Z35⟩,⟨Z750,Z4754,Z750,Z750⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5434 u38 38) u102 102),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),(R Z6422 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4068,(R (R (R Z7446 u16 16) u80 80) u108 108),(R u1 Z207 1)⟩,⟨(R u93 Z1070 93),Z4911,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R Z5665 u91 91),Z1837,Z1837⟩,⟨(R u113 Z2921 113),(R Z6640 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z385,Z4234,(R Z7570 u24 24),Z385⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5077 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2197,(R Z6054 u24 24),Z2197,Z2197⟩,⟨Z3324,Z6812,Z3324,Z3324⟩⟩,⟨⟨Z534,(R Z4476 u91 91),(R Z7705 u108 108),Z534⟩,⟨(R Z1437 u60 60),(R (R Z5226 u38 38) u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2382,(R Z6260 u99 99),Z2382,Z2382⟩,⟨Z3563,(R Z7026 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3843,Z7389,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4777,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1657 u80 80),(R (R Z5476 u38 38) u102 102),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2614 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,Z4100,(R (R Z7464 u16 16) u80 80),Z281⟩,⟨Z1131,Z4953,Z1131,Z1131⟩,⟨(R u103 Z2007 103),Z5733,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z2987 124),Z6696,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4293 u84 84),(R (R Z7604 u64 64) u99 99),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5106 u38 38) u102 102),Z1323,Z1323⟩,⟨(R Z2241 u99 99),Z6114,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3373,Z6833,Z3373,Z3373⟩⟩,⟨⟨Z567,(R (R Z4519 u38 38) u102 102),(R Z7752 u108 108),Z567⟩,⟨(R u93 Z1487 93),Z5258,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6304 u16 16) u24 24) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3596,(R Z7110 u24 24),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R (R (R Z7414 u16 16) u80 80) u99 99),(R u1 Z104 1)⟩,⟨Z943,Z4806,Z943,Z943⟩,⟨Z1752,Z5537,Z1752,Z1752⟩,⟨(R u113 Z2719 113),Z6518,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z317,Z4152,(R (R (R Z7485 u16 16) u64 64) u80 80),Z317⟩,⟨Z1160,(R Z4992 u91 91),Z1160,Z1160⟩,⟨(R u103 Z2065 103),Z5964,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3083 124),Z6768,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z486,Z4350,(R (R Z7643 u24 24) u99 99),Z486⟩,⟨Z1349,Z5141,Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z6178,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3451,(R Z6863 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z605,(R (R Z4593 u38 38) u102 102),(R Z7797 u108 108),Z605⟩,⟨(R u29 Z1503 29),(R Z5322 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2508 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3645,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R (R Z7302 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z715,Z4737,Z715,Z715⟩,⟨(R u29 Z1564 29),(R Z5375 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,(R (R Z4013 u38 38) u102 102),(R (R Z7434 u16 16) u80 80),Z178⟩,⟨Z999,(R (R Z4859 u38 38) u102 102),Z999,Z999⟩,⟨Z1825,Z5612,Z1825,Z1825⟩,⟨(R u103 Z2832 103),(R Z6578 u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z347,(R Z4208 u91 91),Z7516,Z347⟩,⟨Z1196,Z5060,Z1196,Z1196⟩,⟨Z2159,Z6012,Z2159,Z2159⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6795,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z510,Z4430,(R (R (R Z7672 u24 24) u64 64) u108 108),Z510⟩,⟨Z1386,(R Z5201 u84 84),Z1386,Z1386⟩,⟨(R u109 Z2328 109),Z6228,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3506,(R (R Z6940 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7346 u108 108),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),Z4758,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5443 u91 91),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4078,(R (R Z7450 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4916,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1857,(R (R (R Z5675 u38 38) u91 91) u102 102),Z1857,Z1857⟩,⟨(R u113 Z2939 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z392,(R Z4260 u84 84),(R Z7575 u24 24),Z392⟩,⟨Z1278,(R Z5082 u84 84),Z1278,Z1278⟩,⟨Z2208,(R Z6068 u99 99),Z2208,Z2208⟩,⟨Z3328,(R Z6818 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z543,(R Z4487 u91 91),(R (R Z7717 u64 64) u108 108),Z543⟩,⟨(R u124 Z1455 124),Z5236,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6272,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3570,(R Z7056 u24 24),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3852,(R (R Z7400 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z906,(R Z4786 u84 84),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5509 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2634 56),(R Z6480 u24 24),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z290,Z4124,(R (R (R Z7469 u16 16) u80 80) u108 108),Z290⟩,⟨Z1135,Z4959,Z1135,Z1135⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z5756 u38 38) u102 102),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u63 Z3011 63),(R (R Z6716 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4317,Z7618,(R u65 Z447 65)⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨Z2247,Z6130,Z2247,Z2247⟩,⟨Z3385,Z6840,Z3385,Z3385⟩⟩,⟨⟨Z574,Z4528,(R (R Z7769 u99 99) u108 108),Z574⟩,⟨(R u93 Z1491 93),Z5263,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2469,(R (R Z6312 u16 16) u80 80),Z2469,Z2469⟩,⟨Z3616,(R Z7162 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R (R Z7418 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z957,Z4816,Z957,Z957⟩,⟨(R Z1760 u102 102),(R (R Z5552 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6532 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z328,Z4162,(R Z7489 u24 24),Z328⟩,⟨(R Z1171 u24 24),(R Z4997 u91 91),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z5972 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3091 124),(R Z6778 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z492,(R Z4374 u91 91),(R Z7647 u24 24),Z492⟩,⟨Z1356,Z5150,Z1356,Z1356⟩,⟨(R u45 Z2308 45),(R Z6186 u24 24),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3456,Z6869,Z3456,Z3456⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4597 u38 38) u102 102),(R Z7811 u64 64),(R Z615 u108 108)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5331 u38 38) u84 84) u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2512 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3652,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3741,(R Z7320 u24 24),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z4741,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5384 u38 38) u84 84) u102 102),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2549 113),(R Z6400 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4024,(R (R Z7438 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1009,(R (R Z4870 u38 38) u102 102),Z1009,Z1009⟩,⟨Z1829,Z5632,Z1829,Z1829⟩,⟨(R u56 Z2846 56),(R Z6588 u99 99),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z360,Z4215,(R Z7530 u64 64),Z360⟩,⟨Z1200,(R (R Z5064 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2180,Z6020,Z2180,Z2180⟩,⟨(R u124 Z3309 124),Z6801,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z518,(R (R Z4436 u38 38) u102 102),(R (R Z7681 u24 24) u64 64),Z518⟩,⟨Z1416,(R Z5210 u91 91),Z1416,Z1416⟩,⟨(R u45 Z2333 45),Z6238,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3524,(R Z6947 u24 24),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R Z7361 u64 64),(R u1 Z43 1)⟩,⟨Z776,(R Z4768 u84 84),Z776,Z776⟩,⟨Z1643,(R (R Z5455 u38 38) u102 102),Z1643,Z1643⟩,⟨(R u49 Z2588 49),Z6444,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,(R (R Z4085 u38 38) u102 102),(R (R (R (R Z7454 u16 16) u80 80) u99 99) u108 108),Z249⟩,⟨Z1114,(R (R Z4928 u38 38) u102 102),Z1114,Z1114⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5708 u38 38) u102 102),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 Z2953 62),Z6666,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4270 u84 84),(R Z7581 u108 108),(R Z401 u80 80)⟩,⟨(R Z1304 u91 91),(R Z5090 u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2212,Z6080,Z2212,Z2212⟩,⟨Z3337,(R (R Z6822 u24 24) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z556,(R Z4493 u91 91),(R Z7731 u64 64),Z556⟩,⟨(R u29 Z1470 29),Z5241,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6284,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3581,(R (R Z7071 u16 16) u80 80),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3857,(R (R Z7405 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z927,(R Z4792 u84 84),Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5522 u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2668 124),Z6494,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z297 u102 102),Z4132,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z297 u102 102)⟩,⟨Z1141,Z4969,Z1141,Z1141⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z5797 u38 38) u102 102),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u63 Z3018 63),(R Z6736 u24 24),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z466,(R (R Z4333 u38 38) u102 102),(R Z7631 u64 64),Z466⟩,⟨Z1336,Z5121,Z1336,Z1336⟩,⟨Z2255,Z6146,Z2255,Z2255⟩,⟨Z3397,(R Z6848 u99 99),Z3397,Z3397⟩⟩,⟨⟨Z581,(R (R Z4556 u38 38) u102 102),(R (R Z7777 u99 99) u108 108),Z581⟩,⟨(R u93 Z1495 93),Z5272,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2485 u80 80),(R (R Z6320 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3620,(R Z7181 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R (R (R Z7422 u16 16) u64 64) u80 80),Z141⟩,⟨Z962,(R Z4826 u91 91),Z962,Z962⟩,⟨(R Z1786 u39 39),Z5567,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6544 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z332,Z4166,(R Z7494 u108 108),Z332⟩,⟨Z1177,Z5006,Z1177,Z1177⟩,⟨(R u109 Z2121 109),Z5980,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z498,(R (R Z4386 u38 38) u102 102),(R (R Z7654 u24 24) u99 99),Z498⟩,⟨Z1364,(R (R Z5159 u38 38) u102 102),Z1364,Z1364⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3463,(R (R Z6886 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4601 u38 38) u102 102),(R Z7824 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1527 93),(R Z5342 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3707,(R (R Z7237 u24 24) u64 64),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3716,Z7269,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4651,(R Z7847 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z5353 u84 84) u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z6364,Z2522,Z2522⟩⟩,⟨⟨Z161,Z3980,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),Z161⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4838 u91 91),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1818,(R (R Z5599 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2787,Z6558,Z2787,Z2787⟩⟩,⟨⟨Z340,Z4194,(R Z7501 u24 24),Z340⟩,⟨Z1182,(R (R Z5023 u38 38) u102 102),Z1182,Z1182⟩,⟨Z2146,Z5992,Z2146,Z2146⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z503,Z4400,(R (R Z7660 u24 24) u108 108),Z503⟩,⟨Z1376,(R Z5193 u84 84),Z1376,Z1376⟩,⟨(R u109 Z2320 109),Z6210,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3489,(R (R Z6933 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,(R (R Z7334 u24 24) u99 99),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),Z4751,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5422 u38 38) u102 102),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4050,(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z193 u84 84)⟩,⟨(R u29 Z1044 29),Z4908,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5657 u91 91),Z1834,Z1834⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6632 u108 108),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z380,Z4229,(R Z7556 u64 64),Z380⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5074 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R Z2186 u108 108),Z6034,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3320,Z6808,Z3320,Z3320⟩⟩,⟨⟨Z529,Z4452,(R Z7696 u64 64),Z529⟩,⟨Z1425,Z5222,Z1425,Z1425⟩,⟨(R u109 Z2359 109),Z6252,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3538,(R Z6977 u24 24),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R Z7378 u108 108),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4773,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,Z5468,Z1654,Z1654⟩,⟨(R u113 Z2603 113),(R (R Z6458 u24 24) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4095,(R (R (R Z7461 u16 16) u80 80) u108 108),(R Z270 u38 38)⟩,⟨(R Z1121 u24 24),(R Z4945 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5719 u38 38) u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2976 124),(R Z6688 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z406,(R Z4286 u84 84),(R Z7596 u64 64),Z406⟩,⟨Z1317,Z5097,Z1317,Z1317⟩,⟨(R Z2238 u108 108),Z6102,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩,⟨⟨(R Z563 u91 91),Z4516,Z7743,(R Z563 u91 91)⟩,⟨(R u93 Z1484 93),(R Z5251 u91 91),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R (R Z6298 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3591,(R (R Z7080 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),Z4802,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1735 u38 38),(R (R Z5533 u38 38) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2708 113),Z6510,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z305,(R Z4144 u91 91),(R (R (R Z7482 u16 16) u64 64) u80 80),Z305⟩,⟨Z1146,(R (R Z4982 u38 38) u102 102),Z1146,Z1146⟩,⟨(R u56 Z2050 56),Z5958,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3079 124),(R Z6763 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z477,Z4342,(R Z7640 u24 24),Z477⟩,⟨Z1346,(R Z5132 u91 91),Z1346,Z1346⟩,⟨(R Z2266 u60 60),Z6172,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3427,(R Z6856 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z593,Z4565,(R (R Z7790 u64 64) u99 99),Z593⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨(R u49 Z2505 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3641,(R (R Z7192 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R (R (R Z7298 u16 16) u80 80) u99 99),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),Z4733,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z5364 u38 38) u84 84) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R Z6376 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z172,Z3998,(R (R (R Z7431 u16 16) u24 24) u80 80),Z172⟩,⟨Z993,(R (R Z4850 u38 38) u102 102),Z993,Z993⟩,⟨Z1822,(R (R Z5608 u38 38) u102 102),Z1822,Z1822⟩,⟨(R u63 (R u56 Z2796 56) 63),(R Z6568 u64 64),(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨(R u103 Z344 103),Z4203,(R (R Z7511 u24 24) u64 64),(R u103 Z344 103)⟩,⟨Z1192,Z5042,Z1192,Z1192⟩,⟨Z2156,(R Z6004 u108 108),Z2156,Z2156⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z507,(R Z4424 u91 91),(R (R Z7667 u24 24) u108 108),Z507⟩,⟨Z1383,(R Z5197 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z6222,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3498,(R (R (R Z6937 u16 16) u80 80) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7341 u24 24),(R u1 Z36 1)⟩,⟨Z767,Z4755,Z767,Z767⟩,⟨(R (R Z1629 u16 16) u64 64),Z5436,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R Z6424 u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4070,(R (R Z7447 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1076 93),(R (R Z4912 u38 38) u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z5667 u91 91),Z1838,Z1838⟩,⟨(R u113 Z2927 113),(R Z6642 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z386,(R Z4254 u84 84),(R (R Z7571 u24 24) u108 108),Z386⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5078 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2198,(R Z6056 u24 24),Z2198,Z2198⟩,⟨Z3325,Z6813,Z3325,Z3325⟩⟩,⟨⟨Z536,(R (R (R Z4479 u38 38) u91 91) u102 102),Z7709,Z536⟩,⟨(R Z1439 u60 60),Z5228,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2383 45),(R Z6266 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3566,(R Z7030 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3847,(R Z7391 u64 64),(R u65 Z68 65)⟩,⟨Z883,Z4779,Z883,Z883⟩,⟨(R Z1658 u80 80),Z5488,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2616 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z284,Z4101,(R (R Z7466 u16 16) u80 80),Z284⟩,⟨Z1132,(R Z4954 u91 91),Z1132,Z1132⟩,⟨(R u103 Z2013 103),Z5738,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2988 124),(R Z6700 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4296 u84 84),(R Z7611 u64 64),(R u65 Z440 65)⟩,⟨Z1327,Z5108,Z1327,Z1327⟩,⟨Z2243,Z6116,Z2243,Z2243⟩,⟨Z3375,Z6834,Z3375,Z3375⟩⟩,⟨⟨Z568,(R (R Z4520 u38 38) u102 102),(R (R Z7753 u64 64) u108 108),Z568⟩,⟨(R u93 Z1488 93),(R (R Z5259 u38 38) u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6306 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3613,(R Z7112 u24 24),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R (R Z7415 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z944,Z4808,Z944,Z944⟩,⟨Z1753,(R (R Z5542 u38 38) u102 102),Z1753,Z1753⟩,⟨Z2731,Z6520,Z2731,Z2731⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4154 u38 38) u102 102),(R (R Z7486 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1167,(R (R (R Z4993 u38 38) u91 91) u102 102),Z1167,Z1167⟩,⟨Z2074,Z5966,Z2074,Z2074⟩,⟨(R u124 Z3085 124),(R Z6770 u99 99),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z488,Z4351,(R Z7644 u24 24),Z488⟩,⟨Z1353,Z5142,Z1353,Z1353⟩,⟨(R u45 Z2301 45),Z6180,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3452,(R Z6864 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4594 u38 38) u102 102),(R Z7798 u108 108),(R Z612 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5327 u84 84),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2509 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3647,(R (R Z7197 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R (R Z7305 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z718 u80 80),Z4738,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5376 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6388,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z180,(R (R Z4014 u38 38) u102 102),(R (R (R Z7435 u16 16) u80 80) u99 99),Z180⟩,⟨Z1003,Z4861,Z1003,Z1003⟩,⟨Z1826,(R (R Z5618 u38 38) u102 102),Z1826,Z1826⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z6580 u99 99),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z353,Z4210,Z7517,Z353⟩,⟨Z1197,(R Z5061 u91 91),Z1197,Z1197⟩,⟨Z2170,Z6014,Z2170,Z2170⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6796,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z511,Z4431,(R (R Z7677 u24 24) u64 64),Z511⟩,⟨Z1413,(R Z5202 u84 84),Z1413,Z1413⟩,⟨Z2329,(R Z6232 u64 64),Z2329,Z2329⟩,⟨Z3512,(R (R Z6941 u16 16) u80 80),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7348,(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R (R Z4759 u38 38) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1637,(R (R (R Z5445 u38 38) u91 91) u102 102),Z1637,Z1637⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4080,(R (R Z7451 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1095,(R Z4921 u84 84),Z1095,Z1095⟩,⟨Z1860,(R Z5687 u91 91),Z1860,Z1860⟩,⟨Z2942,Z6656,Z2942,Z2942⟩⟩,⟨⟨Z395,(R Z4262 u84 84),(R Z7576 u24 24),Z395⟩,⟨(R u93 Z1286 93),(R Z5083 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R Z6074 u108 108),Z2209,Z2209⟩,⟨Z3331,(R Z6819 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z545,(R Z4488 u91 91),Z7718,Z545⟩,⟨(R u124 Z1458 124),Z5237,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2395 45),Z6276,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3572,Z7057,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3854,(R (R (R Z7402 u16 16) u80 80) u99 99),Z87⟩,⟨Z907,(R (R Z4787 u84 84) u91 91),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5512 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2647 56),(R Z6484 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z294,(R Z4126 u84 84),(R (R (R Z7470 u16 16) u80 80) u108 108),Z294⟩,⟨Z1136,Z4961,Z1136,Z1136⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5768,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u63 Z3012 63),(R Z6719 u24 24),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z455,Z4318,(R Z7622 u64 64),Z455⟩,⟨Z1332,Z5117,Z1332,Z1332⟩,⟨Z2249,(R Z6136 u99 99),Z2249,Z2249⟩,⟨Z3388,(R Z6841 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z575,Z4532,(R Z7770 u99 99),Z575⟩,⟨(R u93 Z1492 93),(R (R Z5268 u38 38) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2475,(R (R (R Z6313 u16 16) u80 80) u99 99),Z2475,Z2475⟩,⟨Z3617,(R Z7169 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R (R Z7419 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z958,(R (R Z4817 u38 38) u102 102),Z958,Z958⟩,⟨(R Z1761 u102 102),(R (R Z5553 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z6536 u99 99),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z329,Z4163,Z7490,Z329⟩,⟨(R Z1172 u24 24),Z5002,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),Z5974,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3093 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z495,Z4377,(R Z7649 u24 24),Z495⟩,⟨Z1357,Z5151,Z1357,Z1357⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6188 u24 24),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3458,(R Z6873 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4598 u38 38) u102 102),(R Z7816 u64 64),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),(R Z5333 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2513 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3665,(R Z7218 u99 99),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7323 u99 99),(R u65 Z27 65)⟩,⟨Z722,(R (R Z4742 u38 38) u102 102),Z722,Z722⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R (R Z5385 u38 38) u84 84) u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2550 113),(R Z6404 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z4026,(R (R Z7439 u16 16) u80 80),Z189⟩,⟨(R Z1010 u24 24),(R (R Z4871 u38 38) u102 102),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1830,Z5633,Z1830,Z1830⟩,⟨(R u56 Z2852 56),(R Z6592 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z366,Z4216,(R (R Z7538 u64 64) u99 99),Z366⟩,⟨Z1229,Z5066,Z1229,Z1229⟩,⟨Z2182,Z6022,Z2182,Z2182⟩,⟨(R (R (R Z3314 u120 120) u126 126) u127 127),Z6803,(R (R (R Z3314 u120 120) u126 126) u127 127),(R (R (R Z3314 u120 120) u126 126) u127 127)⟩⟩,⟨⟨Z519,Z4442,(R Z7682 u24 24),Z519⟩,⟨Z1418,Z5211,Z1418,Z1418⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6240,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3527,(R Z6959 u24 24),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R (R Z7363 u99 99) u108 108),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4769,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1645,Z5457,Z1645,Z1645⟩,⟨(R u49 Z2589 49),(R Z6448 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z255,(R (R Z4086 u38 38) u102 102),(R (R (R Z7455 u16 16) u80 80) u99 99),Z255⟩,⟨(R Z1116 u24 24),Z4932,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5710,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 Z2964 62),Z6668,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z402,(R Z4275 u84 84),Z7582,Z402⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨Z2215,Z6086,Z2215,Z2215⟩,⟨Z3339,(R Z6823 u24 24),Z3339,Z3339⟩⟩,⟨⟨(R Z559 u91 91),(R Z4494 u91 91),(R (R Z7734 u99 99) u108 108),(R Z559 u91 91)⟩,⟨(R u29 Z1473 29),Z5242,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2412 109),Z6286,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3582,(R (R (R Z7073 u16 16) u80 80) u99 99),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R (R Z7406 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z928,(R Z4794 u84 84),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5523 u38 38) u91 91) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6496,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4136,(R (R Z7475 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1142,(R (R Z4970 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2030,(R (R Z5802 u38 38) u102 102),Z2030,Z2030⟩,⟨(R Z3023 u60 60),(R Z6747 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z471,(R (R Z4334 u38 38) u102 102),(R Z7635 u24 24),Z471⟩,⟨Z1341,Z5122,Z1341,Z1341⟩,⟨Z2257,Z6154,Z2257,Z2257⟩,⟨Z3399,(R (R Z6849 u99 99) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z585,Z4561,(R (R Z7779 u99 99) u108 108),Z585⟩,⟨(R u93 Z1496 93),(R (R Z5278 u38 38) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z6322 u16 16) u80 80) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3632,Z7183,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z153,Z3886,(R (R (R Z7423 u16 16) u24 24) u80 80),Z153⟩,⟨Z981,Z4827,Z981,Z981⟩,⟨(R Z1787 u39 39),Z5572,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2783 u102 102) u120 120),Z6546,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u103 Z333 103),Z4168,Z7495,(R u103 Z333 103)⟩,⟨Z1178,Z5007,Z1178,Z1178⟩,⟨(R u109 Z2122 109),(R Z5984 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z499,(R (R Z4387 u38 38) u102 102),(R (R Z7655 u24 24) u99 99),Z499⟩,⟨Z1368,(R (R Z5160 u38 38) u102 102),Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3464,(R Z6889 u24 24),Z3464,Z3464⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4602 u38 38) u102 102),(R (R Z7826 u64 64) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z5343 u38 38) u84 84) u102 102),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),(R Z6356 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3708,Z7240,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R (R Z7294 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z671,Z4652,(R Z7850 u64 64),Z671⟩,⟨(R Z1552 u126 126),(R (R (R (R Z5354 u38 38) u84 84) u91 91) u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2523 49),(R Z6366 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z163,Z3982,(R (R (R Z7428 u16 16) u24 24) u80 80),Z163⟩,⟨(R Z988 u91 91),(R (R (R Z4840 u38 38) u91 91) u102 102),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1819,Z5601,Z1819,Z1819⟩,⟨(R u63 (R u56 Z2789 56) 63),Z6560,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R u103 Z341 103),Z4198,(R Z7506 u24 24),(R u103 Z341 103)⟩,⟨Z1183,(R (R Z5024 u38 38) u102 102),Z1183,Z1183⟩,⟨Z2150,(R Z5994 u99 99),Z2150,Z2150⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6788 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z504,Z4402,(R Z7661 u24 24),Z504⟩,⟨Z1380,(R Z5194 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z6212,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3493,(R (R (R Z6934 u16 16) u24 24) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R (R Z7336 u24 24) u108 108),(R u65 Z32 65)⟩,⟨(R Z747 u16 16),(R Z4752 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6414 u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4058 u84 84),(R (R (R Z7444 u16 16) u80 80) u99 99),(R u1 Z195 1)⟩,⟨(R u29 Z1056 29),(R Z4909 u91 91),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,(R Z5658 u91 91),Z1835,Z1835⟩,⟨(R u49 Z2895 49),(R Z6636 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z382,Z4230,(R Z7560 u64 64),Z382⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5075 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2188 u108 108),Z6036,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,(R Z6809 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z530,(R Z4470 u91 91),(R (R Z7698 u99 99) u108 108),Z530⟩,⟨Z1427,(R Z5223 u91 91),Z1427,Z1427⟩,⟨(R u109 Z2362 109),Z6254,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3540,(R (R Z7002 u99 99) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R (R Z7382 u64 64) u108 108),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4774,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5474 u38 38) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z6460 u24 24) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z275,Z4096,(R (R Z7462 u16 16) u80 80),Z275⟩,⟨Z1122,(R Z4947 u84 84),Z1122,Z1122⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5720 u38 38) u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2982,Z6692,Z2982,Z2982⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u84 84),(R (R Z7598 u99 99) u108 108),(R u1 Z408 1)⟩,⟨Z1321,(R Z5103 u91 91),Z1321,Z1321⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z6110 u16 16) u80 80),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3359,(R Z6830 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4517 u38 38) u102 102),(R Z7747 u64 64),(R Z564 u91 91)⟩,⟨(R u93 Z1485 93),(R Z5252 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2440,(R (R Z6300 u16 16) u80 80),Z2440,Z2440⟩,⟨Z3594,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R (R (R Z7411 u16 16) u24 24) u80 80),(R u1 Z102 1)⟩,⟨Z936,Z4803,Z936,Z936⟩,⟨Z1736,Z5535,Z1736,Z1736⟩,⟨(R u113 Z2713 113),Z6512,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,Z4146,(R (R Z7483 u16 16) u80 80),Z308⟩,⟨Z1147,Z4986,Z1147,Z1147⟩,⟨(R u103 Z2061 103),Z5960,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u124 Z3080 124),(R (R Z6764 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z478,Z4345,(R Z7641 u24 24),Z478⟩,⟨Z1347,(R Z5133 u91 91),Z1347,Z1347⟩,⟨(R Z2267 u60 60),(R (R Z6174 u16 16) u80 80),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3430,Z6857,Z3430,Z3430⟩⟩,⟨⟨Z594,Z4568,(R (R Z7795 u64 64) u99 99),Z594⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3642,(R (R (R Z7193 u16 16) u80 80) u99 99),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z4734,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5368 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),Z6378,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z174,(R Z4002 u91 91),(R (R (R Z7432 u16 16) u24 24) u80 80),Z174⟩,⟨Z997,Z4852,Z997,Z997⟩,⟨Z1823,Z5610,Z1823,Z1823⟩,⟨(R u63 Z2802 63),(R Z6572 u99 99),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4206 u91 91),Z7512,(R u103 Z345 103)⟩,⟨Z1193,(R Z5057 u84 84),Z1193,Z1193⟩,⟨Z2157,Z6006,Z2157,Z2157⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6793,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z508,Z4426,(R (R Z7670 u24 24) u108 108),Z508⟩,⟨Z1384,(R Z5198 u84 84),Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z6224,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3503,(R (R Z6938 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R (R Z7342 u24 24) u64 64),(R u1 Z37 1)⟩,⟨Z768,(R Z4756 u91 91),Z768,Z768⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5437,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),(R Z4074 u91 91),(R (R Z7448 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1077 93),Z4914,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1840,(R (R (R Z5673 u38 38) u91 91) u102 102),Z1840,Z1840⟩,⟨(R u113 Z2933 113),(R Z6644 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z389,(R Z4256 u84 84),(R Z7572 u24 24),Z389⟩,⟨Z1254,(R (R (R Z5079 u38 38) u84 84) u102 102),Z1254,Z1254⟩,⟨Z2199,Z6058,Z2199,Z2199⟩,⟨Z3326,Z6815,Z3326,Z3326⟩⟩,⟨⟨Z539,(R (R (R Z4480 u38 38) u91 91) u102 102),(R Z7711 u64 64),Z539⟩,⟨Z1451,Z5229,Z1451,Z1451⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6268 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3568,(R (R Z7038 u16 16) u80 80),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3848,(R (R Z7398 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z894,(R Z4784 u84 84),Z894,Z894⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨(R Z2626 u99 99),(R Z6472 u24 24),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z285,Z4103,(R (R (R Z7467 u16 16) u64 64) u80 80),Z285⟩,⟨Z1133,Z4955,Z1133,Z1133⟩,⟨(R u103 Z2019 103),(R (R Z5754 u38 38) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2997 u126 126),Z6704,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4313,(R Z7613 u108 108),(R u65 Z441 65)⟩,⟨Z1328,Z5109,Z1328,Z1328⟩,⟨Z2244,(R Z6122 u24 24),Z2244,Z2244⟩,⟨Z3382,Z6836,Z3382,Z3382⟩⟩,⟨⟨Z569,Z4525,(R Z7758 u64 64),Z569⟩,⟨(R u93 Z1489 93),Z5261,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6308 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3614,(R Z7116 u24 24),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R (R (R Z7416 u16 16) u80 80) u108 108),(R u65 Z116 65)⟩,⟨Z945,(R Z4814 u91 91),Z945,Z945⟩,⟨Z1754,Z5545,Z1754,Z1754⟩,⟨Z2734,Z6524,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4155 u38 38) u102 102),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z323 u39 39)⟩,⟨(R Z1169 u24 24),(R Z4995 u91 91),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5968,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3087 124),(R Z6772 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z489,Z4352,(R (R Z7645 u24 24) u108 108),Z489⟩,⟨Z1354,Z5143,Z1354,Z1354⟩,⟨(R u45 Z2302 45),Z6182,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3454,(R Z6867 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4595 u38 38) u102 102),(R (R Z7802 u64 64) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5329 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2510 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3649,(R (R Z7199 u16 16) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),(R Z4739 u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5377 u84 84),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,(R (R Z4015 u38 38) u102 102),(R (R Z7436 u16 16) u80 80),Z182⟩,⟨Z1004,Z4863,Z1004,Z1004⟩,⟨Z1827,(R (R Z5619 u38 38) u102 102),Z1827,Z1827⟩,⟨(R u56 Z2841 56),(R Z6584 u99 99),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z354,Z4211,Z7519,Z354⟩,⟨Z1198,Z5062,Z1198,Z1198⟩,⟨Z2171,Z6016,Z2171,Z2171⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6799 u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4434 u38 38) u102 102),(R Z7678 u24 24),Z512⟩,⟨Z1414,(R Z5203 u84 84),Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3517,(R (R Z6944 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,(R Z7352 u64 64),(R u1 Z41 1)⟩,⟨(R Z773 u80 80),Z4761,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1639,(R Z5447 u91 91),Z1639,Z1639⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z244,Z4082,(R (R (R Z7452 u16 16) u64 64) u80 80),Z244⟩,⟨Z1101,Z4923,Z1101,Z1101⟩,⟨Z1863,(R Z5688 u91 91),Z1863,Z1863⟩,⟨Z2946,Z6658,Z2946,Z2946⟩⟩,⟨⟨Z398,(R Z4264 u84 84),(R (R Z7577 u24 24) u64 64),Z398⟩,⟨(R u93 Z1287 93),Z5088,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,(R Z6076 u108 108),Z2210,Z2210⟩,⟨Z3333,(R (R Z6820 u24 24) u99 99),Z3333,Z3333⟩⟩,⟨⟨Z547,(R Z4490 u91 91),(R Z7726 u64 64),Z547⟩,⟨(R (R Z1460 u84 84) u91 91),(R (R Z5238 u38 38) u102 102),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6278,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3575,Z7062,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3855,(R (R Z7403 u16 16) u80 80),Z88⟩,⟨Z908,(R Z4789 u84 84),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5516,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2652 u60 60),(R Z6488 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4128 u84 84),(R (R (R Z7471 u16 16) u80 80) u108 108),(R Z295 u102 102)⟩,⟨Z1137,(R Z4967 u91 91),Z1137,Z1137⟩,⟨(R u103 Z2027 103),Z5774,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u63 Z3016 63),Z6732,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z459,(R Z4322 u91 91),(R Z7626 u64 64),Z459⟩,⟨Z1333,(R (R Z5118 u38 38) u102 102),Z1333,Z1333⟩,⟨Z2251,(R Z6142 u108 108),Z2251,Z2251⟩,⟨Z3392,Z6842,Z3392,Z3392⟩⟩,⟨⟨Z579,(R (R Z4553 u38 38) u102 102),(R Z7771 u99 99),Z579⟩,⟨(R u93 Z1493 93),Z5270,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6314 u16 16) u80 80) u99 99),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3618,(R (R Z7173 u16 16) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R (R Z7420 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z959,Z4819,Z959,Z959⟩,⟨Z1762,(R (R Z5554 u38 38) u102 102),Z1762,Z1762⟩,⟨(R u62 Z2752 62),Z6540,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z330 103),Z4164,Z7491,(R u103 Z330 103)⟩,⟨(R Z1173 u24 24),(R (R Z5003 u38 38) u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2115 109),Z5976,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3096 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z496,Z4378,(R (R Z7651 u24 24) u64 64),Z496⟩,⟨Z1358,Z5152,Z1358,Z1358⟩,⟨(R u109 Z2313 109),Z6190,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3460,(R Z6877 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4599 u38 38) u102 102),(R Z7818 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5335 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2514 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3668,(R Z7227 u24 24),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7327,(R u65 Z28 65)⟩,⟨Z724,Z4744,Z724,Z724⟩,⟨(R u93 Z1581 93),(R Z5398 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4028,(R (R Z7440 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R Z1011 u24 24),Z4884,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1831,Z5638,Z1831,Z1831⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6596 u99 99),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4219 u38 38) u102 102),(R Z7547 u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1230,Z5067,Z1230,Z1230⟩,⟨(R Z2183 u108 108),Z6024,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,(R Z6805 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z522,Z4448,(R Z7683 u24 24),Z522⟩,⟨Z1419,(R (R Z5213 u38 38) u102 102),Z1419,Z1419⟩,⟨(R u45 Z2336 45),Z6244,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3528,(R Z6970 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R (R Z7369 u64 64) u99 99),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4770,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1647,Z5458,Z1647,Z1647⟩,⟨(R u49 Z2590 49),(R Z6450 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z258,(R (R Z4087 u38 38) u102 102),(R (R (R Z7456 u16 16) u80 80) u99 99),Z258⟩,⟨(R Z1117 u24 24),(R Z4938 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5711,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 Z2965 62),(R Z6672 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4276 u84 84),Z7583,(R Z403 u80 80)⟩,⟨Z1309,(R (R Z5093 u38 38) u102 102),Z1309,Z1309⟩,⟨Z2231,Z6090,Z2231,Z2231⟩,⟨Z3351,(R Z6824 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z560,(R Z4495 u91 91),(R (R Z7740 u64 64) u99 99),Z560⟩,⟨(R u29 Z1474 29),(R Z5247 u91 91),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6288,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3585,(R (R Z7074 u16 16) u80 80),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R (R Z7407 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),Z4799,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R Z5525 u91 91),Z1712,Z1712⟩,⟨Z2681,(R Z6500 u99 99),Z2681,Z2681⟩⟩,⟨⟨(R Z299 u102 102),Z4138,(R (R Z7477 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1143,Z4974,Z1143,Z1143⟩,⟨(R u56 Z2047 56),Z5838,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3028 124),Z6748,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z472,(R (R Z4335 u38 38) u102 102),(R (R Z7636 u24 24) u108 108),Z472⟩,⟨Z1342,(R Z5127 u91 91),Z1342,Z1342⟩,⟨Z2260,Z6156,Z2260,Z2260⟩,⟨Z3412,(R Z6850 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R Z586 u16 16),Z4562,(R (R (R Z7781 u64 64) u99 99) u108 108),(R Z586 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5279 u38 38) u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z6324 u16 16) u80 80) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3633,(R (R Z7189 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z158,(R (R Z3938 u38 38) u102 102),(R (R (R Z7424 u16 16) u24 24) u80 80),Z158⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z4829 u38 38) u102 102),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1788 u39 39),(R Z5588 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6548,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z334,Z4170,Z7496,Z334⟩,⟨Z1179,(R (R Z5012 u38 38) u102 102),Z1179,Z1179⟩,⟨(R u109 Z2128 109),Z5986,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R Z6784 u16 16) u80 80) u99 99),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z500,(R (R Z4388 u38 38) u102 102),(R (R Z7657 u24 24) u99 99),Z500⟩,⟨Z1369,Z5172,Z1369,Z1369⟩,⟨(R u109 Z2317 109),(R Z6200 u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3465,(R (R Z6902 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4603 u38 38) u102 102),(R (R Z7831 u64 64) u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5345 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z6358,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3710,(R (R Z7258 u99 99) u108 108),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R (R (R Z7295 u16 16) u24 24) u80 80),(R u1 Z15 1)⟩,⟨(R Z692 u16 16),Z4656,(R Z7851 u64 64),(R Z692 u16 16)⟩,⟨Z1553,(R (R Z5357 u84 84) u91 91),Z1553,Z1553⟩,⟨(R u49 Z2524 49),(R Z6368 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,(R Z3986 u84 84),(R (R (R Z7429 u16 16) u24 24) u80 80),Z164⟩,⟨Z991,(R Z4842 u91 91),Z991,Z991⟩,⟨Z1820,Z5602,Z1820,Z1820⟩,⟨(R u63 (R u56 Z2792 56) 63),Z6562,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R u103 Z342 103),Z4200,(R Z7507 u24 24),(R u103 Z342 103)⟩,⟨Z1184,Z5036,Z1184,Z1184⟩,⟨Z2151,(R Z5996 u99 99),Z2151,Z2151⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6790 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z505,Z4404,(R Z7662 u24 24),Z505⟩,⟨Z1381,(R Z5195 u84 84),Z1381,Z1381⟩,⟨(R u109 Z2322 109),Z6216,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3495,(R (R Z6935 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7338 u24 24),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),Z4753,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5432,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),(R Z6416 u99 99),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4062,(R (R Z7445 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1065,Z4910,Z1065,Z1065⟩,⟨Z1836,(R (R (R Z5663 u38 38) u91 91) u102 102),Z1836,Z1836⟩,⟨(R u49 Z2908 49),(R Z6638 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z383,Z4232,(R Z7567 u24 24),Z383⟩,⟨(R Z1251 u120 120),(R (R Z5076 u84 84) u91 91),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨Z3323,(R Z6811 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z531,(R Z4475 u91 91),(R (R Z7704 u64 64) u99 99),Z531⟩,⟨Z1430,Z5225,Z1430,Z1430⟩,⟨(R (R Z2381 u102 102) u126 126),Z6256,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3559,(R Z7009 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,(R Z7387 u64 64),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4775 u38 38) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z5475 u38 38) u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2612 113),(R Z6464 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,Z4099,(R (R Z7463 u16 16) u80 80),Z276⟩,⟨Z1124,Z4952,Z1124,Z1124⟩,⟨(R u103 Z2006 103),Z5732,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u124 Z2986 124),Z6694,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4292 u84 84),(R Z7599 u99 99),(R u1 Z414 1)⟩,⟨Z1322,Z5104,Z1322,Z1322⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6112 u16 16) u80 80),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3372,(R Z6832 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z565,(R (R Z4518 u38 38) u102 102),(R Z7748 u108 108),Z565⟩,⟨(R u93 Z1486 93),(R Z5253 u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z6302 u16 16) u24 24) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3595,(R Z7107 u24 24),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R (R Z7412 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z941,(R (R Z4804 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1737 u38 38),Z5536,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2714 113),Z6516,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,Z4148,(R (R Z7484 u16 16) u80 80),Z314⟩,⟨Z1148,(R Z4991 u91 91),Z1148,Z1148⟩,⟨(R u103 Z2063 103),Z5962,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u124 Z3082 124),Z6766,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z483,Z4349,(R (R Z7642 u24 24) u64 64),Z483⟩,⟨Z1348,(R (R Z5139 u38 38) u102 102),Z1348,Z1348⟩,⟨(R Z2268 u60 60),(R (R Z6176 u16 16) u80 80),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3434,(R Z6862 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z599,Z4572,(R (R Z7796 u64 64) u99 99),Z599⟩,⟨(R u29 Z1502 29),(R (R (R Z5318 u38 38) u84 84) u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3644,(R (R Z7194 u16 16) u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R (R Z7301 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z696,(R Z4735 u84 84),Z696,Z696⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5373 u38 38) u84 84) u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z4006,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z176⟩,⟨Z998,Z4854,Z998,Z998⟩,⟨Z1824,Z5611,Z1824,Z1824⟩,⟨(R u103 Z2829 103),(R (R Z6576 u99 99) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4207 u91 91),(R Z7515 u108 108),(R u103 Z346 103)⟩,⟨Z1195,Z5059,Z1195,Z1195⟩,⟨Z2158,Z6008,Z2158,Z2158⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6794 u24 24),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z509,Z4428,(R (R Z7671 u24 24) u108 108),Z509⟩,⟨Z1385,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2326 109),Z6226,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3505,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7344 u99 99),(R u1 Z38 1)⟩,⟨Z769,Z4757,Z769,Z769⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5438,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2577 49),Z6428,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4075 u91 91),(R (R Z7449 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4915,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1856,(R (R (R Z5674 u38 38) u91 91) u102 102),Z1856,Z1856⟩,⟨(R u113 Z2934 113),(R Z6648 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z391,(R Z4258 u84 84),(R Z7573 u24 24),Z391⟩,⟨(R u29 Z1255 29),(R Z5081 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨Z3327,(R Z6817 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z542,(R Z4486 u91 91),(R Z7713 u108 108),Z542⟩,⟨(R u124 Z1452 124),Z5230,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2386 45),Z6270,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3569,(R (R Z7053 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R (R (R Z7399 u16 16) u24 24) u80 80),(R u65 Z70 65)⟩,⟨Z905,(R Z4785 u84 84),Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5494,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6476 u24 24),Z2628,Z2628⟩⟩,⟨⟨Z287,Z4104,(R (R (R Z7468 u16 16) u80 80) u108 108),Z287⟩,⟨Z1134,(R (R Z4957 u38 38) u102 102),Z1134,Z1134⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5755 u38 38) u102 102),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2999,(R Z6708 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R (R Z7617 u64 64) u108 108),(R u65 Z446 65)⟩,⟨Z1329,Z5110,Z1329,Z1329⟩,⟨Z2246,Z6126,Z2246,Z2246⟩,⟨Z3384,(R Z6838 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z573,Z4526,(R Z7762 u64 64),Z573⟩,⟨(R u93 Z1490 93),Z5262,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6310 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3615,(R Z7127 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R (R Z7417 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z955,Z4815,Z955,Z955⟩,⟨(R Z1759 u102 102),Z5546,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6528,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4156 u38 38) u102 102),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z326 u39 39)⟩,⟨(R Z1170 u24 24),(R Z4996 u91 91),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2083,(R (R Z5970 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3089 124),Z6774,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z491,Z4370,(R Z7646 u24 24),Z491⟩,⟨Z1355,(R (R Z5148 u38 38) u102 102),Z1355,Z1355⟩,⟨(R u45 Z2305 45),Z6184,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3455,(R (R Z6868 u64 64) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4596 u38 38) u102 102),Z7803,(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R Z5330 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3651,(R (R Z7200 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,Z7315,(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z4740,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5383 u38 38) u84 84) u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6396,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z185,(R (R Z4016 u38 38) u102 102),(R (R (R Z7437 u16 16) u80 80) u108 108),Z185⟩,⟨Z1005,(R (R Z4869 u38 38) u102 102),Z1005,Z1005⟩,⟨Z1828,(R (R Z5620 u38 38) u102 102),Z1828,Z1828⟩,⟨(R u56 Z2843 56),(R Z6586 u99 99),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z357,Z4212,(R Z7521 u64 64),Z357⟩,⟨Z1199,Z5063,Z1199,Z1199⟩,⟨Z2179,Z6018,Z2179,Z2179⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6800,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z515,(R (R Z4435 u38 38) u102 102),(R Z7679 u24 24),Z515⟩,⟨Z1415,Z5209,Z1415,Z1415⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6236 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3521,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R Z7355 u108 108),(R u1 Z42 1)⟩,⟨(R Z774 u80 80),Z4763,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1641,(R Z5449 u91 91),Z1641,Z1641⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z4084,(R (R (R Z7453 u16 16) u80 80) u99 99),Z247⟩,⟨Z1105,Z4924,Z1105,Z1105⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5693 u91 91),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 Z2952 62),Z6664,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4266 u84 84) u91 91),Z7578,(R Z400 u80 80)⟩,⟨(R u93 Z1299 93),Z5089,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2211,Z6078,Z2211,Z2211⟩,⟨Z3335,(R Z6821 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z551,(R Z4492 u91 91),(R Z7729 u64 64),Z551⟩,⟨(R u29 Z1468 29),Z5240,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2409 109),Z6282,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3577,(R (R (R Z7070 u16 16) u24 24) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3856,(R (R (R Z7404 u16 16) u80 80) u108 108),(R u1 Z89 1)⟩,⟨Z926,(R (R (R Z4790 u38 38) u84 84) u102 102),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5521 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2662 124),(R (R Z6492 u24 24) u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4130,(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z296 u102 102)⟩,⟨Z1140,Z4968,Z1140,Z1140⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5796 u38 38) u102 102),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u63 Z3017 63),(R (R Z6733 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z465,Z4325,(R Z7629 u64 64),Z465⟩,⟨Z1335,Z5120,Z1335,Z1335⟩,⟨Z2253,(R Z6144 u108 108),Z2253,Z2253⟩,⟨Z3395,(R Z6847 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z580,(R (R Z4555 u38 38) u102 102),(R (R Z7776 u99 99) u108 108),Z580⟩,⟨(R u93 Z1494 93),Z5271,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6316 u16 16) u80 80) u99 99),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3619,Z7177,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3884,(R (R Z7421 u16 16) u80 80),(R Z139 u99 99)⟩,⟨Z960,Z4821,Z960,Z960⟩,⟨(R Z1763 u102 102),Z5566,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z6542 u108 108),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z331,Z4165,(R Z7492 u99 99),Z331⟩,⟨Z1175,Z5005,Z1175,Z1175⟩,⟨(R u109 Z2116 109),Z5978,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z497,Z4384,(R (R (R Z7653 u24 24) u99 99) u108 108),Z497⟩,⟨Z1359,(R (R Z5158 u38 38) u102 102),Z1359,Z1359⟩,⟨(R u109 Z2314 109),Z6192,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3462,(R Z6882 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z618,(R (R Z4600 u38 38) u102 102),(R (R Z7822 u64 64) u108 108),Z618⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5340 u84 84) u91 91),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2515 113),Z6350,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3670,(R Z7230 u24 24),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7331 u64 64),(R u65 Z29 65)⟩,⟨Z741,Z4745,Z741,Z741⟩,⟨(R u93 Z1582 93),(R Z5403 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4030,(R (R Z7441 u16 16) u80 80),(R Z191 u84 84)⟩,⟨(R Z1015 u24 24),Z4889,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1832,(R (R (R Z5654 u38 38) u91 91) u102 102),Z1832,Z1832⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6604 u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4220 u38 38) u102 102),(R (R Z7551 u64 64) u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1235,Z5068,Z1235,Z1235⟩,⟨(R Z2184 u108 108),(R Z6026 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3318,(R Z6806 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z524,Z4449,(R (R Z7684 u24 24) u64 64),Z524⟩,⟨Z1421,Z5215,Z1421,Z1421⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6248 u24 24),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3531,(R Z6974 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3826,(R Z7370 u108 108),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4771,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1650,Z5459,Z1650,Z1650⟩,⟨(R u49 Z2591 49),(R Z6452 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,(R (R Z4088 u38 38) u102 102),(R (R (R Z7459 u16 16) u80 80) u99 99),Z261⟩,⟨(R Z1118 u24 24),(R Z4942 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1870 u108 108),Z5712,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2970 u60 60),Z6676,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z4278 u38 38) u84 84) u102 102),Z7585,(R Z404 u80 80)⟩,⟨Z1311,Z5095,Z1311,Z1311⟩,⟨(R (R Z2236 u99 99) u108 108),Z6092,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3352,(R Z6826 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R Z561 u91 91),(R Z4496 u91 91),(R Z7741 u108 108),(R Z561 u91 91)⟩,⟨(R u29 Z1477 29),(R Z5248 u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3586,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R (R Z7408 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),Z4800,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1733 u38 38),(R Z5526 u91 91),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2682 49),(R Z6506 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z4140,(R (R (R Z7478 u16 16) u64 64) u80 80),Z300⟩,⟨Z1144,Z4980,Z1144,Z1144⟩,⟨Z2048,(R Z5906 u24 24),Z2048,Z2048⟩,⟨(R u124 Z3033 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z475,(R (R Z4336 u38 38) u102 102),(R Z7637 u24 24),Z475⟩,⟨Z1344,(R (R (R Z5129 u38 38) u91 91) u102 102),Z1344,Z1344⟩,⟨(R Z2263 u60 60),Z6158,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3413,(R Z6851 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z587 u16 16),Z4563,(R Z7782 u99 99),(R Z587 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z5280 u38 38) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3637,(R (R (R Z7190 u16 16) u24 24) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z159,Z3974,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u99 99),Z159⟩,⟨(R (R Z984 u84 84) u91 91),Z4831,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1789,(R (R (R Z5589 u38 38) u91 91) u102 102),Z1789,Z1789⟩,⟨(R (R Z2785 u102 102) u126 126),Z6552,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4172,Z7498,(R u103 Z335 103)⟩,⟨Z1180,Z5014,Z1180,Z1180⟩,⟨Z2133,Z5988,Z2133,Z2133⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z501,Z4394,(R (R Z7658 u24 24) u99 99),Z501⟩,⟨Z1370,Z5173,Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R Z6206 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3467,(R (R Z6917 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4604 u38 38) u102 102),(R (R Z7832 u64 64) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5347 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2519 113),Z6360,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3713,(R (R Z7264 u64 64) u99 99),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38024 ok38024)
