import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s33629 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 140753461534830) (lf 57349)) (node (lf 100616656707719) (lf 783720902826508332) (lf 1153056756886061112) (lf 100616656707719)) (node (lf 126458200121538) (lf 10603790366) (lf 126458200121538) (lf 126458200121538)) (node (lf 16443613413) (lf 15033172044) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3375481) (lf 9076861011850404134926) (lf 1155085)) (node (lf 1071961176664260774) (lf 85772108152860) (lf 9076843033735778336848) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 117659019378774) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040935654) (lf 972862741193359374) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108257235091) (lf 10603749406) (lf 936838887815643172) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 12886147136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 864786791067549742) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597337) (lf 137999849914406) (lf 7852597337) (lf 7852597337))) (node (node (lf 1286299) (lf 138546787221571) (lf 114354578554928) (lf 1286299)) (node (lf 4094074925) (lf 1008892084880998428) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 12214435894) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 130852286480452) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7969885229540465754124) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 98965710766132) (lf 1044953867785797700) (lf 127554691580068)) (node (lf 57730333745221) (lf 9298122870339612098590) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 1135023662652325972) (lf 15638257863) (lf 15638257863))) (node (node (lf 774698310208405636) (lf 85771571191836) (lf 7674737328758622568468) (lf 774698310208405636)) (node (lf 7717953587) (lf 86871620059166) (lf 1153049062452035672) (lf 7717953587)) (node (lf 16309215443) (lf 9297969755648862617644) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510992464) (lf 1062934734143586324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230218758660702340) (lf 1008900880973979692) (lf 1153030367264423972) (lf 7822230218758660702340)) (node (lf 35737953558581) (lf 116558434009172) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 8265105211006091182126) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347548) (lf 140754334040102) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8117414155484147122316) (lf 14362894422) (lf 1062963868517138480) (lf 8117414155484147122316)) (node (lf 1564735) (lf 116558702215196) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 105558351380544) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 1071965573368102982) (lf 3211559) (lf 3211559)))) (node (node (node (lf 122887) (lf 3359067) (lf 738668408778031118) (lf 122887)) (node (lf 24741897609229) (lf 12886081600) (lf 8560226107782356140102) (lf 24741897609229)) (node (lf 59928820162629) (lf 11544100908) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638233256) (lf 135250333098102) (lf 15638233256) (lf 15638233256))) (node (node (lf 96217938911367) (lf 86871619690526) (lf 8707610882799672016918) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 1135001674298916908) (lf 9076897090125446414440) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 963864884029227052) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566517) (lf 1130531059885998102) (lf 8389566517) (lf 8389566517))) (node (node (lf 100615985504407) (lf 1135006070465912884) (lf 936839987327270950) (lf 100615985504407)) (node (lf 864792845495992472) (lf 8264852999531353325596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 761883) (lf 105565196386356) (lf 761883) (lf 761883)) (node (lf 141304157438144) (lf 130850138996784) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 158336117375006) (lf 105563317993536) (lf 1108015258624950320) (lf 158336117375006)) (node (lf 4362543153) (lf 6420241643651337650206) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214430691536) (lf 9298122889031309770816) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211569) (lf 1107999867945271376) (lf 3211569) (lf 3211569)))) (node (node (node (lf 891803995751956615) (lf 3309923) (lf 972855590743736334) (lf 891803995751956615)) (node (lf 1062944631225090188) (lf 1008922874427998292) (lf 8781713137456840015942) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 105564391473216) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129722466349) (lf 1098963530625744908) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161191059) (lf 85767142006812) (lf 9076770944255903072278) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135006072345428020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9298122878036193493036) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986798679) (lf 936838892849070116) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900678) (lf 5100863523) (lf 8560226090190170095654) (lf 7896026205551489900678)) (node (lf 1564851) (lf 783712104586002460) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 9298167918430513791028) (lf 2056403) (lf 2056403)) (node (lf 3227913) (lf 1130537659237564472) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063557) (lf 783713206245113886) (lf 1153030368606601272) (lf 99517145063557)) (node (lf 1728707) (lf 7084360459103108497438) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 1135024762163740744) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 1130538761970434152) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 140754334679156) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 954857688666898476) (lf 1062958370958917700) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 1134993975838081054) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 14227767374) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3506553) (lf 8707538824106122330132) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 10470227996) (lf 9076861048134287851600) (lf 8781505959233624260750)) (node (lf 12396716465226540220488) (lf 15033761888) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040902830) (lf 1071934784895041550) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516339658901) (lf 1376419) (lf 1107975676205858852) (lf 99516339658901)) (node (lf 101717107859607) (lf 10201464904) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 9298023799943902789678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862825528) (lf 1130517866820010022) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1286173) (lf 13087146062) (lf 130849266237488) (lf 1286173)) (node (lf 8389107757) (lf 85767142080540) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 8265105215404137693238) (lf 14832803997) (lf 14832803997)) (node (lf 3408159) (lf 138005219033156) (lf 3408159) (lf 3408159)))) (node (node (node (lf 303109) (lf 3539279) (lf 9076734909961325903884) (lf 303109)) (node (lf 1400875) (lf 12080775220) (lf 140751984590916) (lf 1400875)) (node (lf 5973352521) (lf 123155906297886) (lf 5973352521) (lf 5973352521)) (node (lf 16040911015) (lf 123159664394326) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 9664266307) (lf 8707800032884510294036) (lf 1171471)) (node (lf 12282388627) (lf 11275534408) (lf 1153051261475323992) (lf 12282388627)) (node (lf 48933972369477) (lf 9297978762848117375020) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 1130493676490096662) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327059) (lf 11543273516) (lf 8781587017975575740452) (lf 30238650327059)) (node (lf 1405158271937331252) (lf 1135024764043100246) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 123709622509781) (lf 9298167915131978907694) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852565098911132447113276) (lf 16844881968) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014031999119) (lf 15033983072) (lf 140751447654448) (lf 105014031999119)) (node (lf 4228309039) (lf 1008892085954936860) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1135012667535753280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375405) (lf 1107994368239648838) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 747675608032788494) (lf 1543626759)) (node (lf 59926672416781) (lf 123154966773832) (lf 9076734941847163109446) (lf 59926672416781)) (node (lf 59928551661581) (lf 1008901985317683246) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 738675560435449868) (lf 7315742763) (lf 7315742763))) (node (node (lf 783713206245908614) (lf 10201137187) (lf 1098960780235505686) (lf 783713206245908614)) (node (lf 101716973740181) (lf 95667712786478) (lf 9076870070726705397868) (lf 101716973740181)) (node (lf 134705007239381) (lf 954857684640301100) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664576213) (lf 1107970730551590934) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118209782161559) (lf 100060658950198) (lf 936839987327434790) (lf 118209782161559)) (node (lf 499739) (lf 783718704608559132) (lf 499739) (lf 499739)) (node (lf 1007699) (lf 98963563282484) (lf 1007699) (lf 1007699)) (node (lf 3162371) (lf 138005084799024) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 116558434271316) (lf 140753461166128) (lf 1368227)) (node (lf 106115624304824) (lf 7895981169550786134046) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 1135012667536048192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 1130531064315183192) (lf 3391797) (lf 3391797)))) (node (node (node (lf 145140366753796) (lf 3309929) (lf 8560181040999756775438) (lf 145140366753796)) (node (lf 26941189349415) (lf 1135030261064368224) (lf 9003083073541012045894) (lf 26941189349415)) (node (lf 61028197523471) (lf 117659019165768) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639725) (lf 698140415144149006) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 9076861016248450646038) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 100065759297590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 123156845821996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259798) (lf 1062939682415673380) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119309428007063) (lf 5235081283) (lf 8781623047872106397734) (lf 119309428007063)) (node (lf 1466539) (lf 810733702350274588) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 138550545711156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391755) (lf 108859906113604) (lf 3391755) (lf 3391755))) (node (node (lf 8412490009117514285188) (lf 86871082893342) (lf 8560262128882793775160) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 9297969747952281223198) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315726437) (lf 138546787516488) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 1071986464089030764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 7969732107153134878732) (lf 1335429)) (node (lf 8486285992611741450374) (lf 11543904300) (lf 140750776483908) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 1134993975838097438) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 15033172046) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720907) (lf 3375485) (lf 8707610881700160389140) (lf 86321394720907)) (node (lf 62126769446957) (lf 810734804546256926) (lf 1153052360450097232) (lf 62126769446957)) (node (lf 15034097808) (lf 7084333445201925619756) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946225) (lf 1130493676355878932) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136316053) (lf 819749694678155308) (lf 936838887815807012) (lf 117110136316053)) (node (lf 135801968320663) (lf 117657945423948) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 11677532206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693417238545760312) (lf 1062940781927301158) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 6241361933) (lf 1597518) (lf 936857579513495600) (lf 6241361933)) (node (lf 12953559197) (lf 1134992876326453276) (lf 12953559197) (lf 12953559197)) (node (lf 6510338127) (lf 138550679928886) (lf 6510338127) (lf 6510338127)) (node (lf 3244321) (lf 1130517868967493702) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 9003074034455920082956) (lf 2483200005)) (node (lf 11611234443) (lf 1008906381753581622) (lf 140753058463812) (lf 11611234443)) (node (lf 1663051) (lf 783720904437121068) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1135030259722092640) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 116557896908867) (lf 1153056754470141972) (lf 9961593105863866925062)) (node (lf 31339638579237) (lf 138549740634236) (lf 9076897081329353392216) (lf 31339638579237)) (node (lf 48933972254741) (lf 864785691690139692) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 85222218039318) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 95665028186147) (lf 8781623046772594769956) (lf 47832447049751)) (node (lf 106115288719529) (lf 138548666663024) (lf 106115288719529) (lf 106115288719529)) (node (lf 123159866687700) (lf 819754093060210740) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224653501) (lf 138002668585008) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 999903581552459918) (lf 16913031292) (lf 1098997064119550000) (lf 999903581552459918)) (node (lf 12953575599) (lf 138548935098396) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 105560633098304) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506477) (lf 1130522267685158992) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 1153012773601722382) (lf 4764917767)) (node (lf 90673421238059478307651596) (lf 9664593996) (lf 8781623065464292442182) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947084) (lf 954862088324022324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 85221546950668) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237388) (lf 138548666662979) (lf 1098960780235669526) (lf 114358941237388)) (node (lf 103916265447589) (lf 11678187566) (lf 1153056760375722092) (lf 103916265447589)) (node (lf 990910679573217428) (lf 11543347244) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1135041812513980628) (lf 90170355744804) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615985488007) (lf 13087719478) (lf 140748628983846) (lf 100615985488007)) (node (lf 417835) (lf 92369446633500) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1135006070465986612) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 17181925424) (lf 3293443) (lf 3293443))) (node (node (lf 29140078338053) (lf 711654512695427100) (lf 936849882932084792) (lf 29140078338053)) (node (lf 140750441922744) (lf 7084333437505344225310) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 7516815432) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 1130537661385048152) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1006739467) (lf 3309933) (lf 1153035863346249742) (lf 1006739467)) (node (lf 61026049777679) (lf 16912613500) (lf 1153055658313941062) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 11275206732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 130307833233580) (lf 137998239137806) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801122323) (lf 810734798842003486) (lf 747687701318516772) (lf 46732801122323)) (node (lf 34638441930775) (lf 1135007171857055798) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 7822230230848925761582) (lf 122610110881991) (lf 122610110881991)) (node (lf 135805122822326) (lf 1098968479434702884) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 972878684850667668) (lf 589891) (lf 1153051258119880742) (lf 972878684850667668)) (node (lf 2056363) (lf 864776895462899740) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 864791191529979958) (lf 8389402717) (lf 8389402717)) (node (lf 3244301) (lf 118757658394692) (lf 3244301) (lf 3244301))) (node (node (lf 56628540203047) (lf 1134993977180651550) (lf 9003056044246666379320) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 864777994974527518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 7516831820) (lf 7315693637) (lf 7315693637)) (node (lf 3473729) (lf 1108015258960576620) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 8707691942095406694412) (lf 1335431)) (node (lf 128104447402149) (lf 1008901983707070510) (lf 1071971067906097220) (lf 128104447402149)) (node (lf 5973286983) (lf 9298113863140357341214) (lf 5973286983) (lf 5973286983)) (node (lf 7986798631) (lf 117661971955796) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743109) (lf 3473789) (lf 891794094777991188) (lf 95117487743109)) (node (lf 1369155863667154988) (lf 86871619780638) (lf 8707908156658962727000) (lf 1369155863667154988)) (node (lf 7718215763) (lf 810742495758942252) (lf 7718215763) (lf 7718215763)) (node (lf 62129722695761) (lf 85222083821588) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283269) (lf 94568939356204) (lf 7674737337554715590692) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 117657945423950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 95665028448302) (lf 5973401685) (lf 5973401685)) (node (lf 2072827) (lf 1130537658029604902) (lf 2072827) (lf 2072827))) (node (node (lf 846763051944411276) (lf 1135023667417153620) (lf 1107994367903711280) (lf 846763051944411276)) (node (lf 16980091061) (lf 10469621788) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 1008911876090298432) (lf 6375989279) (lf 6375989279)) (node (lf 3260709) (lf 1044943973456347206) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 6124994650483552600078) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 954868683783176256) (lf 1108016358136594500) (lf 8633859947400709554314)) (node (lf 5302214667) (lf 94569274916908) (lf 5302214667) (lf 5302214667)) (node (lf 128108541542568) (lf 85221547401228) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 87420906365063) (lf 138548129792067) (lf 7969732112650693017622) (lf 87420906365063)) (node (lf 64325255864341) (lf 94568201158700) (lf 9003074085033454960744) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 105564659515436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 936833944711200790) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87421443301523) (lf 98961147322420) (lf 9076861023945032040484) (lf 87421443301523)) (node (lf 106115288703129) (lf 711654508132024348) (lf 106115288703129) (lf 106115288703129)) (node (lf 123159866671256) (lf 864790089736650804) (lf 123159866671256) (lf 123159866671256)) (node (lf 9335178535360133824700) (lf 138004279394352) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6510092319) (lf 94568201715756) (lf 1071984262045827120) (lf 6510092319)) (node (lf 12819226783) (lf 92369580523550) (lf 12819226783) (lf 12819226783)) (node (lf 1013431976714764496) (lf 954868681635692608) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 1130533262801600592) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 140747018207246) (lf 13355835527)) (node (lf 130303739076749) (lf 123154966773838) (lf 8707908146763358076998) (lf 130303739076749)) (node (lf 61028331806791) (lf 12215189558) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478765) (lf 1062934733606715404) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1204243) (lf 878297595318222876) (lf 8707800033984021921814) (lf 1204243)) (node (lf 134702591025317) (lf 98966247669812) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269854716052) (lf 954857686519414828) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1135041811574325428) (lf 137999715696676) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6715326495144419672198) (lf 1135012667535679552) (lf 8707755006783841157158) (lf 6715326495144419672198)) (node (lf 1548467) (lf 774704905331245084) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 9298113875234985246772) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1044936279022436408) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044026257412) (lf 1008892088102420508) (lf 7674737348549831868472) (lf 88255274414894044026257412)) (node (lf 614467) (lf 8264925058224903012382) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 639048) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 1071984265065775208) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624254603) (lf 3457393) (lf 9076770939857856561166) (lf 13624254603)) (node (lf 105015105872015) (lf 783712107270357020) (lf 9076770976141740277840) (lf 105015105872015)) (node (lf 62127843434573) (lf 1376334) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 137998239301646) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 954849988058832926) (lf 9076545771971115532324) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 105563317452864) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 7896026214343152943150) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913337) (lf 91269867372582) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269787) (lf 116561319460940) (lf 1062950674377408560) (lf 1269787)) (node (lf 4362575925) (lf 864776897878818844) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 100063074910262) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 127551604064324) (lf 3277077) (lf 3277077))) (node (node (lf 88859811120685952352403462) (lf 11275468872) (lf 9076861034940148318264) (lf 88859811120685952352403462)) (node (lf 43435608825863) (lf 9298023791147809767454) (lf 43435608825863) (lf 43435608825863)) (node (lf 6778560549) (lf 14227767372) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1130537662861443182) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 140754334629998) (lf 90119)) (node (lf 127005875314855) (lf 819749699845537836) (lf 936857579513495620) (lf 127005875314855)) (node (lf 117661100425350) (lf 954849988058906654) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676901) (lf 917580) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888523) (lf 3408249) (lf 9076870019049658892302) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 963856092365504540) (lf 1153049061915164752) (lf 1071952929991475342)) (node (lf 62127843418185) (lf 1135024765116842070) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407344877742) (lf 1044920335231418382) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626131) (lf 13087522846) (lf 972867685371478052) (lf 99516339626131)) (node (lf 101717107957927) (lf 116558433779784) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 864786791201767470) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852597305) (lf 891803996086911014) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302683) (lf 622659) (lf 118753161936944) (lf 1302683)) (node (lf 4094074909) (lf 85769423749148) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 12214452278) (lf 16980386013) (lf 16980386013)) (node (lf 3490077) (lf 138004682096708) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3408207) (lf 9002902897670079692812) (lf 1089541)) (node (lf 1044936279962468516) (lf 98965710815284) (lf 1062968266563715140) (lf 1044936279962468516)) (node (lf 5973286981) (lf 117658348077086) (lf 5973286981) (lf 5973286981)) (node (lf 15638257831) (lf 14227996756) (lf 15638257831) (lf 15638257831))) (node (node (lf 774704907479523466) (lf 94567664214060) (lf 8707754996888236507156) (lf 774704907479523466)) (node (lf 12282405043) (lf 10604445726) (lf 8781713147352444665944) (lf 12282405043)) (node (lf 14430134419) (lf 98967589650476) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510795824) (lf 1071941933398343700) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7822230220957683957892) (lf 94565516730412) (lf 7969930278730879074340) (lf 7822230220957683957892)) (node (lf 3825655861) (lf 1135023664531472468) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 963865985285799982) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675347516) (lf 101165472088112) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 123152819290147) (lf 1071971067906097200) (lf 1302559)) (node (lf 4362592311) (lf 8265105201110486532124) (lf 4362592311) (lf 4362592311)) (node (lf 6510338137) (lf 954868679756578880) (lf 6510338137) (lf 6510338137)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3391835) (lf 7674584203072756809742) (lf 188423)) (node (lf 26941055082509) (lf 9664299080) (lf 8707800060372300988486) (lf 26941055082509)) (node (lf 44535388872717) (lf 819750800967778350) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 698136016963354636) (lf 1925227) (lf 1925227))) (node (node (lf 711647915559436422) (lf 11275624600) (lf 936831191234248726) (lf 711647915559436422)) (node (lf 93091568025196665124454420) (lf 11543969836) (lf 1153055660595642472) (lf 93091568025196665124454420)) (node (lf 134704738771155) (lf 94565516771372) (lf 134704738771155) (lf 134704738771155)) (node (lf 7852564533) (lf 1062934734277804054) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171548823) (lf 1135014320561684532) (lf 972868784883105830) (lf 118208171548823)) (node (lf 833265998702641304) (lf 711654510547943452) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 778323) (lf 98961147363380) (lf 778323) (lf 778323)) (node (lf 141304157438144) (lf 138004682096688) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 303139) (lf 10201727048) (lf 140753326932016) (lf 303139)) (node (lf 11806208975238779568176) (lf 7084324430306089467934) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 117660629778496) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 1130538760359821392) (lf 3244337) (lf 3244337)))) (node (node (node (lf 17716789252) (lf 3342691) (lf 1044913185855406094) (lf 17716789252)) (node (lf 1062952877763674252) (lf 1135023663994601556) (lf 9003074066341757288518) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 12886278208) (lf 43435743043599) (lf 43435743043599)) (node (lf 59930162339885) (lf 1130537656284774412) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 12013723795) (lf 954848888547205148) (lf 8781695096670051434518) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 12080840756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 117659287601196) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1130522264732368932) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551422750854) (lf 10939367496) (lf 8781587019075087368230) (lf 7896026205551422750854)) (node (lf 1564843) (lf 9297942725255005323292) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 123157382692916) (lf 1728667) (lf 1728667)) (node (lf 3260681) (lf 1107986671658254392) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499013) (lf 810734804009386014) (lf 8781587028970692018232) (lf 99517413499013)) (node (lf 46734412161093) (lf 810734799445983262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 14362001480) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 140753058881640) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 140753998405750) (lf 1106053)) (node (lf 127005875298439) (lf 1008900884195442732) (lf 1071965570347876420) (lf 127005875298439)) (node (lf 44535120453701) (lf 10603823134) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 117655261069390) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887652997285959254020) (lf 3539321) (lf 7674584206371291693076) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 92369581178910) (lf 1153051260938453072) (lf 35737416622125)) (node (lf 1835217) (lf 138549740404848) (lf 1835217) (lf 1835217)) (node (lf 131407344877742) (lf 1130534357884059662) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525703317) (lf 783720904101576748) (lf 828752495953510436) (lf 117108525703317)) (node (lf 135802102669479) (lf 1245256) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 105564793733166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 1130522264866586662) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1946329101) (lf 138546787237955) (lf 134148203774000) (lf 1946329101)) (node (lf 8389107741) (lf 954848888547278876) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 117659958689846) (lf 16980353181) (lf 16980353181)) (node (lf 3440927) (lf 17181139012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 565253) (lf 3244369) (lf 8707836057283482812428) (lf 565253)) (node (lf 3154485291) (lf 100065222393910) (lf 1062977062656868420) (lf 3154485291)) (node (lf 7047094345) (lf 1134993975838375966) (lf 7047094345) (lf 7047094345)) (node (lf 16577781959) (lf 1135024762163953750) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603750411) (lf 13087408200) (lf 9076861015148939018260) (lf 25840603750411)) (node (lf 16308953267) (lf 11275534412) (lf 9003083083436616695896) (lf 16308953267)) (node (lf 64327135158341) (lf 100067101294636) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986913395) (lf 747682760361295894) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 107214061240366) (lf 9002947946860493013028) (lf 47830836371475)) (node (lf 106115288719541) (lf 14362542166) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764505) (lf 123156980039726) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719085) (lf 108862053597232) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 855771350710796430) (lf 138546787516483) (lf 1044953867785797680) (lf 855771350710796430)) (node (lf 4228309023) (lf 123155772080156) (lf 4228309023) (lf 4228309023)) (node (lf 123710025179345) (lf 12885524544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391789) (lf 1130538759688732742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 7674593210272011567118) (lf 2617368583)) (node (lf 59926403915789) (lf 9664593992) (lf 1153035867104346182) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 95668786823214) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 747682759690207244) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 10201137219) (lf 140747555078166) (lf 783713206178758790)) (node (lf 134702591025331) (lf 95667712802862) (lf 1153052362329145452) (lf 134702591025331)) (node (lf 121510599237781) (lf 963864884029259820) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664576181) (lf 140754333909014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615985488019) (lf 954863182198366262) (lf 972868784883269670) (lf 100615985488019)) (node (lf 1007677) (lf 92369446305820) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 1135006070465953844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 135250333057072) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 10201727088) (lf 140753863868464) (lf 1400995)) (node (lf 1153027620231151800) (lf 774706004842872862) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 12885819456) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 1062968269717995608) (lf 3424565) (lf 3424565)))) (node (node (node (lf 17717329926) (lf 3342697) (lf 1153030365788028942) (lf 17717329926)) (node (lf 26941189316623) (lf 15033565280) (lf 9076870049835984470086) (lf 26941189316623)) (node (lf 100949364644900102929465414) (lf 123156577386568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 738675560569667598) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1220629) (lf 13087506460) (lf 9076870023447705403414) (lf 1220629)) (node (lf 1499191) (lf 100065759313974) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1135001672419770412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 1130533259848810532) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007061) (lf 116553870278723) (lf 1153040263003439142) (lf 119309428007061)) (node (lf 1466523) (lf 98966515908636) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 864791188845625398) (lf 1810525) (lf 1810525)) (node (lf 3490059) (lf 138001997414468) (lf 3490059) (lf 3490059))) (node (node (lf 8412526037914533249156) (lf 86871082909726) (lf 8707836081472738623544) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 98966650126366) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 917576) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 1130534364192292972) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 936825693676109836) (lf 1597573)) (node (lf 8486322021408760414342) (lf 864786795630952494) (lf 972891874627551300) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 10603839518) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 138546787516494) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 3391869) (lf 936830091722620948) (lf 95117487743115)) (node (lf 1369129474381430828) (lf 864778000074801182) (lf 9076897076931306881104) (lf 1369129474381430828)) (node (lf 15034097808) (lf 783720898263105580) (lf 15034097808) (lf 15034097808)) (node (lf 62129856913489) (lf 747682760227078164) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 972867685371641892) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 10201464908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 963865983540887598) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 1130533259983028262) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 1008922871206674499) (lf 972886377069330480) (lf 85837127663780156267462668)) (node (lf 16980123837) (lf 10469605404) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 105558217130048) (lf 6510338079) (lf 6510338079)) (node (lf 3178789) (lf 972886381565771846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 9076861010750892507148) (lf 4630683653)) (node (lf 15772000427) (lf 12214992950) (lf 1071986461069115460) (lf 15772000427)) (node (lf 5302231115) (lf 864785697729937452) (lf 5302231115) (lf 5302231115)) (node (lf 7584161865) (lf 15033303136) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961593105864873598982) (lf 123154966773795) (lf 738672805482364950) (lf 9961593105864873598982)) (node (lf 29140480991253) (lf 1376408) (lf 1153055659521900632) (lf 29140480991253)) (node (lf 51132995510293) (lf 7822284272944942678060) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 82471627030550) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256632915856606773254) (lf 95665028358190) (lf 9002983975657512042532) (lf 10256632915856606773254)) (node (lf 106115288719513) (lf 1245296) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627905638552) (lf 100067638165556) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445872513900345131228) (lf 118757658394672) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 85772108693532) (lf 1108004263508508720) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 774711505488019486) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474265) (lf 1135012667535769664) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522861) (lf 1044949473161969744) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 78069889368078) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 138548129792076) (lf 9002983994349209714758) (lf 90673421238057828838834188)) (node (lf 100344827939107644646129676) (lf 1135006073419169844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 891797947766325260) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237388) (lf 1245251) (lf 1107967979624628246) (lf 114358941237388)) (node (lf 103916265447573) (lf 819754098428919860) (lf 1153055660998295662) (lf 103916265447573)) (node (lf 9003002018649834406036) (lf 94565516820524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513980596) (lf 137999715532836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118208171532423) (lf 105558217089088) (lf 7674737338654227218470) (lf 118208171532423)) (node (lf 1007667) (lf 11275567132) (lf 1007667) (lf 1007667)) (node (lf 2056413) (lf 12080218164) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 138001057873976) (lf 3350935) (lf 3350935))) (node (node (lf 55528894341157) (lf 864776900026302492) (lf 972878680487919672) (lf 55528894341157)) (node (lf 140750441906360) (lf 783713201681711134) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 138546787221576) (lf 1876131) (lf 1876131)) (node (lf 3408183) (lf 140754334449752) (lf 3408183) (lf 3408183)))) (node (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 8560262105793049591822) (lf 80396297311661228071944203)) (node (lf 91276186993368266130636814) (lf 711654513232298012) (lf 8560262142076933308496) (lf 91276186993368266130636814)) (node (lf 1712209) (lf 138549740404812) (lf 1712209) (lf 1712209)) (node (lf 138554371817644) (lf 828747553117241358) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 46732801187861) (lf 86866250981406) (lf 7674593222366639472676) (lf 46732801187861)) (node (lf 31339772698647) (lf 12215058486) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653084887) (lf 810743597954924590) (lf 135804653084887) (lf 135804653084887)) (node (lf 1112522164304265398) (lf 1130538757407031332) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 1597512) (lf 1153052357631524902) (lf 972878684850667668)) (node (lf 2056347) (lf 864776895597117468) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 105565330604086) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 138003205521476) (lf 3162383) (lf 3162383))) (node (node (lf 10846928735012479320070) (lf 10604380190) (lf 9076843020541638803512) (lf 10846928735012479320070)) (node (lf 97926681115943859833552900) (lf 7822284265248361283614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 639052) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 140753327317100) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1153022669072302092) (lf 1597575)) (node (lf 128105521160359) (lf 95667176210478) (lf 1098992666072973380) (lf 128105521160359)) (node (lf 7047028807) (lf 116558836432926) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 1008922872280514644) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 3506557) (lf 936830091722784788) (lf 95118293082253)) (node (lf 1466419) (lf 954849992622374942) (lf 8781695132953935151192) (lf 1466419)) (node (lf 14430150867) (lf 810742496027377708) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 137998641954836) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6641530511650192507012) (lf 107213927055404) (lf 7969885242734605287460) (lf 6641530511650192507012)) (node (lf 9076653869361651826838) (lf 10201464910) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 11677581358) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056435) (lf 1107976778201088038) (lf 2056435) (lf 2056435))) (node (node (lf 990878240020267148) (lf 14227767363) (lf 140750776483888) (lf 990878240020267148)) (node (lf 12684992669) (lf 7896161312436369653788) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 105560633049152) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1130531063107223622) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 8707538820807587446798) (lf 11074183301)) (node (lf 1417261) (lf 1008911879311720512) (lf 140753461166148) (lf 1417261)) (node (lf 128656485138570) (lf 1008900885806055468) (lf 128656485138570) (lf 128656485138570)) (node (lf 128108541542568) (lf 16844718107) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96216999387271) (lf 1179683) (lf 7305658333195195957270) (lf 96216999387271)) (node (lf 64324987297813) (lf 94568201175084) (lf 9076861061328427384936) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 94563100852268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 1130517865746268182) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834835) (lf 107214463926324) (lf 1153052357497307172) (lf 100615582834835)) (node (lf 101716973658265) (lf 711654508266242076) (lf 101716973658265) (lf 101716973658265)) (node (lf 778333) (lf 7822284277342989189172) (lf 778333) (lf 778333)) (node (lf 141304224555201) (lf 129752774836272) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6510092317) (lf 95667713343534) (lf 140753058463792) (lf 6510092317)) (node (lf 864796144030826654) (lf 954855490583167006) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942040) (lf 9298113881832055013440) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506479) (lf 1071971070926241872) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 9002839848374808018958) (lf 11208417415)) (node (lf 130304812884109) (lf 9664593998) (lf 8781695123058330501190) (lf 130304812884109)) (node (lf 44535523106831) (lf 105564391145536) (lf 44535523106831) (lf 44535523106831)) (node (lf 59930564993069) (lf 1071941932861472780) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1543675923) (lf 864776894858919964) (lf 9002947939163911618582) (lf 1543675923)) (node (lf 134702591025301) (lf 98966247686196) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 9298113870836938735660) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 891802896575283236) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 12885426211) (lf 8781541983078813581350) (lf 7895918115861830975622)) (node (lf 1548459) (lf 94568469331996) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 116560312827956) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 1130531062167699512) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 10470162460) (lf 7969885253729721565240) (lf 99517413531813)) (node (lf 680003) (lf 783713204097630238) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1008922871206674504) (lf 1892515) (lf 1892515)) (node (lf 3277113) (lf 1130534363923857512) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11476787339) (lf 3482023) (lf 8781695092272004923406) (lf 11476787339)) (node (lf 131403384938639) (lf 864776900563173404) (lf 1153040265822011472) (lf 131403384938639)) (node (lf 53331750412361) (lf 116559507750996) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856700463) (lf 891797947900542990) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10182981059645083369476) (lf 1008893184392585246) (lf 1153012775078117412) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 963875883574804544) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415255) (lf 819750797209681966) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815065) (lf 137999849750566) (lf 7986815065) (lf 7986815065))) (node (node (lf 237595) (lf 123151745384515) (lf 1071957873766367280) (lf 237595)) (node (lf 4362575917) (lf 105563585773596) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 1135007169977581622) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 138004279394372) (lf 3162391) (lf 3162391))) (node (node (lf 100617059377319) (lf 11275468876) (lf 9076870042139403075640) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 105563719991326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 14362001484) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 1108016360619688046) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 1130538762775740532) (lf 155655)) (node (lf 127004935774343) (lf 864785696119324716) (lf 972886377069330500) (lf 127004935774343)) (node (lf 126457193447558) (lf 963857187447865374) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443547813) (lf 16912449612) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674763) (lf 3424633) (lf 1153052356020912142) (lf 42334217674763)) (node (lf 1071961176664260750) (lf 1008892088639291420) (lf 8781713142954398154832) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 14362673238) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407344877742) (lf 1062934733740933134) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108525670547) (lf 100066832859171) (lf 1044925280483147812) (lf 117108525670547)) (node (lf 101717107957911) (lf 117657945423944) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 7822284274044454305838) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 1130512369261789222) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269907) (lf 1597516) (lf 127550328700976) (lf 1269907)) (node (lf 8389107765) (lf 1134992876326420508) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 954863184077553718) (lf 15101304989) (lf 15101304989)) (node (lf 3522845) (lf 138005084799044) (lf 3522845) (lf 3522845)))) (node (node (node (lf 106501) (lf 3457359) (lf 9076689873965052117004) (lf 106501)) (node (lf 127555698237606) (lf 954862086713409588) (lf 1071975465952673860) (lf 127555698237606)) (node (lf 7047028805) (lf 1008893185466564638) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 138552693194836) (lf 16577847527) (lf 16577847527))) (node (node (lf 774704907278172292) (lf 98965710725172) (lf 1153030366190682132) (lf 774704907278172292)) (node (lf 12148170899) (lf 98967322034228) (lf 9003074076237361938520) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 819749695013699628) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488242360368) (lf 140754333892628) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7822230220957885309060) (lf 107213927350316) (lf 8560226089090658467876) (lf 7822230220957885309060)) (node (lf 4362543159) (lf 14228324436) (lf 4362543159) (lf 4362543159)) (node (lf 5973385289) (lf 9298122879135705120814) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050675216444) (lf 101163324604464) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2080563215) (lf 1135030259721961539) (lf 1098992666072973360) (lf 2080563215)) (node (lf 4362592303) (lf 963856089681149980) (lf 4362592303) (lf 4362592303)) (node (lf 6510321745) (lf 963875879145537600) (lf 6510321745) (lf 6510321745)) (node (lf 3309863) (lf 1098987171132375110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3440987) (lf 7969732108252646506510) (lf 319495)) (node (lf 59926672416805) (lf 116557896908872) (lf 8781587036667273412678) (lf 59926672416805)) (node (lf 59928820162573) (lf 864786797241565230) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 698139315498287116) (lf 7449976939) (lf 7449976939))) (node (node (lf 783705509597364358) (lf 95667712540707) (lf 972859988790083606) (lf 783705509597364358)) (node (lf 93091568025198314593222676) (lf 864786796167823406) (lf 1153056760107286632) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 1135001672419442732) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852433461) (lf 1130533258909286422) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615582834823) (lf 12080144436) (lf 140748628820006) (lf 100615582834823)) (node (lf 864792845495894168) (lf 86871887822876) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778315) (lf 954862082686779444) (lf 778315) (lf 778315)) (node (lf 17248813248) (lf 134148203610139) (lf 17248813248) (lf 17248813248))) (node (node (lf 319523) (lf 10201727052) (lf 1099009158747635760) (lf 319523)) (node (lf 141300197744825) (lf 774706002426953758) (lf 141300197744825) (lf 141300197744825)) (node (lf 827427) (lf 9298167925027583557696) (lf 827427) (lf 827427)) (node (lf 3309873) (lf 140751448268880) (lf 3309873) (lf 3309873)))) (node (node (node (lf 145140366753796) (lf 3178857) (lf 1062927584633323534) (lf 145140366753796)) (node (lf 1062952877763625100) (lf 14228258900) (lf 9076861042636729712710) (lf 1062952877763625100)) (node (lf 61029271330887) (lf 11274911816) (lf 61029271330887) (lf 61029271330887)) (node (lf 68726792233005) (lf 1107970729880502284) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161207443) (lf 85769423708188) (lf 9076843001849941131286) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 864791194214334518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 1008900882047959084) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 1044925283906158628) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 101715094462613) (lf 5100863555) (lf 1153035864956862502) (lf 101715094462613)) (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 1135006070466281524) (lf 2056395) (lf 2056395)) (node (lf 3293449) (lf 140754334187576) (lf 3293449) (lf 3293449))) (node (node (lf 6641602578041397330052) (lf 864777999537930270) (lf 9002947957855609290808) (lf 6641602578041397330052)) (node (lf 42336097181701) (lf 810734799580200990) (lf 42336097181701) (lf 42336097181701)) (node (lf 8929278100447367282850) (lf 1135030259721961544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506491) (lf 140754334580840) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 140754334695542) (lf 1138821)) (node (lf 6715398561535624495238) (lf 94567664582700) (lf 1098987168514752580) (lf 6715398561535624495238)) (node (lf 48933166964805) (lf 954849988058923038) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 14362001486) (lf 7986815079) (lf 7986815079))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 7969732111551181389844) (lf 9887797112474035109892)) (node (lf 62125695688749) (lf 774706007527227422) (lf 9003083079038570184784) (lf 62125695688749)) (node (lf 15034097808) (lf 1376368) (lf 15034097808) (lf 15034097808)) (node (lf 62129856946281) (lf 1107970730014720014) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516071190661) (lf 878297596391964716) (lf 7674674287159932289060) (lf 99516071190661)) (node (lf 135802102669463) (lf 10201186380) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 954858784151896110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872483031964266987576) (lf 1044926383417786406) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 6241361941) (lf 138551552344142) (lf 135247849619504) (lf 6241361941)) (node (lf 12953559221) (lf 963856087936237596) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 123157516910646) (lf 1826911) (lf 1826911)) (node (lf 3473695) (lf 17181925444) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 9002983962463372509196) (lf 2483134469)) (node (lf 3154468875) (lf 100065222426678) (lf 1071984262045827140) (lf 3154468875)) (node (lf 7047159881) (lf 10604118046) (lf 7047159881) (lf 7047159881)) (node (lf 16577781927) (lf 14362214486) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 9664299075) (lf 1153051256911921172) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 117659019706454) (lf 9076870059731589120088) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 864785691287486508) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896691) (lf 85222217875478) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 107214061273134) (lf 9076734923155465437220) (lf 47832446984211)) (node (lf 101717107974313) (lf 123155503775840) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509721) (lf 11677859886) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224719037) (lf 138001997414448) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 999886538786652302) (lf 917571) (lf 1062968266563715120) (lf 999886538786652302)) (node (lf 4228243487) (lf 1134992876326748188) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490649) (lf 954868679756595264) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440941) (lf 140750777180230) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 7969741115451901263886) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 1179720) (lf 8560262136579375169606) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 11678318638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 85221546786828) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 13087473736) (lf 936831191234412566) (lf 114908697059469)) (node (lf 134702322573477) (lf 963865987970154542) (lf 9076897092324469669996) (lf 134702322573477)) (node (lf 134704738771093) (lf 1008900880974053420) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664461493) (lf 747687708499165220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118208171532435) (lf 1135007169977540662) (lf 1062940778772856870) (lf 118208171532435)) (node (lf 516147) (lf 92369446338588) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 12080185396) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 138005219033136) (lf 3195139) (lf 3195139))) (node (node (lf 1466531) (lf 138548666826876) (lf 140753998102576) (lf 1466531)) (node (lf 1153027620231151800) (lf 9297933719155262193694) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 138551351017536) (lf 1925349) (lf 1925349)) (node (lf 3506485) (lf 1130533263338471512) (lf 3506485) (lf 3506485)))) (node (node (node (lf 17717329924) (lf 3195245) (lf 7969930266636251168782) (lf 17717329924)) (node (lf 61026184060967) (lf 138548129792112) (lf 1153052359779008582) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 11275206728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554371817700) (lf 747682759824424974) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 29139004465171) (lf 774706001822973982) (lf 9076897045045469675542) (lf 29139004465171)) (node (lf 31339772796967) (lf 963870386016665654) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 11543642156) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928128694) (lf 1071946881670430756) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101165338640532) (lf 138546787188803) (lf 9003074048749571244070) (lf 101165338640532)) (node (lf 2056371) (lf 100066027552796) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 864791189114060854) (lf 6510321749) (lf 6510321749)) (node (lf 3522827) (lf 114359611818052) (lf 3522827) (lf 3522827))) (node (node (lf 8412526040113556504708) (lf 954849992085504030) (lf 9002983986652628320312) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 7822239229252087496734) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 16912449608) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 1130537662727225452) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 972854491231944716) (lf 1138823)) (node (lf 8486322024707295297670) (lf 95667175882798) (lf 1044949469739221060) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 7896161313535881281566) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 917582) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 3416479) (lf 972858889278455828) (lf 95118293049483)) (node (lf 1369155862660497452) (lf 86871619731486) (lf 1153055658985029712) (lf 1369155862660497452)) (node (lf 1728595) (lf 7822203208151649861676) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 85222083657748) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117108525670533) (lf 878307491996762156) (lf 1062939679261229092) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 138548666662988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 11677564974) (lf 53332287348821) (lf 53332287348821)) (node (lf 1024123) (lf 1071947981182058534) (lf 1024123) (lf 1024123))) (node (node (lf 103914386137229) (lf 116555749425219) (lf 1044943972181000240) (lf 103914386137229)) (node (lf 12685058221) (lf 954848888547295260) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 954868679756546112) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 1130522267014070342) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 1153051256375050252) (lf 4630814725)) (node (lf 11745452171) (lf 105562780565568) (lf 1108015258624950340) (lf 11745452171)) (node (lf 7181279307) (lf 94569274867756) (lf 7181279307) (lf 7181279307)) (node (lf 13282160193960349040712) (lf 138553498501216) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 123154966773827) (lf 738672806824542230) (lf 87420906365067)) (node (lf 31339638464533) (lf 819749700382408748) (lf 1153056759033544792) (lf 31339638464533)) (node (lf 64327135043605) (lf 7896071249239915102252) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 137998776172566) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777031044682629126) (lf 11677491246) (lf 9076770951952484466724) (lf 10256777031044682629126)) (node (lf 101717107875993) (lf 16912679036) (lf 101717107875993) (lf 101717107875993)) (node (lf 119311374647448) (lf 864790089333997620) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445872513900345000124) (lf 138003205521456) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362330141) (lf 86871620321310) (lf 140751984590896) (lf 4362330141)) (node (lf 12819292335) (lf 783718704742776862) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474257) (lf 12885540928) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 1130531063778312272) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 936826793187737614) (lf 10134610055)) (node (lf 130303739125901) (lf 1179724) (lf 9076770970644182138950) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 12080971828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 936833944040112140) (lf 1941613) (lf 1941613))) (node (node (lf 13959831694) (lf 1597592) (lf 8560181045397803286550) (lf 13959831694)) (node (lf 134702859493557) (lf 864790094702706740) (lf 1153056760509939822) (lf 134702859493557)) (node (lf 1098997070630109332) (lf 11543363628) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135041812513849524) (lf 828752501791981604) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782210711) (lf 954868679756505152) (lf 7969885243834116915238) (lf 118209782210711)) (node (lf 94905178124558540946620442) (lf 774704902646890524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 12080234548) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 891813891691561016) (lf 3449251) (lf 3449251))) (node (node (lf 10773348923200854310916) (lf 85771571265564) (lf 1044936275599589432) (lf 10773348923200854310916)) (node (lf 565315) (lf 783713201815928862) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 622664) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 1062977065811017832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 8707836058382994440206) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 92369446961180) (lf 8707836094666878156880) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 1376332) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598572) (lf 85221681168398) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801122309) (lf 86866519416862) (lf 7969741127546529169444) (lf 46732801122309)) (node (lf 65424767508519) (lf 105563317403712) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 98967723868206) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913385) (lf 140748495478820) (lf 7986913385) (lf 7986913385))) (node (node (lf 118759605084310) (lf 13086867532) (lf 9076897053841562697766) (lf 118759605084310)) (node (lf 9224227824150015983770) (lf 7822284264148849655836) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 963870381587365942) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 127550328700955) (lf 3244303) (lf 3244303))) (node (node (lf 10847144907794593103878) (lf 95668787085358) (lf 1153049060304551992) (lf 10847144907794593103878)) (node (lf 1630279) (lf 7896071241543333707806) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 116555749425228) (lf 7852564549) (lf 7852564549)) (node (lf 3522881) (lf 140754334613612) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1107962482066489356) (lf 1204363)) (node (lf 128105521160357) (lf 11678122030) (lf 1107999865461932100) (lf 128105521160357)) (node (lf 57729796874309) (lf 8265105202209998159902) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 9298167936022699835476) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049477) (lf 3539325) (lf 972858889278619668) (lf 95118293049477)) (node (lf 3691421747) (lf 963857191877132318) (lf 9003056061838852423768) (lf 3691421747)) (node (lf 16309199059) (lf 7822230229749414133804) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 891797948303196180) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822122132367603810436) (lf 107213927071788) (lf 8707755005684329529380) (lf 7822122132367603810436)) (node (lf 9076653868811560468630) (lf 1245262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 954858786031042606) (lf 6510288983) (lf 6510288983)) (node (lf 2056427) (lf 1130538757541249062) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873428) (lf 14228676692) (lf 972891874627551280) (lf 990895282651873428)) (node (lf 16980091053) (lf 954848890426392604) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1135012667535720512) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 1062958374113345606) (lf 3326245) (lf 3326245)))) (node (node (node (lf 90169886736517) (lf 3473751) (lf 8781325797102559870990) (lf 90169886736517)) (node (lf 26941055131685) (lf 105562780860480) (lf 140753863868484) (lf 26941055131685)) (node (lf 44535388921925) (lf 94569275195436) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108541542568) (lf 127553751703656) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 96217938927759) (lf 1179715) (lf 7674593214670058078230) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 963864888458526764) (lf 1153051262549065832) (lf 93089501971846011145191444)) (node (lf 102762974708232082422267924) (lf 94563235069996) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679221) (lf 972862741730230294) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879251) (lf 954870335466537012) (lf 1153056755543883812) (lf 118207768879251)) (node (lf 106115288604825) (lf 7822131141761518780444) (lf 106115288604825) (lf 106115288604825)) (node (lf 761939) (lf 864790092018352180) (lf 761939) (lf 761939)) (node (lf 17249042656) (lf 138004547862576) (lf 17249042656) (lf 17249042656))) (node (node (lf 158333969612828) (lf 98966248226868) (lf 1071986461069115440) (lf 158333969612828)) (node (lf 1581121) (lf 92369580851230) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 116561118134336) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522863) (lf 1130534362313244752) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 891790796243107854) (lf 13355901063)) (node (lf 846771849111306380) (lf 138548129792078) (lf 9076843028238220197958) (lf 846771849111306380)) (node (lf 61029271347279) (lf 105564391178304) (lf 61029271347279) (lf 61029271347279)) (node (lf 68727060930637) (lf 1130534357749841932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10134659219) (lf 85766739353628) (lf 8560262110191096102934) (lf 10134659219)) (node (lf 134702322458773) (lf 954862087250280500) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 116559775957036) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 1130512369127571492) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900690) (lf 12885450816) (lf 1153030367398641702) (lf 7896026205551489900690)) (node (lf 1548443) (lf 7084333436405832597532) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 8265105214304626065460) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 1062950677531951160) (lf 3178761) (lf 3178761))) (node (node (lf 95119098552453) (lf 92369581113374) (lf 8560181064089500958776) (lf 95119098552453)) (node (lf 1630403) (lf 9297942726354516951070) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 1135023662652096584) (lf 1990891) (lf 1990891)) (node (lf 3309881) (lf 1130537662458789992) (lf 3309881) (lf 3309881)))) (node (node (node (lf 13624270987) (lf 3539313) (lf 1153049057485979662) (lf 13624270987)) (node (lf 131404458745999) (lf 85772108103708) (lf 8707908152260916215888) (lf 131404458745999)) (node (lf 62127843434569) (lf 1135023665605214292) (lf 62127843434569) (lf 62127843434569)) (node (lf 61030076637231) (lf 1130512367651176462) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 86321931657363) (lf 1134993975837745182) (lf 90164517273636) (lf 86321931657363)) (node (lf 65424633159703) (lf 1008911879848591424) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 100067235512366) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986815033) (lf 828753601303609382) (lf 7986815033) (lf 7986815033))) (node (node (lf 253979) (lf 7516815427) (lf 1098979471933243440) (lf 253979)) (node (lf 4362575901) (lf 85767007830044) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 12214403126) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 129752774836292) (lf 3277079) (lf 3277079))) (node (node (lf 96218610196615) (lf 123156577779808) (lf 9076897063737167347768) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 86866519457822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 123152819290188) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 1108016358472204398) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155659) (lf 3227975) (lf 140753864188020) (lf 155659)) (node (lf 100617059360903) (lf 94567664287788) (lf 1044943972181000260) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 86868935409694) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099008067021611172) (lf 116555749425230) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 42334217674757) (lf 3449251) (lf 1153056754067488782) (lf 42334217674757)) (node (lf 1071961176664227982) (lf 85772108431388) (lf 9003074071839315427408) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 123156577517664) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040935598) (lf 1071941932995690510) (lf 16040935598) (lf 16040935598))) (node (node (lf 86321931657349) (lf 11275624520) (lf 1071946878650023972) (lf 86321931657349)) (node (lf 105015777091751) (lf 123155503644744) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 864786793483468846) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7047159865) (lf 936839992360697894) (lf 7047159865) (lf 7047159865))) (node (node (lf 1269899) (lf 117653516173379) (lf 129749620391984) (lf 1269899)) (node (lf 4094009373) (lf 10469572636) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 116560447045686) (lf 16980353237) (lf 16980353237)) (node (lf 3359007) (lf 135250333057092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 172037) (lf 3490127) (lf 8707800028486463782924) (lf 172037)) (node (lf 127555698237604) (lf 1135006071808557108) (lf 1098997064119550020) (lf 127555698237604)) (node (lf 57730333810761) (lf 9298167906335885885470) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 9298167937122211463254) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523460) (lf 10939924552) (lf 8560226080294565445652) (lf 774704907479523460)) (node (lf 16308936883) (lf 105564391800896) (lf 9076861052532334362712) (lf 16308936883)) (node (lf 1744981) (lf 819749695282135084) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 738675561106538518) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 1135001672419401772) (lf 8707800041680603316260) (lf 1237015)) (node (lf 4362543157) (lf 117657945636950) (lf 4362543157) (lf 4362543157)) (node (lf 6510288969) (lf 117659421818926) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050138345532) (lf 10402431024) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 86441664369572064459407374) (lf 15033172035) (lf 1107999865461932080) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 117658213859356) (lf 4362592287) (lf 4362592287)) (node (lf 6510288977) (lf 105560633081920) (lf 6510288977) (lf 6510288977)) (node (lf 3326247) (lf 1107994370387132486) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3473755) (lf 8781388847497343172622) (lf 581639)) (node (lf 33538393350157) (lf 117657408553032) (lf 9002947965552190685254) (lf 33538393350157)) (node (lf 59929625468997) (lf 95668786544686) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 698140415009931276) (lf 7315742795) (lf 7315742795))) (node (node (lf 783713206245908618) (lf 105563317362752) (lf 1071939182068629526) (lf 783713206245908618)) (node (lf 101716973740197) (lf 95667712753710) (lf 9003083094431732973676) (lf 101716973740197)) (node (lf 134704470319253) (lf 11543314476) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329169461) (lf 1071941933532561430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118207768879239) (lf 13087703092) (lf 891803990382641190) (lf 118207768879239)) (node (lf 864792845361676440) (lf 774711505353801756) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 680011) (lf 1008905279020531764) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 134150821412912) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1351843) (lf 10201727054) (lf 1108016358136594480) (lf 1351843)) (node (lf 141300197728441) (lf 7822194193255813709854) (lf 141300197728441) (lf 141300197728441)) (node (lf 843843) (lf 123158187999296) (lf 843843) (lf 843843)) (node (lf 3375413) (lf 1044953871208480856) (lf 3375413) (lf 3375413)))) (node (node (node (lf 145140366753796) (lf 3211625) (lf 7969885230639977381902) (lf 145140366753796)) (node (lf 1433647) (lf 14362476630) (lf 1153051260267364422) (lf 1433647)) (node (lf 52232104501263) (lf 116559507521608) (lf 52232104501263) (lf 52232104501263)) (node (lf 110016382146554406048989228) (lf 1130538755796418572) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 1134992876326379548) (lf 9003074039953478221846) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 100065759264822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 9298167914032467279916) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805189939383) (lf 1130531060825522212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119307280507029) (lf 13086851144) (lf 8707836071577133973542) (lf 119307280507029)) (node (lf 2056383) (lf 810733699665920028) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 12080513076) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 108862053597252) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113757855906) (lf 86871082860574) (lf 1153035866164822072) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 810734801861902366) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 15033172040) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 1071986461069115419) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 7969669056758351577100) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1135001673762045996) (lf 1107994367903711300) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 86868935426078) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 123152819290190) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 8707601874500905631764) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 783713206781984798) (lf 9076870055333542608976) (lf 62126769446959)) (node (lf 1712272) (lf 16912810108) (lf 1712272) (lf 1712272)) (node (lf 62129856946257) (lf 140754333843470) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 810742495423397932) (lf 891802890871013412) (lf 117108257235077)) (node (lf 135801968418967) (lf 116558433779788) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 1008901980485648430) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693418338057388088) (lf 1130531060959739942) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 4093878285) (lf 639043) (lf 17180426288) (lf 4093878285)) (node (lf 12953559213) (lf 85769423781916) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 12214730806) (lf 6510338135) (lf 6510338135)) (node (lf 3178785) (lf 936857584546742342) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 9076770938758344933388) (lf 4630618117)) (node (lf 11745468587) (lf 100065222443062) (lf 1108013059601662020) (lf 11745468587)) (node (lf 99135754527527676485877828) (lf 138549069316126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 138552827412566) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961448981879698046982) (lf 9664315459) (lf 9003083046053221351444) (lf 9961448981879698046982)) (node (lf 1482805) (lf 11275534448) (lf 1153052360986968152) (lf 1482805)) (node (lf 64327403610181) (lf 864785691555921964) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 137998776008726) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 1008901980485607470) (lf 8707836070477622345764) (lf 47830836371463)) (node (lf 101717107974297) (lf 15033630816) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622493337) (lf 138550143057966) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304224653533) (lf 114359611818032) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 16912449603) (lf 1071975465952673840) (lf 999903581552459926)) (node (lf 12953575607) (lf 10469900316) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 963875879145553984) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 140754334302278) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 8707610878401625505806) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 116557896908876) (lf 8707836089169320017990) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 98967321378868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 828747552983023628) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 10201169987) (lf 1044917583901917206) (lf 9731948684)) (node (lf 134702322573461) (lf 95667713081390) (lf 1153055660864077932) (lf 134702322573461)) (node (lf 1098999269854716114) (lf 1135001672419475500) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139104664330421) (lf 1130494776941264932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782145171) (lf 12214362166) (lf 1071947978161815590) (lf 118209782145171)) (node (lf 516139) (lf 954855490448949276) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 98963563315252) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 17181138992) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 1245328) (lf 891813885987291192) (lf 1351717)) (node (lf 140750441922748) (lf 94568603549726) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 5235114056) (lf 1990885) (lf 1990885)) (node (lf 3522869) (lf 1130534362850115672) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3244397) (lf 8781587005880947834894) (lf 1138699)) (node (lf 61026184060943) (lf 1179760) (lf 9076897071433748742214) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 1376328) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598572) (lf 85221681004558) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46731190509587) (lf 878296495940796446) (lf 1153055655092715542) (lf 46731190509587)) (node (lf 31339772796951) (lf 100065759592502) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 138550008840236) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 1130534359360454692) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118757524684948) (lf 1335368) (lf 9076861025044543668262) (lf 118757524684948)) (node (lf 1400987) (lf 864776895194464284) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 864791189248278582) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 138002668585028) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1008893187614048286) (lf 9076770962947600744504) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 100066161770526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 123151745400908) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 1108015258624950299) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1071933684510490636) (lf 1204359)) (node (lf 101716168335525) (lf 95667175931950) (lf 1062963868517138500) (lf 101716168335525)) (node (lf 57730333745223) (lf 954849989938020382) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 16912449614) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720901) (lf 3441021) (lf 1071938082557001748) (lf 86321394720901)) (node (lf 1369155863667154990) (lf 86871619764254) (lf 1153056758496673872) (lf 1369155863667154990)) (node (lf 5839167571) (lf 783720900679024684) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 137998641790996) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136348821) (lf 107213927022636) (lf 140748494766116) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 1245260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 963865983540903982) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007731) (lf 1130534359494672422) (lf 1007731) (lf 1007731))) (node (node (lf 121506572181645) (lf 1135023662652096579) (lf 1071965570347876400) (lf 121506572181645)) (node (lf 12685058205) (lf 85769423798300) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 963875879145504832) (lf 6376054815) (lf 6376054815)) (node (lf 3227941) (lf 1044943975603830854) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 1153055654421626892) (lf 10000375941)) (node (lf 15772016811) (lf 105562780581952) (lf 140753326932036) (lf 15772016811)) (node (lf 5167996939) (lf 94569274900524) (lf 5167996939) (lf 5167996939)) (node (lf 15638249700) (lf 16912449648) (lf 15638249700) (lf 15638249700))) (node (node (lf 96216999387275) (lf 9664593987) (lf 7674584207470803320854) (lf 96216999387275)) (node (lf 64325255864357) (lf 864785696656195628) (lf 8781713156148537688168) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 864785693971841068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 891797948437413910) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044238822162438) (lf 864790088998453300) (lf 1153040262869221412) (lf 10256777044238822162438)) (node (lf 106115288703145) (lf 6420178592157042720796) (lf 106115288703145) (lf 106115288703145)) (node (lf 123159866687640) (lf 864790089602433076) (lf 123159866687640) (lf 123159866687640)) (node (lf 9445872513899808129212) (lf 127553751547952) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6509813789) (lf 11275534480) (lf 1062977062656868400) (lf 6509813789)) (node (lf 12819292319) (lf 864783498035593246) (lf 12819292319) (lf 12819292319)) (node (lf 141302345441489) (lf 7896161332227578953792) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408175) (lf 1062963871671484496) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 972855590743572494) (lf 11208351879)) (node (lf 103915460010125) (lf 116557896908878) (lf 1153040265150922822) (lf 103915460010125)) (node (lf 61028331806795) (lf 100066833006646) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722712141) (lf 1044920335097200652) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13959831692) (lf 878296495806578716) (lf 1153030366324899862) (lf 13959831692)) (node (lf 101716973625493) (lf 98966247637044) (lf 1153056760912593012) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 7896161321232462676012) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1103514964915290292) (lf 90170355908644) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145159) (lf 1008911876090257472) (lf 8560181054193896308774) (lf 118209782145159)) (node (lf 1564861) (lf 774704902915325980) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 8265096207105371308084) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 1130522266074546232) (lf 3482023) (lf 3482023))) (node (node (lf 10773348927598900822020) (lf 85771571281948) (lf 140749836943416) (lf 10773348927598900822020)) (node (lf 581699) (lf 7822203200455068467230) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 7516831816) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 1130533264412213352) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476770955) (lf 3408241) (lf 8781623034677966864398) (lf 11476770955)) (node (lf 131403384971407) (lf 774704908015599644) (lf 8781623070961850581072) (lf 131403384971407)) (node (lf 53331750412365) (lf 11275206734) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554371768492) (lf 78073580519438) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10182836931262867980292) (lf 86866653634590) (lf 8707610890496253411364) (lf 10182836931262867980292)) (node (lf 65424767508503) (lf 105563317436480) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 819750794793762862) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913369) (lf 140754334023716) (lf 7986913369) (lf 7986913369))) (node (node (lf 118759605084308) (lf 116553870311491) (lf 1153056755678101542) (lf 118759605084308)) (node (lf 1548349) (lf 7896071240443822080028) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 1008906378532159542) (lf 8389369941) (lf 8389369941)) (node (lf 3195157) (lf 127553751547972) (lf 3195157) (lf 3195157))) (node (node (lf 10847144912192639614982) (lf 105564391735360) (lf 9003074058645175894072) (lf 10847144912192639614982)) (node (lf 47834058006599) (lf 864777997390446622) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 1135023662652096588) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 1099009161364930670) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3539277) (lf 7674737324360576057356) (lf 1597579)) (node (lf 101166412513444) (lf 864790094165835828) (lf 140751447654468) (lf 101166412513444)) (node (lf 5436416069) (lf 963857189192777758) (lf 5436416069) (lf 5436416069)) (node (lf 16577798375) (lf 123159530176596) (lf 16577798375) (lf 16577798375))) (node (node (lf 702640716170477700) (lf 3383707) (lf 1044916484390289428) (lf 702640716170477700)) (node (lf 3557187603) (lf 1008893188150919198) (lf 9076843038133824847960) (lf 3557187603)) (node (lf 14295916691) (lf 810742498443296812) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 1044920335634071572) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957885309074) (lf 954857684640227372) (lf 8781541981979301953572) (lf 7822230220957885309074)) (node (lf 1515577) (lf 963886878691082324) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 116559910174766) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 140748629696550) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873420) (lf 14362001475) (lf 1044949469739221040) (lf 990895282651873420)) (node (lf 16980091037) (lf 9298113862040845713436) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 12885491776) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 1130533262130511942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3490135) (lf 6125057700878335901710) (lf 1105927)) (node (lf 26941055131661) (lf 1135012668878323776) (lf 7969930297422576746566) (lf 26941055131661)) (node (lf 59928551710789) (lf 1135001675372658732) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638249640) (lf 130852286586990) (lf 15638249640) (lf 15638249640))) (node (node (lf 96217938911371) (lf 1597584) (lf 7969741119849947774998) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 94568201453612) (lf 1153052362060709992) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 954857684640268332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566549) (lf 1044920335768289302) (lf 8389566549) (lf 8389566549))) (node (node (lf 87421443301511) (lf 1008905279020490804) (lf 91264028901414) (lf 87421443301511)) (node (lf 864792845495992488) (lf 7895918118056491204636) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761931) (lf 9298023803242437673012) (lf 761931) (lf 761931)) (node (lf 17249042624) (lf 130852286480432) (lf 17249042624) (lf 17249042624))) (node (node (lf 158336117096476) (lf 100065759854646) (lf 1099008059235991600) (lf 158336117096476)) (node (lf 4362575921) (lf 11275583518) (lf 4362575921) (lf 4362575921)) (node (lf 1153045214564909264) (lf 963875880890449984) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 1130537660848177232) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 936826793187901454) (lf 13356032135)) (node (lf 1062952877763674276) (lf 1179726) (lf 1153049061244076102) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 1008911880922333248) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930605) (lf 1098955282677194764) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 85767007789084) (lf 8707836062781040951318) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 98966247964724) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 963864885774172204) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 936838887815544859) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7969930279830390702118) (lf 7896026202252887867526)) (node (lf 2056381) (lf 7895990175650529263644) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 117659824472116) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 1071957876786708536) (lf 3211529) (lf 3211529))) (node (node (lf 125905692598437) (lf 774706006990356510) (lf 9076689898154307928120) (lf 125905692598437)) (node (lf 1663171) (lf 95668115193886) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 14227767368) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 1108013062084804712) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7453250302387237781643) (lf 3252619) (lf 9003074035555431710734) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 85772108136476) (lf 8781695128555888640080) (lf 855780147877691534)) (node (lf 62128917192783) (lf 14228455508) (lf 62128917192783) (lf 62128917192783)) (node (lf 61029808201775) (lf 936833944174329870) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 99516071190675) (lf 1134993975838007326) (lf 891802890870849572) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 105563317731392) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 864786790799114286) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 91269867536422) (lf 7986683961) (lf 7986683961))) (node (node (lf 221195) (lf 13087146060) (lf 108856349327408) (lf 221195)) (node (lf 8389140541) (lf 954848888547246108) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 1135007169977614390) (lf 8389369885) (lf 8389369885)) (node (lf 3391773) (lf 138004547862596) (lf 3391773) (lf 3391773))) (node (node (lf 127005338443943) (lf 1376400) (lf 1153055657374416952) (lf 127005338443943)) (node (lf 127008023044231) (lf 86868935376926) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 1135030259721961548) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 1130538762373087342) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p33629 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c12a20c61709ca0ff218dc84d0ec90c6618c8361063550fe02481a5026950f62fe863ca86f0714a1b477590fe1dd20adc00b02b550ee0e281f528734f8c03454378c22013c0fb440187ba1002174c05908090b96174835905c950d62c0859b0b7120e602f8838a867050c2cf850aa863042c2c484d28db313dc200416186fe0de41bd8ca082bb058400b815c8dab037408d46778db2173c36a46738cee1734339542f91321ebe43d87aea85b1b043628dbaa8571cfc2df5429913a4c3c3d9c7f70f65509e1158274912709d444988950f6d50963258682a8471ab436941b186ba0d5c2ce81b0a843160c39f541f876a0c4aa0ec0dd02b5506e2e585cd0d05506640b88951045505e3f4886a83ab070c016824b03a95056356933ca8270374090541180ea0282a06c7190e811bc635686d68ddb1bb42eb86f0a33f46848d1868d233d4c760c1931d0ad10416082940c842b072431682148b830ec49b545bf8b8215342df47e786aa1fdc3f347d5910e1f52a07c6e315e550362c492daa817172c34154098dd61ba41888508a80f0c34284419f8302067aa02c59d0b71500e03a809ea803061c0c0809ea7934f248cf53ff839608c401053fd900601aa9eac04727a94fee30e868085eb0bd40fb53f987620f229fbc2670d09006600c85e4a7eb186c1fd53f38c521a121fdc3d707f547be9f987030e0247ba9f9d1fd0e0e4ac29f8c6270d014fbe1eb805307f94fb61518374a3d31be437b91e8a7d70d741b7825ca7d3072431485e4a2af01140239156a7cf071417e806327cb07dc9f1c6870eb94f8607284ef09494f7e20a93d0a7bb18a43404a6384ce0322512ca63144e1afc5124a638d821b14531479580ce1e549edc88f0ebd1f0e43f87c2a7b318d40fa868710c94f5e44687bea7a34f1c9e88066a7ab0f5c1fd93d380ce200e40193d1911a1d729e7c22f04fd4f3625b93cb912e20c64438830a5db1c5497653c9a34a1bd48d346b38bca1c6c3598568a78f0f5c0e2879f100607dc37183fca78b187431c53c3874a0f0a442c8970e161d563aa8884a78315c439043ef87aa0fba9dfc793277b223440153bb83860752391c7150e454ee64da81b513814ede13f86848e431c5439053b58e2a0e1439153b38c3a18da9d6c71b27594ec61ea85ed083a0fba9d7c7710f2d4eb63578568a7571b3c39a53a9835e0ee406440a7886615bc22640a38146003405352f7876e4bda9d3c3890cca1c9a22ac85710b21fca0d7c183035d113e227853f08a90f4e2b685210b5104962bd865d25d9047e08f800f02490f461e9835707a11d3e004874f0e994e96328843aa74701741ee85050c56102231dc5ff043218ea9d0c1c90612086c109539f8bde07529cec3dd27154e6e27b840685570aac1ba539987ba1884203539781ba057a3edc8730fb5100e1ee8402a72b08bc12e5393911e1dda745ce8b1d0e15a23ffc84d0ffd4e464478794a71f1ab4377440389f2100a9c6c62127094e2e27c8406a713037c1ba479d80760b7409047538ea61e7203fc18700fd4e1e1ee8402a70b0f7420253838c4e4e063178280a6eb0f749ba537f83ba00829bec01d02c54dee23687570f194de63258680a6ef4d7444853758c5e10129b9c1c90429056606e81588f0716143c1537187360672410c821113e213a08ac115020a00829b7c101021e00829b6c5dd0da54dae1178284833b16240ce536987ba10229b3c3dd26cb18bc2045363839218bc10a536187220f3a9afc7fd0ee321fc3b8535583024d529aec89f10411de6439877890df21fc43747cf8d5a1b423adc75b0f9d1cde38c8736a6b7223c3fd48398c5e084a412c89f10711d5e3ab88248f5722543d55359a5d621429abc839113e224241fc83f10b21f5a9a6c18126994d561c8819ea6a71ffc426879aa6a30e3c99747818f96221c3c0534d8b164d329a7c7fb111e219a061c183030e030a9a6c39f033d4d2e36083850e494d26325866ea68f08bc14053458c3e18da9a1c5fd0da6175c31b46418b961baa31fc63f0b9619029a0c5d70bba1a0299fc5cb0b9a1a0299ec6250dd521e63ab8878a61b0e1c986533b844231ba99cc38f07914c961c19324a66f0e3c99ac33d07914cce19c92e2a663072c0e68374a65f08bc131532d829205ba995c3271a991fe63cf888d0ff14ca61ad8280a5f71c5497d532782de0b240ba53258e2a15fc3608724a6470e8c97f477f912a1dfa990d30507854c7e0ed839504b94c7607281aea6371fb43e4c8950f914c661ef83e10ad14c5e28c849709754c5624b84eaa627017420253118522197c983530f8cbe0942986c57f0cbe1c9a985c2a3261308bc1ca8374a60f1c5419386c107861c8c982d2eb0fd94c0e1cb810925b54c061ca8262a5ff0a7418052fd866a05d297dc57f0e494be60888176a5ef060c0a081ae90bb17f431b46898f261a1e446879e81931a1c2ea8688818f031c00a80c88feb1d6c3fa47bd8eb61ef23a5c74b10ba172297ac14502e91ee643d87b88f6b227c3da52f381ba0082978c18303614bbe24d84d2a5db1a8c393887725d722544494787913e1e1a974c35906294b9e29f846ea5cb0cdc971c38d07914b861ca825ea5bf1724432888d10b94b761a782508f070e6c0cf47598eb21e0a0cec1810216067296dc18103391a96147867b0d494b66329836f0ad1) (ReplayFast.packedGroup 6 0x448c845802700ca1d9c3f4880b28c21dd24f3d11913ba43cc15c803f28ce01a485b861b07ae1d9c3b287e9109a202c3d2944107fa44b426d861f13ce191c17586ef0b9e18f24f3d0b707ae1d9c3f4880b288244b430d83fd09b60cd437649dd8572232610d863e89e744b418586ec8573446427982b9224651c488642b9807e2774a33910d007e42dc4f390f3221a42dca3383d7007e002c00b805720860694032875f0ec20ae4447887f0ff61e44464811d031206f41e0910093ef17ec03548c9a92a51ea3a6c61308d20fea15cc3d7007e1d7c3b3875d111e1fa4446874d10161deca20912d2116036c02b90430c4600fc46482b9001250f4356820103fa1bbc56384db015604d2279d119007e13cc4eec05b00aa43cc821861b28ce50ec1359100900f42dc82181a51dc2440406a83c113ba27dc1d981aa89e7443488c880709e5279e03493e3296513ce85b803f13ce43cc31184f3224618f42fe9111291644aa279c03f216e279c879862307ae519c03287670fd2202ca20912d0c7a173c27949e78c364f92279d0b71dc2015c82181a50dd213cc0d68bb8900f05d401f910d216e519c0348765109a1e94a5990f300ae410c1eb87670fd2202ca20912d1dc2201c06a84f3034a06b44f354b385e6191a403c2010dd9136635686ea89ab072441c42e589aa153c26c42b9a116443489582e505722b5a3bac6ed225902c60588775100d52c62c4819aa95f187c31c54ad86d209fa14bc1f5052e4f5e9eb879ea95718f42e786e8a9530ebc18983590791529e446877aa92b1334a4a9110a94b0b6c26686d685930b4c164837480db071403646678c8a199aa51c0db026d5286310939ca93f17642ed8020a93b099c062549b87ae0bf4a20864728af515c40453d189fa15a29cdc3dd0c3e4e6a17ad12527a20bd2a4cc6230c79525e0a48174a92b17d4895480390060002a49c04728c152463588374a7a3179c9e8948d8c4218da9e8c5c32232011c9e8948ca91f4de4894548d8bce18da9e8c6230c3e43cc896946727a1522e021948a90bf223c42f85c884270724109548b8056143ca44d3db00c9190e00e80a485eb44949c6864280db186417a406b8c9619c2000c06b000201b2a43c30b042552161ea802b07e1520e26d84df216e51960b293968c874494a328642a903020406b5465a8ca4462a3cc79f111a1d74a34546d8c46086c31c5465808e0f5ca3380670ebe1d9c3b2875d111e1fa4426888d10be202c3d2946f21e6071430d93f50c8e07d49e382eb225a187ca3686a90b9219f4a329128a89f513c33654778bf618daa37c5fb28f9518e356872b0da1190e892938d0c851bc61ea802b07e2143c25886f122560b6c84553dba7b61feaa2ec19502453b7e015850e8de300ac1f8850f094e44ac2fe86f08fbb0f7426d84068dcb071430c82fd03ed190e893912522320f5c023946328ce019c3b387650fd2213440587a50c860bac32390f30dca44341858309225a510485b46e5a24a011ca3380670eca21343d2864305d6191c87986230dca184c89480c903f64cfc31c46e5808e4494a3380670ece1fa440583d70dca42dca208765109a1e9432182eb0c8e43cc3ee875f111e1fec1fe84db225a449431182eb07ae440476f912b27431ab43744edf9dbe0f041944edf8d8a51e2372c04728ce019c3b2884d0f4a190c175864721e651dc89686f92901191e0e2861b03ed190e023946700ce1d9c3f4880b07ae190c85b9441225a51bc879861b28b9190e3ae888d0dca44340b486470c8643cc324c6232741191e3b2884d0f4a1d9c3f4880b0ebe223c3a6885f07ae3b7c30f947709f643cc377815f038a186c9fa86a9003a03642e483fd03ea440400486450c8e19242ca826704d6410c23780c51046035c44a80810ed31da403946e58dca44b430b93c70df243cca40d12b28ff17f4a3ec6230c6d51ee253947987e24442a37c62328de51e43099341225151e61eb945da8ba0ff2a3bc3110dcb13ec3764643a25a186c0e283d70ebe1d9c3b2888f0fd2213442f880b0f4a0ff40fb81f50dca099c2e486430c8a44a4a3ac61d0d1551a60339467805644429f2c1c505e64f940355463a232011c893912328e24434a3190f30392188c10d82130616519aa31d1232232011c1eb861b28d24ff4a38910d061a187c023946300d551ce13581f4a8e3011c1eb86ff0e0a01ac896912b0ece1d9430f85fd0d5a1fa4426880b0f4a51b4879946f062242dc26f83fd0c2644a431c81fb019151be1eb86ef267a136c894861307f951b61eb81c50c3607dc1fe82eb09b61bba9fed0b709be4ff41fe546b84ce032aa31c61b038a0f5c3af87670eca223c3f4884d10be202c3d283fd03ea136c1339462a8d34464891804728cf44b49fe9460a8cb186c0e283d7267a1bb42ee84db0d060ff4133880928ae07d2a31c6ef0bba1aa434285c90c8a44a2a30c3d70c2e13741fe545fa25a517626d86eca8b74d6c4025459899a0b6c0905457909a1e92a2ac1c50c3610641eb904300d61d9c3b287e9109a202c3d283fb07fa07d423484dd04ce44a489686250de613d62ee868a89df13d42778568a8a74ef4432545184da07d2a27c5dd0da1143e1ea85f5095e0fc2286c50d0aae143aa26c05f26e9512e29594498936142aa23c4b107e151160209042a8870bf4a1b4b0589be)) (q (ReplayFast.packedGroup 6 0x422e42c87e4811708ec0455043855e04823d3c7e90f4d3b861818374811b062c0464c698c4a1ba2582c1c504da1a549ec4ae780fa03124dbd4530c69083e0e4830b0c5a083a279c1c909e51b6631586d8920f2144417c895105d20e61ea85ed288d201e1eb8ae68f3f4eb42b480e509491dde02f93668ecb03842b444f589ea1ba2282c1c504e207d21f8c3d507e107de0e281f6880b1894a1240f981f2440215cc60128c503e607c8405120e1e7c3b290b70572136c3bb91190a0a31a23b2c2b909b61ddc88c883921e64f1c2168001057218440e28765109a1e94a1b81f528860bac136912d22521c04a0a912a8f3f241c07c8405057218c411082b918d2136c3bb91190f3e18bc15c870109b244aa3cfcee105711dde15c842d07ae183c0239312880b03e43bb8907160a10123bac1c9136d10169e382b9085a20e4879840508131dd43cf4405857218441ee8405100e102241cc2b9039220e4770c30b18d31bec8964b058eee0f7415c86310442017c9b2486b804e01a23bbc2b901f210b431891190c1e011c483877721e608840e28c6909be137485b912d061a2c14845802700d21d9c3b287e9109a21ac3d281f504da44a43128ee0960b0ae42168c6909ba44b426f90b7061a1ddc879804729060154a2a4777808e0ae4307842d160a422c01380690eee1d9ca3087e9225a21ac8934b05857210b48218b05216e016c1849396a087011c15c860f07ae10b40b293fc95cf137c1fe4907857203e4383910c900f18bc31390f322521dee0e2945081f30ae407c84252221101615c805f00b243cc461904281f3101489180f90572201c8458027224a44349e38ae709b613dc27c912d216e036c03487650eba213444689070f4a1deca21813721e60bac41c4ae7a24603e4202880721164494573910ca78f01149e381c921e52b9e89180f91552101489180f9057205a485b804300021d9442687a515ce44b4a2189f921e60354317938e95cf18ac57390f303920c2c41c5125a2460ae49f29125216e0004a33912d0c56517c9c79444a8cf1bf415c545f8c562b9c87981c9062220e2892c2b9224a009c021806907ba18ac57390f300be1022573c2b90c221d9442687a5271e2b9a9e3c045008643cc85b89b7861220e2403d123100e44340b580f91551230e30889e6900f101489182b927ca4f1c20283dd224603e4403805d01ba507446189b701ae035405a80370041505e03c8568900f101489180f905721bf4896862b271e201a9e3c405224603e415c8167216e201c9e3938f27cb13dc89253c78086182431793e521e54e3e02c9368a71717b430586950c691016202912295cf279c8214405a232011c15c841b0c1e0f5c9c5840521e6446402382b9083651a402382b90836183c3b2875d109a22343d293c70c8e44b417586ec880b0ae488c860f07ae106c023938b080913ce3169486880b2b9c886911909e6101485b44f395ce443488c80470572106c1eb8777288213ca573d119008e0ae420d860f07ae2b9c9c5c4db26271ddc1fe51278c5a0c2c770cee1271e18d42f5912aa24b1bf48964ee185721a6c34a948f224d2b9e15c87030dfa44ac89686ad0a6f18b437440f9857218c411080f9216e016c29b83dd0c5e4e2a29bc2b90c62089c07c90b704424464202c0470572106c30783d7061205a402d877715ce0ff426d86e3080a14dc29a815f225a1604072862d271e135a698c64b0e5619b23bec767282e18d207cc2b90c62089c11080f905d61df47704873a82e1d9a3bec04305720f5c307841b0eee5104a2f83fc880b05ac20285348eef0ae420d8802880f1a6c31a44058572106c1eb84a7292a4444015948907e103e602191252116009c06d80f922320f7402f862f080e136c09b877d10e61d8c03140f9a24a422c06d802700860ae41eb860f08361014034833b067a0cd43af87670eba35ac698888f0fd222343bb880b0ef651041fe8133225a136c0da862d271e03e4362912aa24b05ac2028ee1a89a4462202c04305720f5c20d8ae7061644b4401944085734494770862107ba4c4ca33840505720bf489694792246108c88853d18a064f42a50c05d2941519e88091110056101402281c51dc2519c02c904304d607cca45c79f111a51ee3ae8062898b13142b454678572449488884232246101402281c51dc24e6c896861928ce07da989d313216d519ea33879f111a1d74202804500c551e6a3c9124880b4494770862107ba101487954799dc218841ee86d8a8e71884a38c3dd080b017c202486d911e21b2770cee122311dce44687728ccf09242f884490ccd3b8615c841122212b1e9eb82948ff700740654297838a0a5a3efc00702651bc644f87df06a90bd63be88730ec50ae689282f505722b1c02c904300ba42dc02f90f3007e006c8808ee122462a5400082fd0ebe1d94896888f109a1fec3d289e70b861bc48884ee1a2021884a348765109a1e944f386190db244b2563c05d00be00fc02c904321e6443485b82f322022a560e2826b00024f8c0f949dd896200cc07d42b9a24a0bd44ee90f32232186c15c910100aa410c01f947913cf0714a394775911a1d7400042b9a8ce00fc03487670eca1fa4426880b0f4a00fc85b911907ae2774879861b07fa018415c86470262270c05c8a948573446415c803f13ce05a40a3814502ca) (ReplayFast.packedGroup 6 0x20ec2735471816618a4a3894f7246953ee2db848aa9ef53dc953860f083642040208fef1fe200ac03393d50ebe1d7422d846308ce4d6c9de928907fa530c04092d129f316dc0678490a9ef183c20d9081008200043af875d26b64ef41fe9235005617b428c83f0a9eb17bca5f54f3875e4ccaa43d36909f2521aa78c60f083600a42f794e8847308e41ba5471a8e24992a77c02b00d153b60598707254e1a1426694eb8bba173436b463b8bde182c34a87df297d13c6012804100cd02ce31d84f1063621a40594775842e1dd2278c4f100014b260128066816713c496480b32576182c4db54e98efa019a278c0b329d24aea276c4f109da15a2a74c42524691de63bc81d6a9cf18d4a72c86929bb0c6c000463b81664aec31d92c8a98717b4a3d49b7a74a48d231dc69523811196a6f806688c3182c3498459136d02ce0599265298648d496480b324ca184c02391c11fde3fc401593d500ce118423284590ebe1d749ad93910d0e4ef432483fd22de18ec89c85f9297e51ee1f883ef0aea125ca39c4510fbb206c3f2477b8fba04da324c6150ef502cea6691c12592420413794dd23f251ec343877329b245bc32490e9016611a4a39547ba9ba47e4a72804128f553960118029004e44e485594e3843a17fca70c2d703d55376a6e94df805648d2a39d47324c953768e092c90082018c3af875d27221a1ca6c916f0c4618ec89c94db90ba534c96654d98c2a21eaa69c2b729a5535ea619264a9ab01749c654c98c2a0094a6454d38bee075a9d8c5f927615346309802508b24f52a67c2a3062d533631082e88ef31de407d54cb8c2a0114a64c2712875531e9f181f4a98b18bc10854c3882248d2a60c69f082618d24dbc9b707f54d3e1f7934f0c690a661e08298a97f00b412193baa97b013c17981f6a97720c442054b98c0a07aaa5bc623287952d62a6850aa5df044497754b3827a03a23efd39110ce18d2024c0490ee6529c3ef80aea9631344a4ec5570b710a5e025826b0c220a5aa4dc5f927764d4c1f854958d3e4a22a49c38f07921e661b182628ef31de43cc548f8e064b32a43c707254d520e34f91c0a08700d41f881d7094e410aa3cc75f0eba4e4434381d7277607d40fb8381056608ac1d4876b28d31f4c18052d98c36014c136845925b151160199444a8cf186c0298687293a07d257ec27b0c524dca265c27b15f9131626584c4a8c7036c099480780a2201aa2fc3330791516612a80778c9e01da058c3af07950136026874d04de02c2a2bc2a305bd515611b85e4a8a71754336407780ee08e2059c049016551461d983cea6bf17c4038802f0492023c9af83eea88f18740c840b3834a02caa22c4b107d906462fd8638831f063c0c88848a883160c399543786b6067aa1ac58109a15056095874ea72f00bc9cb54098bea0fc29fec5ed11294fd61ab831ca7cf0e4496d53e5876606aa9f0c2a501d14e8630f93a0a7bf170c1f753d98b3a06b29e3cedb1dba15a29d8c44307dd4eae6358c65090a31b2892c07922494e9e30881f4a74b17b431a539fa8ae191a9cbc44327614b6696c9126a6cb02440105363a67e4eca9a5d34118d14ce62ce92f0a6474cfc31b530f8c3a4de2986c58503354b6640587a703e92bf63148210950b2bf454f81b5150947a630c93de8f3f4c643cf4b058c5a5022461c04327cd227e022943a824b1c5409248958c222c12203c5e9080d13d631284f4911f1c7496c488d87124c3a443c16b28b121fe02088c28ccf1a44333487b808a279a431c053293521861eb944090b31bd48f4485783864e7a426c715274d212e38c93aa814f11dc05347298e2a1ca20ecc1c303b1075e0e181d6832705ec0c943eb87aa0faa1f6c3d507d90fce1ea83f2908f0c8499141a782fa069a0fcc1c503f107ce0e281f287fb0f5c1fe41f5838a07d2422c71526191fde38a934a8e4b1c5439247278e2a1c9a039c7f700e51f663fb87d88f0b1fdc3c2474990b21d2241ac85910ad209e42c8834903b216441347e990b220723b3c7e90ecd1d46426875090132134404481b90f6206a409c87b1025204644388108f97221c3e547e1912a1f823b5c8950ed51da644a8768902f225440b47e3913e1f8a3e8c89f0fa120ae43f882a8f2321fc3c8476f911e1dba004c88d0011172643185c8908721842e4454b9096152a420c8450a951f96423854a8fc721042a547e19086152a1aac7e506a91db63f183548ed71f841aa40738eda01ca3a4c76b00e500263a480088ea31d4400453138c36014c22d83faa6170604a5852fb8c4e10023a6c04d0e9944b629494348c8f014c323512b8832524a174c3dd05d107562f981d4a2530f849f0512780a64fd2892c3df2749448e1d8933888070174201511980ba4e7231dc6230c751e0e0c0878281d3061407446b98e361ae211cc1cb047108460e4821088770f7c21d4199830206620cdc181033506860c081a083db071c0f641eb838e07aa0f3c1c703cd07a60e381e8841b072410646538e3a194a39ac7190e691cce38c8732855b073415644a587c212920f2c1c703c906b60c181ac8367060c0d941ab830606aa39cc7190e7144461c592fa8c93016c324510d80be4d8a845c49b0a0d099609c802084c309841ad82649093152c1aa908b109120e62108838a203189c9c250f38c9619b285bc3b52615))) (q (q (ReplayFast.packedGroup 6 0x16642198e370e2a15ec3fb889111321f8c40d8495089a1144267866519860f8c66c44658cca15ec426889910361144225808907c62e7221cc3310c7d0efe2c2935486ab334c6f88089172d0ca62c2819e85f301749c34197875e0ccc1e6418f8086011402390ba81b317e4a5f40b38a9e131c3cf4073806e048c0c081970ad1001e059800710d64994039889f29be036430e80690eba1a1c0c786850b9a18da116c5ff276506f602a92f2831f036400380b304ce09ec8b7818d8c3607d2099c7e3105a12fa07bc795297d03660598007008e21ac932407381664aec840913900e600fc0218045008e43a48b792650eea18a4a4391f88117037c156407380e6410c9324073a9be4aec20d860f07ae420489c8465000e02cc033875f0eba1d8434393bd294e1f0c1fe808b024e201c9538073274e45bc02b827b042e03ec8e091f905d61c0c966860501b205b401d82dd078207b411d829281b3001c0c681a328c604cc85580d901ed063646280cb151e01bca0a40fb80ae2bf207bc4cd0f3901ce133908122724aec20d80670eba4ef4307808b100e4a9c3b187db0ec21e44a538465000e02cc039916f00ae2bf410b82eb238247e438183c1259a0ca430282af25a203dc0d180cb018e003403a807b01ae07b413185b70e5a0e3c3a340f7a8c604cc0de90ab01b2062401d84cd024501ce95d860f0836019c3ae93bd07fa022c271868707f6165418d88690ec21e441eb8007015202cc33c8fef1fe2071432383a905f204c40968009087208b48e08073031e26da039c43900e61d24414854b06aa11bc2d283bf0381022e00392bb0c1e106c033875d277a0ff426d90e90d0e022c8b7864705d64e9c13387fb034601543af93930ec21e4418d8869119a47e4a3290ab2382502407b815f02d248d441c92a681ef40cc34393a704d243a4307841b277a0ff426d864705d6001c02a91f928ca42ac1d481c507f60f5c0548fef003a0364a338009087201cc3a480cd106e1f5c94483010d3e530414e93a50bd603dc07d818d0a32125c25b5409831626da3fdc0550ff6058a4dbd2bb0836183c0de828f136d2336232831f0449022e0038055210244e495d841b00ce1d8c3ed87610f221d7c3b7846501662bf413d8217238247e4a0490ab011600740a580ca8117420489c92bb08361c0c966860505d6001c02a81c707820ca4157808b206600e403a80cb00420504466408b8782062c0de81a301960034037808b03d9502684091392576119410b91f90e064b34059800704f618a416e94eca103119400381cf2102015c1105081a576410c93290812066011c20d91c1278b00a43ca94f4a103410c9328047039e4aec2328007016601d48e0822104f60314066949529e1410e059862705d2001a552c2750f721db2232c4650c7e4aea232c465227217bc8218aa52511410e44f948318d92a9644f8465227200a4059800705f645bc02289f900ce03343af91c120664e44a5f489f800e02cca6b886b80b24402232c0b308ca21ac880926508362a92435c4650166227c88092649073009c43593db10712ee606b89fa913f02cc44f8aa5a57617fc9e24a95896a502244fc0b3000e0bec8b78045152a227c85594ff05ae4b342f59235005601a43af870126b64a9c1f8816b0d8a2a9244fc0b3000e0bec8b7861b113d2a56059800705f645bc30d91f9152a42ac44fc02714c6227a54ad4ff291d1196003805924ca542c95d841b01660bec8b7861b00aa43a402284650f4a191c000875d277a0ff409889f901722ee23f2d35b008a071401585ed0e9e0fc41f784390aea11bc265c7570fc9119618d846485f7015c2654007aa0e001c8408041246a00ac033875d0d0e5434a38916f05f644e401d94e32a290bee91a802b000e420402080670ebe4d6ca83950d208605ac953850f287e0594874831f272203aca38916f1fde3fc49dd81d70702470411e8a9505f20bec37887c70581410e0039081008248d401580670eba1a1ca38916f2a1e541c0039081008248d401580670ebe4e449ad950d28e245bc2e1861b0c22499495d94db22724704a5f9033006e410c00b938caa3b00dca2e812326624d92a8dc5dd0dad541e8fc80072102010491a802b00ce1d74343947122de4704135887f2a0e4aeaa8cc391079150fe0039081008248d401580670eba1a1ca38916f0b86543a003c0b3246a109495d861d0822499420084db08464a9ca5090e928e245bc84080412a321d743b994a7034a50fc00380af04d64702a8cd23500564204a8bc04100c5545695d887f2381544e02e850aaa2300e40f4550f93ce4702a86d50d2381541ea38916f21020104a8381f4aa1b42aca8691f928e245bc0139081008209aca87806325761d7434389e72a0f07cc30d82f32a0e4992a86d0ab2a1a4aeca8791c0907f20fc275550fa8e245bc01390810082522c43f550daa1a44e401390810082541496685fd276602caa86c21d2a1717fc9e280b2aa0f535487455058bee0aeca8254db8076538aa38d4712576536c46491f8a9b751c495d950722724204059862929b5410e2fc9042aa13167c9785507a8e24aeca8380b28d631ac415654db80520104031875f2722536aa83c5ff04324f12a2ec03728b901260d28048aa0b075ca81c79b2a030c6c03154ff8076181416e81eaa9fb2c6c23b8b2ca9ef) (ReplayFast.packedGroup 6 0x35de23c86a497030e6c5c04af582e22bd46cf839b1a592bd60b88af51aee48d2944c49f01d1499610380bb04fd48d60b88d9ea1031e1441b4d77970234b60da8b8698b71fd44454b818b0a231257acc5b15ea06e458347fb8ff62dbc0dc8b8098b7316c6bb833518d5316e0dc8d6b066a316a44fc09b0332098c12e8107251105c65268b0b24ca37b495d8de7246a0e3c6969123079234441b0836307420ebc6f58d7d02e231bc8b781db044e51fc10f41718afe0e2c6a69081053a1b041918891112e227c3c387cb1bbe0b0429780eb02e2376409392c78b3202b40d352bba4ca37b41c781b70ae22e1c0ce809b1bbe066407581091a9a0e143638725112e1f2c95d83c906c60ebc12e8d7d039e0a7416152bb863e0ccc160829d1af94a9e12e92898c0607aa932d2651bce06dc86e8b86a4cb1cec92ac3d1246b0cf463751f985821f2c44b8724a383076c8b7872b04bd45be0ed82e0a2730e3c7f750e98936142286ec09b269942ee362870aa157026c0cc4a499702026c524509d8b3614b42dd5081871615fc99287270cba350a83fc43308dd40c602b80208e93173c3a4502d8d7e1b046a2426984d20bfa811c89b1c2720d42d44d998aee1fda696cb8701360efa669c59d25ed1fee0db81b51b311f6e1c98fee8eeb0ee43ba43558c561002101c2031b1e0d541c787db0ff60f3c39d8e368ff71fec3ed847307420ec41d98e031c6e37ac70a8c2d1a5a10cc39d8cd29c0f4eb436b47fb8fb6160c71b47db86aa0e3c10187db0ad616d42c0858507a20f3c18f83630ff6359c5d78d8f1c460a7444fc3850d8e03cc16087cd0f961d6444b81930e52020432a82628ff71f6c2da902c8fb71c7c1aa838f040623143fd889f1c0e16dc2d78e131ace2ebc6c78c2d070a0a743fb83230d820ecc44b93390f9603343ed82c101d603cc1728e229c2705f444f87151ace380c5d78d8f1c2a0e1414e87f70866166419186c11122225c3f187cb092a0b0407580f309a2388a703c355071e080c2398fef28a20f3c1d08e031bd6363c70a8d2d185a10cc669c0ad19a6384c7164cd38b3204c41fb937b034d26de2ea8636913f15ec2bf8b8e900f4bac3fb47fba05a380c1aa838f118a11cc10185b7100e3854219857b175e388c6f583e30a4a1afc8888897113220c440d84c1089a03ac3fd48079c2a363c219857b071e231438a8baf02f6227c41d88070d76444444889b709a2125424d87e30b2a38b24dbc1111665201e6f584cf05ca125424d8111100e38b42ca83f70dc6139a44fc43325d6227c88885950d7638b424d84ce913f4bac2bd871502f644443f086bb092a133a396c08103250d5623989b7206216dc39d85b50ce638dc1aa8e0288cb15dc35f872486ab0e342bd8355206633b4426889910363854332857b08661cb21aac355033e4b6c0408109113e2afc2bd8665109a488c44c881b08a210cc6eb83e31c0d0d561aa843319da11946f5435599a6381c1aa86650712408a821c6bf222140ce08b92daa06326dc816c3d106720cdc5574bad8cca2eb2811c57b0d7e1ca444c881b08a2113c21983e31bad384e2cd85bb0a5a2cca4dbc2031b1e080c4db85830e760e4c39a87370c0219c42ee864d0baa1c6436b86eb087238546f58e2d08021b8c7095019906212da7f8c3f724d53fbe1d883ce9c270fdc7d38e130b5638ae28f92549c2716ec640c4c30ad126de4db8e0298db16149f349b79c6e38546768d67071219942bd843308e626dc36087291132206c396c72d08a12d462ab84ce95fb0a7437849b7871219942bd84730b0a0e440cf808108a2206c44c86c10e5110e62cd843890530e042ba80890f7b03cc0c94775817a4ce23b1c52f0b0216ea384c33d07a110e629485ba88631ef441442978e121d5444b4203840616dc3ba4203875e1e7c2398afd0e761d8c1e4838f0722380c10189b71661080e23983af0872080c57e873b0b6a16bc3b183c906ba0d7c1c78e03086219cc1de8e3719da19948f59299235a41d437e82972a0e459c1888174886310c45a88de91662147ca4b8e2a96a333b42bd8665109a2c245a84431886210cc2b48dd70a3e1494705849b1c0d2d462288081019d26de2bd8adf16362afc54387f7086619944db4b098fd2226a57ec3af079e0f441c7839306660cc458485bb0b02227c57e4b21a0e6069486e4b098b36201c57ec6731662380c954866518792a3e21d8568936f0224466c89910361142462c09b033d080e1d78203071e1d8c1e4489f9612149459048079612147c59347fb831642723edc79d04c6098403d82330c0a0dbc21d93ad0da51e7630086d30e93177433642038872033470187750b6a1cec2db83bf0f3e19cc3ce8331044a089c10182e90e9219dc30281ed0da600ec35784d08f3f0ebc19592e28f3b1dd439d8673077e2abc199817502922d446368c3d1916320404486650a3e40aa3bac3d10ec70ccc1988aae8a97133433b4439875e10e41e883c90b6e1cec2da863f06b60e341c783910a960334a668e03268619cc3a4c74919da02245c18bad16d2199436092a50832498a3a4c7491c6e19946618c9f0d8240b420c90228e934064815870520611cb60448bae8a974d0c33984732672033c0408e030b4a30b42a58d668b4b07ec13f454b8192152c6698d191c26199436091bf258e09bc83f454b82fa)) (q (ReplayFast.packedGroup 6 0x224444b87e3106212dc21e8dd4998b2d9c99547d59bb211cc60083a716ce05c46638d4d1bd61f546ea837b064e19841e18433260e1fb46f68817073e4d340ce80811bbe15d42284cbd8892475a656c10b09a112a625487e2994b17fc0f64b8582c205da5b7c327217505861bb8c0102c22dbc5b3c585260508f60848b5482c30ddc600817102c208f46638dd50cc237aa11ec23d1b3d2d561cf92da847b06d42c18d4d047a1f566f58291198d08f61bc83a7063e2e1c663839f269a067496d83c30102377c07587ed0d8a48d20b0c161066a31ba0b0c377180205c45aa823d0faa05841d38585063e2d9ca1584730ce637b45c28ca5193232ec65e829d0d8219742bd8433276a47e444c80eb1036066c0408450970b11cc148865f07861fb43f892eb10f21c8c353870123592d9e0b0831f0a5e14b40b486770ce62d9c6a58cc51af637846e98ddd026219848734b67874e2d9c6528c99197e330465d86c5026219748734b678522197c1e187ed25d640b439147d582e230041bb823d02c20e9c18f817d198635246f48d790e2a0a7482d8dd0847b2d546568d351ad60a741d58d9b1b3a197c38a83890b0a0c7c0be86c1276a224444b8899104a1bc43e5887926f608a4115823d058250ac67f80eb08e64b6c35183570cf20a1405487d51b2e166c39f85ba96ab367c0da83a702c22d545c18b6726222e128bcc59b0a5a16e282dc6c10cca519c9838891112e1bc43e5823c96df2dbc696c1b51b3d2dbe6968b6e9bbb1b043628ddc9a8f02b482d47c78fa21f1a6a2c5832a510dde1bb8dea9a1f02040cc4d0d87624cd21bbc3771499319e1c9873b032d2c1e2dd854f0a150dde5858c0102e20ddc663475980ae08321bbc37724a91cb6146822b0cc20224128437786ee31ba218cb07112d0dde218873b1bda197c1bb833d27f210c439d8ded1a2208ac14683890e5a1d644228175113216dc3d7948104a11d660938377067a0f241d0872d108a15fc44888990f0e206c63380a91a1a069a396c37708622e1c2c283bf25b603aca8a437788620d641ab837706b60e441c98c6f067a0f446f68b870cbe21142bf88911132226c3c3881b0eb2343c0ba816d0b6e03ac39680d69a1f049c63380a91a1a069c1d583ad1afa34440fd814905024d2c18a4d0d8b323762633c0d5019e11cc0408dd525e637625a5c673238510c6218839118ce0cf45a581b718d5319e1c98c578e7a0f42218ccc72a3e37542188c5718ce162c96d81091a99319e0ce8c67010237b41c4857b109a226444d87af106a51c468791791a8a54b46864d0f9a1e54b46a351798b261214a474c67833a06640cf81090ad6352c6a28d47071211942c984850a46408a62bc19d055e319c9a681990ce619dc0758c5722f2377468686c1051a46fa8bcc2af0cee19cc8bc4c67855e06740408c6701d64b6c2c586730cee45f48bcc6c522f145f615786771bba1b048bcc73d259d319e1c08c572a6251c43d888351bbe0a342ba86c527560cf41e88a430e7a319c1918d7c98cf45e4395917c98af4fe4521831f067a31ac633856f0d8a4eac62b8850a75731ac9d58593291d315e1c087c905820a7462b55319a1e34342c984850ade148c36285a910a2205c41784510a8e51faa97c109033110c65c381b71bcd09d60568275086211baa96c3b1266554ae39d87350e6e546e300951b0ce154a639d8736aa4f0ebc1e455258af61c9aa91c1fd040e0d0aa90ccc72a3f19846ea55158102331c6ea83890af61c9c44c87af28e2344463783b107920c7c19883371afa28ac6a65111910a4442a87c0ad0fa9543604094e28f531bc43d4824eaa171c546f655078d820b1221cc581087153fe22885450b5153b61a882bea9c703ac0cc54df83f60a02a6bc6250d0552562b6948f8a4616a2a43c6050c061ce2a41c0c9257d51fe29184baa8e308ac1468250a8cf19942bd8728a8c70e7c39b545f8af621323d6c39f03390d36362837b246a1fb41e1834f069a094416087cb0f5948d63d587c9246908f61a8823d057d4bd607584b8a5e710cc22852e38a6a166c2de523584a20d441604de58eb6222a583c8310975291e103941e82e305c46004a43875e517a515c6c125c5288619883c8911316a441a88888e1b076c15282de82e305c43868d9e914f026445349c383b60b7a453c09300411fee28c867723d91c3669687fb073629245c085851386229c4558a4325b64dc451092f301d629141bc85750d8a1c34515829d06422c1c1608127028e1f1c52387d10dc6211a386c7fb14922e044e18a210736161496d9371148a1b145218575114e22ac979837901d605146f285130a5a291c24b8327097620dc417875b11060b140e789f904020c6411186db0c621c326f2d2f51385376e9908724960f05d41bc85130a5a291c24b86c5064e12ec1608af58eb620da524c1b91bcd1fee0b8831f15ea48d40da81b928c61fec5248b0707364dc40cf934d0332376c2b58de501d604246a3829d0d8e47e2510c39b1702161496d81091441518e91a8a4d170234b2a1fcb0908955056219844aa8131614979537b8a2614b42978d971b2a165c09886e326294bce3c192db006e025407e8020a5c70a748fcc38523f11f561d5859702621b8c0d383010faa1e2a968c52d0b7d4b3602b828495eb2bd44e18a2b066a27e295dc48f0b71) (q (ReplayFast.packedGroup 6 0xa661b7836500220a04142802f06ba098c01d826700460a64203869110da199c12482952a021f12333ce510822199a436c69100ce1d7c3b0935b0f860a541248e511c8a17c454a8e612756395c10c94b6880f396c7c08249089230dc0f081fb042e326c65383231ebd0a660238667080e0a647d046678532394a203c69104920a543e0886d0cce3d9c14cc62f05d102aea318e491dda1a4414a87c110da199c76b4011805e0d741b78263080e518c055869100220a6446c8ecc8533101c008835d06de098c01780ab0d22518c011886f111e4dcc46b821b1daa23bc3b087c3053123be01185670aba15542b1951700c639ac02394cd278d235e0118691111e089c77283091d4e010c46b8067084a3b5a46bc60b0bd21a442b3855d0aaa158c3b0831b0f8621a443886351cd6106c17493c6911f182431786231db63b9402385e9083653a2437c187030630c413780cb1cd50046008835d06de098c01784070156518c34881d50f2e21bc3e188710cce061c0c180cb1ce91aa6a9980ce80230d741b78263005e101c05594630aaa15742b38563111e008c72485f327761e4c34388d70022392c0f4c0450c91004632286911c9217cc01193bb2722219c3cd831b0f26070c008801306ba0dac4778e570c46086c7278e5107aa07a43a586a90bca17f473082e1056e327a0f4c6131ca653340f448ef8c1618d42128e5091af0d741b78263030e060ca9b8c3090e309bc14a40aba8c63bb42f98e5b03aa1e5c3cd87710ffe02aa2f0c0cb1d1502ae72d802303063e042248c93178a0fbc2b3855d0aaa158c2088425011e3e847ec80ab299a3a2a203c02f06ba0dbc13181810076101c7c08e5b1d461124124818b16ad101e017802306ba0dbc1318691080e21c472885f10bc2392c10886090c464cac72b4871849221c42248cd090e309244388eff042218bc3118f671eee106c61a487184da30c2203c6910076008c0f088d7049221c42038eff11b309b430a8045052a4f5c0fa4407842e08647bb860b11b2539420348d986ca0dac20d842d1ece3dc488693670c5e446427b831690e309240c084490be2199c6498b57193621c413687ff07de0fcc0798e930432109474f48d78d22008c72885f10bc2392c10c93ab1cad17860c3818304da185402281f50f4a0c6c06581e9aa2e390a017c35d06de098c0c28365030e178448581c7039e07a4a94802107ba235c0178249122e396c7288e531c960a041368411125500be1ee836f03020d9472c8fe91efa3e7401782811e2209b4496808911b100be309802f04323f54208804700ce1a5443993a491af0d741b782631216061c0c281c7004217440f681e903020d940c188ef122a235a485c5e106ba0dbc131818506ca061ca9794632a16242c14081c900422474a478e5b0d222492a47c4492a75247672c948f1dd1242ea318185030e242ca9c891d1fd23ba41368f110392523c010491d9216061c0c180cb030a061ca9a81c9123a0082a9dc9250d223e02a9cc90b030e060c72d953784de032c7215463aa6e518c72c5537848609247745535aa6a09bc1358f14aa6b159c2ae85550ac639b41368e8aaa67061c0c180caaa5f0d741b782631e7654bc7265531819639baa97ced10496542c2248f26aa53393479d8185030e071c0108f2707ba1124795841112cd07a60c2818703d1547e029861b00561044a8ac1870306032c133943a83d307a40e385d10041245697281b5122917860c281870bc20084a73c5d929cd17862ed85e10d01542e0c281871232246c0104445aa1611142208e50aa1739542248f6c923b060c48e891b11de02b473a84491c8551ae0fa946b1d09539e2ef8680a91f3df42fc802f07ba3e74208948e8fbf1f7c42b548f808e03da48bc5d107ba523c124891b08923b5c7b381e904323ddc20d8916a91f39447298e490be207a410c8e5700561094023869b26f7183ca74490da6f621a2485c185030e24344858020a8c7091472453ab8c164caa9bdc31b00cd4cae728842529cd212e2c38399109505ce088833b02e54c4630084cea5bf162403e80750ad20d7c0cf5255a69a00dc5aa4153829a054c010523585ba33128fcc235050947962b792f28d971b2c36685e49a6b198c32d8d34a3af0edc2cf8155035d46fe2eb85cb0dad45f61db8141035542ee2cf8143035937a62368757107937862cf8143035d374e1db8151035536762af85590a1532b62958cac93a7274c0db89e49af7485420892409af3487c2159230858b4c1c12182c49a93080418c416182c22c2a69ad2df0c6934b69f181f694930e7c39a43778af62334a33416186ee30040b08a491b3d33fe2c5946296ab162c5aa434d864e0d3221ec37b051610f2662c60503d908f62c5823c970b07f410f4287866a080410f4283850e0d8c141484d82164c2a3fdc3972a5d1f562b79023109905861bb8c011a5a058221ec22b04a105861bb81611b3d05c624b87e282c305c46008b870b0a1f548bc8b6702fa33146638d4d1bc60dec2cb8161073e2d540ce80eb1baa377c2ba86c5092e146425d882d106e1d6c16083530fc610cc6ec41618b0a1f548bc8de316ce35340b08cc51bda1b0421e8b8502161fec6ef443d82e2058460087d516ce35346f686c12a1616148bc8de30b2e331c1bd8cc502fa144c2978ddf0cee15dc24b846523ca) (ReplayFast.packedGroup 6 0x24b474141d590e200bc43682991cae3f6474a8ea126ea3c3402286490f424e449c281d500763ddc06c8ee49d4300bc43882991d2a21b44998e571d063f6474f8f771d424dd47864ea187aa01c40208025038a532432484230f423f1c3a7840301b63afa4fac0cf13e93a5643882991f2e3ddc749c41100210a66002836f06ba17ec14c825d0c6e07540ee863e9c8b392c78a8f03009a39b250dc2812a652856012802b1ca10a6643680050bf60dbc1b2829928fa0a02354c35d06ca0f2214cc86d000a17ec0178a1b0d5254cc1ae83651d262854a46835d06ca391414c84929cc3087431f4a1baa6600bc0678a019402286c502828d1479286e145828f141928065008e6114353a4ea9a86230422086c1e44e85a6da19ba730c291142539667768edb1c9f184c9ea49b78bf626dc338408fa75e023a65fc6890c9121b665f886c9c8b391420c84111ee139167b384231f2530d601480251c9121b60028871005e395c7bb8025186a3b9406c85f90f360c6c67980f709e20114741886d1e1933ce20891011f2d30d63018c3526f21824313862922ae3c34033875d2a2a33ca698c03b246933ce343887b1d05333e02393d3225532fe98780049927077431c4c35a20230d420893b31f2d30d69d98f7690e3004443889e7884a106c4f34931884a10ac7b64871802200bc4988425083639447b38f8112661a5476b8e75048653d4055887093bb27745a449318022061c0c281c7005e109420d8e511f023d9c34a83dd004224c4499c36f06ca061c0c180cb27020ba2498c03b1d3200947c0836f03020d941428e7500e20104137893318962d8449881e119e603b43a78b7f8ebe018a54ad38b0e9a39d24f3d1011ecd27769ba8220925b099ca99492b9c92394c48ec04729e1030e06b80c2809b01c4234804c922f18949bc48d791ae18a43128f1a91af3fec3168f1490df4fdc0fa4839808e0ff215cc2b926f23fda15cc60105723fec698900a8573180435682b920023c7c3fec64b27d11df618586ea805f00bc79b80110ee31094793463d8baa19c231dc1e304b912c6023806883ab06140c3949e82330dbc1b28187030618743118281019502362ea8674805f3c9c726836f06ca00bc30e86230c423cfc77c82811e56014c0c3818308225324a98402fa8ee00160028f27000a393479d802f0be2112408c824b1da200ec74a8023011a1094208863b1e6d02361f787fd10021dc43b380650006023208cc0051c9a3cec224802f06ba0dbc131811900762ae40ea8c9b03c230da0eace9503022d5c2aa856301e632ec6648425082213442958f3727323caa08cc555000a393479d8449005e008c1ae836f04c63b4401e81d50962046416d8cc90e72235c7a341d59da211242f881d5186e1e6c11387ff07de104431dd38d1e5512c622485f1096205ac0b28f331d5a108c021948907dd12c622485f10302047c25383f310021d4c0ea401183060582002c01106ba0dbc131802f1efa3964011863b1dd200ec0028fd5084a12c431e8f9d0efa3fa49c582e910ca18bc34381e91e211df6a99827b10de3c4231ec425030e060c023860f00ce0c6c065951510d23c449c5827b1fd112c6008835d06de098c0178f7d0046396431d8ee9007600147ea84251d423a1402084f110721d7c7e5935b272e3edca7c8ff2800b3df40028411271a3e72002cf7d0c763ba42ff8ea10efa1d7c3ae935b27261a1c00284b11f3a18f47888219293118f60c381830c3621eca3544b18bfe1884258939b0c7a001c10c821d1e2201b47ae44b19d423df40c085550ac63f2c2689445096232fc0448b7e800b17fc0028047008a010c7ce8f111d860864a5081e71f960abc4ee477d8efa24540338fcb1d86011ca508f9c8c7703643cd831b0c763f549c68f9d008e1044033463b81b21e6c18d842509e2019c31d8e85008a3fa4a99827b1e21245602180628efb0004a8b8419085a3a147ce94cd1fa91116038808e853316dc1e7401180220a6422291011ca5111614c8011005e008c2228e430efa395c30e89150822394248ac0230efa395c02380670ebe1d749ad93910d0e245448b82191c96186c4f349159c9217cc48a4917804600ec7288e45152a50f47304915a8c64eec724490b808e061c0c180cb04f6392c46cc61b2a291116a99827b1c96547c7284299802200bc011835d06de098c22288d9008e0a643be8e832a6609ec786861b2a2a23be2088f768efb011c34d85e908364dea14cc77d1eee104414c477d8d3617a420d860f0efa13c246cd10104923e5c7b38449084a32ea437c0450c225452333c42b10d63e5a222c011005e008c43785f30cce111402380f70822223e20a8f6c888b223c124835d06de098c22280d110d62362222c445140d199e43785f3297e1e6c18d8011005e008c0c38183271a23bc07b84f1008e011473d86671e0523be44788d9082210647b894fb1f1523662aa835d0e7217cca5f879b0ffe0924011836f04c63e947b3844907e6235e35f8cce90df0044017822d04920d741b782630aaa223c39c8ef110de333c36086bf007a326c08c8cc8911f17f49d9486f88923b5a436c1870306199e13d80ca853311249af40aba7221f02008c36f06ca00441428267005e008c14c9463015617cc9dd87970f860a5434d86911fb2396ca668fa1008e03dc203c4111f01))))) (q (q (q (ReplayFast.packedGroup 6 0xfc2aa856300ce1d749de88c313ea0a5446c93c6852b001401f8c3500ce1d7c9c882fb052a19ec14688571fb10a569f58005007e060c14a93c5048608fc74148d99cd61d3477648c3986a30e46238e5904860a3414a42fb85f63cac7378f371e7e182c438c46927a91a169f585e90c961a142e5806a8ee31dc479b408386ca001402c836f00be09fc02e803f0bd207540418f3f1e4e3be47378f371c9a1094a644083810621c47438e831cda4ff473a487180021d7418d868710d221b443f94d91fb121b67868f1527163bfa041ca1510da020c2128eff1d6221fc3d2812986362452041c86d142a395c75f8f0d010601c4094486d9d06109473a412982521d7448a48498c4e1a12279c62926f1083e1b78365041e4b3427940659f6601947cb482ba77226ca3cac2670f291f16023802b00ce4f543af875d08ce118c9ad93bd28f620e22f4c5e91ef91de62fb82bb0ef11e5634381f48bd3060c0b084110056108c7ce8fcb0bd20174761801b0016178478886d9000e1dee30c88c28bd317a47ea818302c210947be476f8d124eea333c36f06ba06040c3809f014600e412f45e9a71a3e740c18f7d082205822f0c185030e072402f80208b8f17e401a85c58f2a4eea094c1c50ee61a1c0fa81f3015e171c0948008896714b420044ad882a199a244c00b019511760db8bf088af17a431a444580ae032a1f7cf2f1f76192478343ed8afe0e2c39342fb9e6e106c79542f1884a10b47b842998f5e1fc214ac92b1cad02ae0558294847f2ecc0568c38842309b4563864883ab189ca12411983aa046420784211f2507567b38f77082e3dc208ccf97081a3f1a077c413083a3d9a068c41d02c1030e2b3855d0aaa158c7298243278d020e741826b1e1901962058f76805f0dbc1b28a1a800b00bc1b78365030e060c0ea823f000a3e3c4368fbb00ca0a0478380cb04da034473f8469142d01960ea8005047e3e3c0238a15005e395403280f9010610447b6408381ee17e47b64065805e0754438823f00ca188c436836f06ca086410880c30509001650a8083005e21c40ea823f00ca001408c847505e2110c72980ef05310bc67b3804708b2116c7c08e750c961874342827b11b23bfa14cc2991ca5046611f81191ca6105400293d50c12184c9bc8e5a8233020c017887103aa08fc032800508863d9c20a811913ee53447c04119805e21c40ea823f00ca020c22182f106ba0dbc12e81c7000a00bc43881d5047e01942fd8185030e296c4c480d10042046464942f1800a00bc34b930f1f01091e19d821e810708fc0418415083e3d9a041c23f0106091c729429988b2396a123c047005e285472880670ebe1d849ad882b07de091c2e18e5b27aa03be22d890b1c85020e04180ef06ba0dbc0e7825d197503be01781d510e208fc03280050ace15742aa856301de4f1c2fd94d1053103be0418025005e07540028871047e01940778c65043208747818f55008a019c3af875d0ec21dbc34387c3088a192417d40ef804a011c9e9804703aa020c012802f10e208fc032800501de019ca68875f0ec21dbc3e1844505e20bee10c81c7030a061c1f6864b0c3a27dc34281dd03b6099c010893b064e0a4a178c1d5000a00bc438823f00ca17ec4fd80d1023218e2077c047004a03bc17d82f108ae449c1fd93df1dfd115e22c845b288e0fb62b3836f0aba0d942aa8563030e060c14085e085f7011ca4442f18bf65262123c69708b21222077c0470432087477e93130c365454739408380021d74343875f005e090c01281d5000a21c411f80650bf6091c07794d101060a669d98eec810753441eb935b047600942b381810aba15542b189f71f020fbc2e185c50bea4f547fb845b1a623a2c75195151e2a086404140efa6b6090c11d81811db63d9c4fb83d507de3e842e285f50c923e947818d3104323a74041cb4d010603ba123c02f03aa21c411f8065008e01147818edb04322ee2032c1850302061c72b8fb31f2e009420a83d7008e091c03282431dca071c7bb8b7d12c2259c041802100763a7c077875f00cd03be9ad874f01de0fb2032ce571f663e5c1238047082a00940c28181030e0a6477281c71eee2df465d8967004200ec0f18e9f1a8603cc03293db07d90a661238047082a00940c3818329a2019c07b8fd90ebe170c3b784451d065454065827b1e19091e2218f76847f00bc43881d5271a3ecc17d8fd90d2e38f472b8187030a0f7414c81c90042008c31781791eee107c221892d1dca00ec74f87c5048e08fc7668ebf00861dec03282eb0ebe1d8426a935b1056085c1f684891eb212cc256845d08ae0bc417788489d9b061c0c283dd039200840118e571f6624b4772803b1d3e110c20f862f00021d7c9ad9445273a3f1a3bdc04301b601943ae94a70ef51f16017887105324e3472b81d51f660bec7ec86971eee107c2218187030a0f740e48021004624b47728cbb030e06141ee81c9004208ec0ee94c504ce53743e2829485f700bc0ea8871271a3ecc72b8187030a0f7414c81c90042008c00281811eee110c4968ee500763a7c76682fb01a2062c4ea4ecd8c96180c0ee8670925b107c49680d89d43019c9f186489d2b0114a458648925b4d4c9d84299a71a0754438802f1cae3ecc7868f77008a0094221841f00ce1d7c3ae935b0d0e0fbc2e1887b03ea) (ReplayFast.packedGroup 6 0xd42fc83f0809b06140c3804c82f313dc37641378c02513a096c5b70e7904ae15d81d681df0abc33b40d985fa33f2061c0550195009607780d88047186c029868710dd004601a85f9277500262f4800928de17a4004930f0bd2008c00880c3025a04ac012813708223a5478141379d2a3bfa096c4071f410096014802b0302061c50a80251dad006600d80188257030c795801108223c9a061c009018617a2011c0090bd2008c79380110822030c79540238bd20024a37802281ef11647274083837606e4539402f836e29ea011c0f7010617a4004930f00163bfc781841100463c54017861310e239b207bc0830bd2002407b812b261e07bc011800b005e04b473d8e7f25b23a1a096c04503de019c3ae8687277a19241f793131f4104ae00580050bf604aa07bc00b000a17ec07b812ba8ee17543388099091d03de07b8411083e3e3a07bc88f1ecd03b640087670001030e31094768107002c9c6800986de06041b2800900221dc4041841b084a24c41788f670186002c01180370072279c74c8ed71f0224cc14285ef1cea010413789dd00c63a543af875d1dfe4e44a53862f26ce44340eb911909b60bac07681371d61030e1ee85e90302061c2f09401014a3bfc066823b04b2184473a8ed710f600a434488568107004400485e90ee20dbc1b28f770056104420f8f971f660f7404185e128023c34066827f03aa3a547ec408388463f1c2088f9700560dbc1b2800b006e33cc74f8fd912663a0c142804100c63a543ae8f0d294e18bc9b3910d2232136c17594a31d7d01360e380390041009612c80a48013001401f80830012015c026868501863be4725802500ce0c6c434886c818700140048057009a020c34280c3142a1844002803f00ce1d7418d868710d24e9c07b826d1e564f5433d93a51e4d03de002803f0c22019c3ae868703ee4ef43af836f06ca015c1408055015205e40c18fa11d8e38fc1eb93d507fa1654271812d018e035c23987e51f01030e002803f1e6e395c7868fd9004a3a82026c0830d0a00242f4864b000a015402b8083007e03dc0268e531e063adc01280670eba1a1c9d3944304ce535c7d3404d800a00fc041800900ae01542f4864b018603dc0958917009904ae30780a9004a019c9ea875f0eba1a1c9de812b1d56298c9d3412b8c1e0ff42ca83d708e617a4325867902f22184271812b274e191c133812d29ae39043f28f86825719e42f488d726f103de7cb8e571e1a3afc012861b10c6019c7ef875d0f2a535a061c5e90c960014004805500ae020c07b812b01863e5c7868ebf10c6535c7ef40c38106002407b8005007e030c3d2831b142a019a061c083001203dc09585e90c96001402a8057284a535c0618f031d6e510c7d340c3800a002402a8057007e0134061802500ce1d749de820f0d3e3c1c75c88631f81083e75688611e9504ae0028057007e099c05d812b1f2e3c0c20493a68257001401f812b1cae3c34012861b287504ae002803f025610249d38ef90d3e292a095ce551e0e0094a1c93a681ef12b47d980d988363e3a061c04d004a030c4618f0d1d7e218c7ef40c38c12106c033875d06364ef443493a501863aac75c91e91d91030e4308f86809b395c7238e4b1cca106c4314009810600247cb8e7b1e56394c2f4829509e21d74343887f1e0613cc7298e7b1f420a54278831b10d24e2c7b340098012020c002803f009a106c30780c301b2009403393d50ebe1d7418d935b277a21a40958e6f01ee2a5474340f780b639a433c80f68257001402d85e908d203dc2798ec681ef183c01f83fd09b6218407b81ef11ae17a49bc8f8081ef07bc46b85e90c06002c00d836b0ac617b41f884a7025603dc10b81eb05b2083c35c87fd1ff5083e9a5820e8257235c2f48703057103de9bc8f5e81b3183c20d81791c72390c000875f0eba4d6c9de83fb07fa118c233845b142a530c72840c3942a0d941b7827f000a0184307841b007e17a42b3855d0aaa158c0c180670eba1a1c9de83fd09b6030c7378e6d0c92191c74582eb02ba03642028e8c81b3019c3ae8687199e01b474081691ce5030e20d860f000a00fc033875d277a0ff426d868706ca0dbc13f80610bd2060c3a680c31e7e3be4325864705d6535c0ae8f4b199e01b479981691e45030e20d887f01923912026c005007e3cdc72b8e83004a230c033875d0d0e013475f805b1e1a186c43d404d9e6e3a0c72b80050106049c03088c3009a3f6431493790bd100260418005007e0dbc1b2818327d630d434280670ebe1d749c893bd01860f5c06c826704fe081c02d81fd00123cdc7728e571d063afc0e180f7048601c43a785c3176604ac1fe400987ae001401f8c3500ce1d743b993bd0c1e0ff411f8e6b1c923a9c03880af025604c44828008847f001401f80670eba4ef430783fd07ae1dcc3af81c3047e39bc7268ead00e21d3c09580ae847f17bc48e860f02f24f1434f8e391c861f1472840c39f2e3cac06188571db50366002823f0442081401f8c3501061a14033875d277a036447788d9123a0bec9e286951cb523bea1285e881b3001401f8c3501061a14033875f27223cdc7728e5701b23dda342c8c31f2e0a562128f66847f30d49f5808303061a1417d82951186030c73d823f1861230e20d88ee852b020c61a868505f6159c2ae93eb000a)) (q (ReplayFast.packedGroup 6 0x106c9394083810611745b84083837206ec59c402f810600bc0418a92976f0a941734bb397662eda7c3c10d00790b4628e8523163d0b1e16882c693cb05bc16b817493c327844f24f8187f60cec4364f7d8a3a148c6db4f778bae1292723c6bf2221274e02a80571c8d27464e981bb037227427b8c5710ade30227b6c4810fa93d9e16c82e493ef4cc44fb8374948b148c2938a449ebf09bc13591689ebb09c48d74f598bae172c3684f558a463062123c1db048d3d2e11586bf0cca06ca4f0c9df051627827a3d0150496440a6cac5270a4636526fbc5710ade15b46fb4f3f8a9e03a25d9cbb505162eca273c58f09cd0dde332838906ed3cee2c487e49e6f005c00581229e67165c09881a69e5f120c6494f2b8bc6174436b47c78f8e0b02275c4eb0fed387619983d086070dd4181827e9ac3181436942b1856238746b042b18d820ac2447c589111d3c8e2c4819e9e3f02740838198861f0c3c07186b483c30cec0f0821e8d6b1ad415647bd87061ef277fcb5501fa3bfc8be47bd8af21ef25a0c17b02fa2d02753c13b1d4d355e1bf83211b321f9e98293c285631afc6ab42418702090415b82b10fcd3c6e040934c8e47197c3914f1584e24512788c37905813c3609388469e0f197c3b84f038076097277fd25514913bf61bf87269df311046e84ef18bee4eea776d34d24aa1784a0891f88d6718ac3594ee9904a13a2772c3ab1b193b7e11583810ed53b6e1c894508e471b043914ed78c06089a72ccb5524aa04826ffd2eb122d339e9a4864b281527ee4fd8dff19ce198471849fb9cb219744fd4e599cb2339276ac39d06e909a613486f09da3097432586030cd93b3637185190e1538763628e1c95fb0ea457e4ec98d6e128c15642bf853a0afa763c1fb076a4d1a761c01d001e027a510c3af14413afe1c289169d573aac695478181e61e0275cc3b326693ade15483168d870ecc1c783ce8d7b1af436185c89d6303cc36282c09d5b18842f24eab9c7238ca74cc6bb1d312dbe28c8b6e82ab0edc0aa4ea78552159a751c49f093a0ab2750c33107a11f9e3f3889d0e453a163008e849d3f081c13f4e9d85520dd274cc1cf057d3a362fe86390bae1b4a745c5ff04c13a1e2e586d29d0717f436947818f020b02740c26304be39fe01c94b89cf700e401b82de9ceb36343718e289ce71b8c8d94e6f8bde075a736c37b04a139ae005811c8143005400580a09cd31bb49004ccf83c2333a732c3990d9e161c39c42e3872e042417187fa9613113c584945e9cb70e349fc4e598cca37f2275c53d09d5395e300866e8fb31f6444541cb839607241404e558c0619ba0ffc1ff0505394e3d9887c82a305440a580209ca3393c02d827e9c9f0a1413f8629042533ce35686410da11ee625185688e530e5c0898cf285c70b8ca8882de88cb224423242e385be181417141b387120944a17872882ab167c0aa81b28f1b18ac37547898c5a1baa139c7890f1a1dac3dc82729c9b0ecc9994e4b89461422523c7450e6d24b60a28a46859b0da4166825e8aab1c641ca892d04be155416c87388d07311c3414e498ab2025403f4e4785460c4a722c1af00aa4bc2721c395022602740cc4e4186d2097271fc61f0dd538f625285689c7319ec7084de987624b926a2d1af23561a348d64d4386fe1c9269ac65504a133ce0f082de999f043416f4ccd80aa05ba656c169035d324e31986a698cb513428641cd839a27da623c71d04660dd2132c13f04c9093e32f822b049d30e609c9288986b14ac24d943097b306141529308949303045244bb9839e0b7a5bed2f100ea24ea3f9c81d0fe52d36081811300412b1e1d283a717b12a56040843c94f70da41ad836f13e9298e1b4835b05c1292605f8020943703fc0104a17835e4c740af4a1590f21fc24fdc65f199927de152802093cf0a044f3828493bb4b6c4ee819e93eb4cc4a2a837493cf015c10949dd806e02824d9c19f25b600dca0849678b9e172c377496186ea4cc411985e4925b0e54496493b835e4bc402a80c492630fec984492d84be0b1e16383748b8716242e1492b8f5e10f2329c2330ca51f161cb87c4922f1974a92491588a2242e3f487b0920b0e5c96d48ef845e097a059c55f0165236601895048573103c15c44578c22115a46bc18125bd12c620c84b0918b106466748c38ada51fa230c41308c1102630794c08257163c20440658bee04aa012c02500c9223e24d8cac90e302ec06a486f88ee4792436c39522dd1da601a949a82ff05fc3b4418d80a60632431c4231dbd21861c494668fcb0e6c46247c58b1240ca36cc3dd0db1014602888608f2b0ecc99c477186fe4c1a3a7d32127691d368f786f50dfa1bec8f642fb87220672167c60305f508fe167823e8d730e4c6a246b18b162922344c3b31bc10936a76824c8c87167429785ba8bc3067c92a80a08b874b6c0cf8075022916961cc81110d9e0b8a2b3c1fb283d13ce3308d3489e30e6ca0444e381361fea256c36306ae097a231c3970339116e14793c28813145498a4407876a1692202d2f102c10fee1b4835903b6097a1f7c281050a01d481842ed86fe1192139c2ed04e50bee01c825903d90bc630087fc857300ac2f6860f00d21d7c3ae935b277a0fc428c8838852b165424b8de909d1065601b81950c86517211fc0df0d61083e02293a683ab) (q (ReplayFast.packedGroup 6 0x1c646b086d103b6129c034875f26b64c2433a8fd680a3036410b93db025a036410b805105724eac80442b9808e1c6c38c8605278e1d7c9ad86d1094e2122028c41b0c1e200c41c84db01b2106c0288eb526f21c6c31683110de5014626d871b00a214dc7c4412d81b2085c09641798e3614da096c70327b503661e580d902f23bec78083731e0a0ae478586b30bda1c642048f09025a3c82359c17901b23c041e583731e0a011c434831b278d0dce1b98f0b0bd63c642b286f51e39159638d845686e70f7438e856506e6156c2a981c70df63c7435986050e023c62230c71b0f19115e31584f70dd105e61e585eb01b2202c343886502f2106c1e5846108ae1e9418d804525921c7438c9367112a1bd47318e551fd9225606c880b0d0e21940bc841b008a0f2c230889508ae1e9418d92c910124b7c26d8e791cce1bb4312832d26ea0b3c72e4e678e3a1c640038e671cab096472a4e798e3a1a049da8ffe88c3106c02285eb1e921bd423093b51e9905e640587a5063603641e581790bd601149e38f850e023dca424c5ed084a52120bcc3cb0bd6202c34388650f4a0c6c06c936702f22124215887f884a3dba424c6110c6a4fac794869f1edd05e61e585eb10161e9418d804501b24f1c38c8f6b1f0a1bd47c68f890b6e05e419887409017011406c880b084a106c79486491ed64fa47c1480b87961c6c38c880b079603649f78ff910d20c6c9f58045079603649f78869063621949de864910fe18440fb82eb041e099c7c18e79260a510c75a805510923dac96f84db28ca019c0138e9a90931c7442453059f061c74a6b8f889ff34d9c02286490c2207dc175820f04ce18d47fc86f527fa00ac107828f260a1d7c9ad93f729094ff638d8f89267a3e0a7fcc0c91ff14fde38c86c50d7e373419b8d68a7df184402281f705d61c6c2f58f490dea1c047a68f350dd605e42308f2c8bd71c6c38c880a88c31c642f586f50e023d3479a86251ea23d0c39e84610b6e3cc2439c63510e64c12405c2d91ac1115e34d845681b30f2c10e8f7b00564fbc06c8f0f10161e9418d93049017011438e93f71fc218640fa81f704ce1a2c3138f9b27fa202c3b39304a7fb1b8c96f53f78e3a1c6c312933d0d160bac13381f2a7df03641e5821d1e1e011479c8fdb0c921e9418d8f7b27d700ac98240d9879608747878f3906e20d9c7bd936d08463f249f482811fb609b4787836706da100c36c8ec1063a03647f053e98e3a0dc41b38627276f21ac9db42118d2208429dac71b0dd21bac26d82eb273d0f2e11293db06ce0db49f1861f062a4ed41af836727560f2c6be83251b3d4ed60e385ff1d5a4ed29f1c5ff0c6d4e7e9cf92de9d5b1c7438d83dd1d593f4638387031fa14f7e3108224a7b74eac7b253d784da34429eac71d27e14f1e21294eea78b106c9dcc4251ed54ed69d593b19f5e4ebe2088f8ca7570d7c1b387191c7f0f2439f4a858e3638fa213c4271ee610747d849d9899a1b42213c421084e3dba4e8c9d113de28ec0da89d8805f00bc54253a79eca1bf4806539da73a104c20e8f6aa73b3e442078f6ea72f18ac17453938ab60d9c99553819e861a4c798537b8b961ba29bcc6fd1f114dd67f5938b1efd4db67cd84111ef54d9e2f685eb1f0947761c991dca6bf09149dd5353802a10ea808c24520214d262d884ec94db4d24536866514a14d26330865f14a54cd61c881988c5318743148220a65706bc0b053138b3a0ecc0d75309805617c41f841d9806217dc0ec4e7f85b239fa341c39526121a0a987d30f2625140e2818354a62b0bac3235313a422108c92b530f8832104491453078052019a982c04500cd4b7e30d93eea5b30e4479152cd8abe1544267523599b219946fa51ef8b3643a28f4cb13157e022454351e581f24a5415b91e69cd7005c7354c3f8cc230fa3a7c3790522197c3a751dd8e761cd26a1c3930e760f3a392c33918ad10fe4428d428693148c35f857b0e2a125c2c79495109e214441792eb096e1c943908349087e1f8a8eac38f1485470614883c2a2df0c841e151698c421002218cd990d8e10c27efcfdf084a106c8bf42b9808e0ae2499c86b126512c601484b09e670eac7994ea7866a3a9a61cc1011871190e2c0864280cb00c403251578bfa51b2895c36f001219541ae8262a24f00a407c5111806251e282dc38920b50fbe2c1952a8397072c1f7424d8702093283bc3952381227e1cd889ea067014c8f44f5f874a0e8c67e4f5d9eba413483b826d20ad3d767af8f5d228540c61c48724a04f005400580a485eb03fc17a50158b26163c611500ba8be2812800c3bb06e93fde02e93689fe718bc2f24fe98a4e2c2a7efd185082246527ead1d5082247727e5c3990e713f1e1b0835705c13f0608481769f77038408e4fb78b161ce27d9c42524252d365a692da9f4f0f842f185d90dd614427d2cfa5244210449264fa5883610949024fa18ade15b46d14b3994aa120452642f589462ce209ac2f502693e762b7856d149d3e5e1228243204d17862c5934d00ea17827c9c5fd0bfe0b827c7c6e321c12e2e2b9856f0ada2e2a60ac51d0a463052166c39505993d9e2b7856d12f138f628e85231c31365e152836d054e38f2640c5271b2d2ce615294b2811b172c0464a9385ae3d9a264c4c9190125861ca8960943700dc50d445da47e) (ReplayFast.packedGroup 6 0x3a7a405c013012e4d92301ca8b154e06d453a45e38026180c3fe404d80260134002415b801e056a2ecc80b10ca37421f0c48108ee21946eb430582ee0c140b743df8212270a009c8d50bb2178c475818107c2004c770852d0b0a2d9c79586e91206334c2ce83df26ea4c6449e90049207004c0b088eb07c223545b38f2b1dc226744a386c5130a264472e4013802626a40dc890311aa3e9c4d088eb07c2254428a899c92a323ac1f08f671fa225d42d4885125d620bc47583e1002623544ce8989092e08f45aa894701d61b1446148eb9e2a26a4770851311aa14bc296801311d626740da890319a60f7c4a8937513620c947234f15a78e004a74dd2f516a939e605e917c8ba320c440c43e18f8a23542e885e3033a3fe41f04e55817a0ee49b5498d8b0e1d1a4c4c99d05da26c24afc59f1d81004e009895e92f3122c06a49738a3a16a2455c3af115524ee82c8f15239124961d8934692370e3c68648bf81360972455c32b299d177e39e8eda87bb1fdc28e902280270f74009848a87bb25cc73c92f3002626a423d8487131100961c88a42803f092c12191a08037156c1b384048027539c2ef85d107ba3b84009873b0b6616b42db801b0cde246c2f493191f3e3fac74d8fb88037006c1c794e707ba3b8400985ad0b66174400f80250caa002498c8367275622fc49d934728da4c8445548bf8bb217441ee863726420582012d3db0cce009498c401b871e3b84009873b0bbe174433680251caa060c1b2801b079100961b8936c8037004c1e2873b0bbe1744770866d0b6e539c1ee801b26124d1c72a946d004a058200dcee1002616dc00d801f27a5004e770801b003e24942d888bf002644e436193d2802724942c185810ba2178c36894e707ba3b842c285df0026007c33a80a512364ef49339035259648dc9678459088625e44c649259dc217642e88637124a16ac2ce936702c14f6e00d800526320d7c1b8805104b926464c2897308ea26429e9c0cb01a939761f18e5ca79f0ccc89149d993b20b7a7e8c591132102c61c680b087c30f840858fd0a78f06ec47551f5871e3ae2760c0bd1d81250e4a193c7258a1be48fa53c78dea1c0c9004943a3fe4b5c37e92c2927b24f44a153bd8bbe174433785b112364a2a9dcc33d2a31008e01187931ec14ec635884cd16a94de629681970dd94dd64a886e313414db6028825ea6cf4bcc9afc41f1af14c869e2936ca61301441b8835f04bd4c161bf8916a5e70f74979841b1af54bce1ee9203084a4902235c3f708d54b7e41085a8900f16a44038850879b0cac1e648cd88f210cc4664fa787ba167c0a191d71f4d47762bc8fd58d8a4c5a7c5cf8b1fa909a614e8268a05711e49794ff9873e1b4a7f9c33707a106861cf81a081630cac0584fd18b12135a7d6c9170cba226440d844e9f17106c21291ce9eb71afc6edc37f1bb521b61c293211b310fee1fd886c927b1afc49e4e9388ee1f52492c92526323e2c1ee8e931f5924f6360893c924b25cc1ee93b087bf160c38c83df07c224924bfc59b0a0d24960c18f5a923726c448d897f0cca249248dc65d0cbe246a770cee112e53ec61d995089f4b0ec49e74f898b3a3e162c285ba9ee717cc9af4f61848a00427adc59d0ad13d5e1dc8de09ea7153496d4f1d848640aa78cd1830822464a770c3dd1cf226667d28419085a108c903494393321b144a14ec187724bc274dc459132139e62ec85d10c6d399e15183951385398e2bf943f07d9397690d85b7247939562d985ad263137c61c683ce92f31afc4bc49759be225d424289889be311dc23f897e9b9f12d41f94307860e3b826b0c64b0c9e0a1231ec5cb0c7931ae02193068b8b011c01485c4988717bc31a489587223fba439c59d0b751c9e1c4865f0ae21c9a432c48508fe373a405c481090e11ec6f848038b0216e23c6c3d107920e4c39e477d8c96502c3364707990e18cc63543f1806a0fc2359c58323b91a2e7b287071fc913767d18fff09ba3f3a316cf2d1e9a137479a46178c221a7c43945eda89a3c3a2f5c6f50e023f0c2b28fb08a6f1c749fd445789ba3c72204c71b0c5a1df206cc4db0dda0c34995405181b2014463743cb807653821b9cfe50dea402215ccdd90cf637aa108c41508223dba0e2c5b703890366028863f01b107e60228210838b1c6439e40d9838a03649b641c5883603649dc40ed84da312a06cc0d901da3dec06c842d0e363dcc0e284571f11071637e86f51ea617ac7c240d9884a0362096c1c50d560bf42e487a703f1036606c80ed838e17fc75640d9884601441b883671f9215947f084031d82036426a8f0f05fa4fa47ed8f39050209b462140d98aca0d9c1b6944d0639014606c944d01da014406c821927723e6a076c12d01b2086402880ed1f363cb415c8fa329ca4e2a15cc71d27b903b606c8219042e071c0bc8605025a18bc9c99119057200ac7ee8fc901da143a15ccfd11ec21c047ab412d80a2036410b8219038e3dac7a98f7b02f2181409641798e3a1c6c1ee8ff2825b1c0c7c2405187ea036410c805126da036410c80510e3a1c6c09686090c2e184c7f08fdb0dd607ec345412d81b2086410b80511eb6011c09686051fba3dec37c802b02f104b606c8219042e01447ad80471ef600ac0968fdd0df205e67f0817909b64f4c41c412d8056036410c871d0e36)))) (q (q (ReplayFast.packedGroup 6 0x17c4028819101f2110402887190c6a4d3c433803326b63a441f582db094e19da0c8c69b0be200d412287de81df014438c8fb91dd63f5c34f80350bf210740c88211274a219c9ad939107e2075c25380ee84231834308800708123c4a0c8c0131fae014438e871b0c0e3fb40c886090c2217940e48f128323014477585f9006a4e94433935b27220fc4036c6c503ad006e464801a804751347b5401b8032014438e837106be156c1b380230c42064403681c5299a18dc97882890bf6097c108801b05ee108c1b98fce85ef01447808ed91f060c4c7bf42119e6a3ca42118160832318849db406d85ee014438e837106be0d9c38c806d0502097c18682111f9e3ef47f5819108521a74661421180a20db410883739dc63c2c06c8fcc86db014407c8f091f720c4e122826d0d22325a108c051085208447898eeb04da185402294c7260d084634b8ef904210c360288f351df63cc47698f430c2a10a401494cb1ce201649cc830d27463d3437b8f4912de17f4756430d80a23b4c01480450ab615842858a8505d634b403442f780a20dc41b3856529420a0417b8efb1da63d341868eae85ef0d9ca50855b05ee0c4c784932b083e3c02189c313061a3ffc0148e94862752842ad83671d764cac20f8eb4861b00a43bd42f786da0d9c18e80511dde03e47678ef31d5209b434b82fd19f50ad6122844119a108460288f011efe3b647c180d9848a07e2011c019056a071406c80230a6e08441b88367050201441058eef1e2e3ffc7de802920650ad638e93fb0032008c06c87190ab60dc438e806d05ee0d9c14085610a0e082c15a82f085ef01441b8835f04be15842ad85071e863f3c26e819108323302178ce0d1a4e19ec71642b58c5a0fdc68d826d08ae3c2a105c2b91a2106460288eef048a3faa06cc0231e0a3eac30c80511dba1c7438c8f2d005201140368f9f0be609149dd87930d0e07d4324826728ea3e8a036c5fb0cd9008e028837106be156c2b0861f150a008c1868509038a01b476e8f9101b2064412f8f9f1e5a3dac2208245186d036638c83310e7d01b60e28a85061a08449c9401980da3ebc9d7801880471c6c30f86e8803303647f2801900463c8410d8c6e8047004c0368faf01b23f9438e871b0416400c30e8f51004625bc2f240238c3a014477b871d0bf63e340118ff4841719e40f7837106ce3d4414093d681b3006410584091e4201b47d7860f00a23bdc2ad83670052106c9da85cb0c4a400c15a80d910710ad60288ef70e3a1c644028809272221a442b8c4304761a343378ff4841701b47d7841b00a23bdc014900d0c1e17bc31883d703861c641058f2106e60bc417582b50c8e4e7c7fa87a10f4e1b749c885c91bda196442b42f180da3ebc20d80511dee00a430785ef05e235f437182f710724efc9dd42f7847618c41b9841b00a23bdc014860f0bde0f5c0e187190dc61b7c41c88052722217c0eb8659055e3a147fa42f18e3237b215ac0511dee1c7438d87190c02395c368823b094e1da47c6420b80da3ebc7a880130836183c0288ef70c621c6c1058c4306e61a5434d900305e23fd2105c41b00a23bdc0238029121901b60368fd304160ad42018eca856b156c1b381272655082e7c6820b084a3f92105c0511dee3e3401a8621299a51dc7478ff51ea23d84100c79b0636545a036c06d201a156c1b3836d0ac2144c7c682011d96142c27087771e420c7417e84231ae90806036900d0df653547f2406d8ab60d9c9d1932b0aca3f4c2118f8c803300647b2806d150a403437c86ff2012251c7e9406d9eca014438d835f0e320db47f2868b0e064e9c7e990090dd633cc2e5854a803301b41008faf0eee00647f2868b274e13dc7e9401980da07241008faf02f218bc00c8f6500a23bdc014836706da17f48048f8d29a61e6c3ff88631fa64e6c88c83168403004c03681c91eca014477b871d06e21c6c1af836d04023f9431185e50bfa17ec7c99009275e3fd47a8825f056e091464c420187ea01b47b280511dee00a438d855b06ce0db42b0841b0bde0804765831718d61d7c9c88b05056a075a100c06d06224e9a036c2eb1eca014477b802906ce0db4790831506264e8c7d786470f421e949c8831b29a612c48048fd3056a13ec0eb93a10bde3f9200ccf6500a23bdc014836706da01b417582f700323c84189815700ba3ebc32387a10f4a4e4418d94d3096240247e993a1056a39bc7f2401980da1c7438d820100be082c7d7801908c23f9420d8c6e88c33d940288ef706be0db42fe8f9320124ebc15b8c4e85ef0d9c1b6831500b60c5a036cf650ab61584036805f00b63ebc7658461201a144417b84e5275e35d2230c71b0f1101b6036900d0c3611847d7461b80da40347908f650e3a186c37987a5031a52f41338ecb00aa3a3c13894d720051bce790861b00da40347b280511dee00a438d831b0ffe12c47e989512012534c3c98687031a52f4765805509f63a3c37982710c4a400a4a8c71919e62a142538f8d10923f92036cf6500a23bdc0148f21007e522c036494780a21c6c1af871906da17f44ec8e828a97508c26682de856b014477b8719055e0adc15a90090a963a9249ecddd205a352a481c0e1263a0d5c96d48eb893614a426748d58026098c12f807526fd219600983b5045e0a8c85b8bd9030e44ac73d802113a6) (ReplayFast.packedGroup 6 0x13ee1da822f04fe081c38c839d09f607140c28e9c89f70e7438c83b5045e44ac15584fa803f007c80947fd89c6227a218c5150861184629586108bb30f842ec462d81e64772019c0331b9d093e146824e8167155c05944278a52109a22cc62d08b11f7e2c088ea83b30aec0ec430d86c60c323d2c05912650906125824084e70ea4139478b9c8a285a3c4c71520b50c0e1da830287df0e4c1f74405872e10121b5c36b1b2d1c8e1c087228cdf0a44783466d8bf63b5a127c389049d02ce2b180b2858f014416345db8676333a186c3710619174e336908504d645ca0e4c7191da9023e1cd88be805b00b404793ba838f176c2e981c9038e19bc484477d851e1dbe33d91c88e3b1214a4a471386420a7478846f385b60d0236fc4a5151d1b46115867b11262112365c59d035d1a2e39f8642887f15dc35f8519087d19e6401858116a119d6138826f228119be31b82208343162c0d0466d8cf224ec137826d20a1192644c889d0f5e1fd4736834f0785191e32390a1083e4262323c411082a426a31ac17d0b3210cca39462d83021c641cf93308c4b164c2cc8e108c3711e483f461783ba087a308c6cf25dd183e310938e8c1b121c23d8a5a8c17182c8f586f723ed182e37c86ff2549181e5368a07141a197450745f38b4217cca7e8b128be711fc2428b0c8be30a1417b827e813f0054005809e8bdf0ecc6a143ab82620c8c37183ab25fd152e00a800b0a9517b61fb8e2a8bd71c542bb87e08bcb11342a384b88bc70ee405e81aa8b8f037496d45c38a4a0f8c2ba84c08acb0a2c9e1454b8b3a099405c81ac8a6f36649ac94948a1f0e442c283290a1e4b6a288d2f11c8a0c2225dc6c50975143e98984b10f2913de11784f689f708bc9b584f784fe4cbc2f1825c89e30e6439a44e58d820c9c21f44dd90621e2a0fbc029008a1dbc0fb44b180ea00dc0094461a5e2117e1ab819e88b3160c2ce839f25b60ca492a9339035e01d4009445780b24e1a218c4970b1e13a2213c59b2115102632681bd80f210ea009c013037910160098b4c87e3004c4b041cd802607321f5c01313ed0dce0098a1a82a3004c0a84265802609921b6c0131dfd0d7e0098a488627004c4fa430d802629ea184c0130b85072e00981ca85ef004c3fe42b5802613c20a9c01302a50846009936e841f004c3654115802604520f7c0132a39071600988a68323004c9ff417980261792010c013004103ee9c280f78baa10ea077c77502c103b624b80698aee10c200dc01b00d2326c32e8c9e80d3199432f8d4e8037354465086611ac9006638c801900360d7c1b38e3e804717ec337401b80d2006c00c80231e7203b42048fe1289a3e6c07780511dce00a446240ed9e1e0144773802901da3a547ed40ef838a3f22076c0510442156c1b393d51f3607147e4841901ed01a6011801b0032014403480ef044231bc0e2841b085a0dc41b38f0b1f2a4f5414080ed1f9d03de202816113f202f406440ed8d2a03b2077d44d278a006420480ef004607142ad85610a0e378a077c3670ab64cac184840501f601a400c802308121c6439e87190b6e137434a873f0406292a034c023003600640348efb081207147a686fb1e6901a602881ef044203dc01480450c2238ec077831f0e26156c1b381c51e6a10b4995806915521bec093816522223a5a07bc0511da503be02885ef1da5008e077801b0322006c0118f3900463cc420e8f2881df008c00d80f70ab60d9c79c8f3101de10ac20240ef8ab60d9c43580fb01de0c2499540f78046006c07b93811e7103de00d802301ee3cc47a181791e5a11646ec41799e863ce43058f3101ee07240bc8f2900a23b4c621886727224d6c2f78719006a4d3c2208f3d1092075c30084a71bba3d2207bd44d01df3ce479884131e59008e00d805100463b9c7da8f7b0bf203bc11d841f0b8e171402285ed1f3503be00d80231ef63ed420f801b00463dec7da80ef0e3a1c6407b867500363f240288ee70bf200d42a987190ac218049888fdd0a1e20043a98ddd03ad03de38e871901ee1a5c337933f1fb503de1b3855b265605840288ee7006a1c6410780f71fb5083e6738ec1149503de38c808d223203dc7cd402381de014438e8719004603e47b780350bf2083c7de821110fe4e2c433935b272219d41f881d70c02129c6ee8fbe8423014407c8f6f006a08ec42b939110ce10949c5420f9ede1c64107823b0ce5083e02880f9006a1c7438c88570f261df4336868704ce18041078fbf0dea0c4a011c01b0046084434f82b5083a014438e855b1496058476093f304163bba15ac01b0422107434f871d123a292c15a93f304f6035215ad44d1bae3e8c22f820b1cfa02f40b04211883a0646028933a8047014476c85ef0d3e10ac0148617123a008c78040ef803601441b8835f04be03bc76c8f7f048a331c7bd842b1edd03be00d805101de084430382f7056a0c3407c8fbf032217ac9ce430d856a1a6c220841d1ba10ad6028837106be097c15a42f7802601441b8835f04be1c7438d86090bca0bdc7738fb5048a110448c42f783921834308830d1e1211044b14211803603bc028837106be097c17b82110c1a18441868313088232ec1228ef308123b3a189cfc308123c22186c41d273a109c2b28fc285ef01441b8835f04be006c15acee7056a3ed2108c4250d36)) (q (ReplayFast.packedGroup 6 0x25a2439c811076e16240d592f10296156440589610d4d204605c8dd2901b1994229472181720352353c115261514461c883b30a21036e1d980db27cd14f641792f48a2f11dc47b4295934e04ce14a8133114229d435388e90b0a0efc9f3808101d6260c217c3d507b60f64390429593a61a9a099c81111a629d414a842f0b2e145c098894f075e049c353857902f604cc199819718ce0d644d78873062d145e353857902f629d41ea83db07ae13a44e1883b0e2a20bc4d7853d096d10be28c86a6852b1a9c21788f30a320a52217c6a70a2e240414ac8a114ea1a9c1eb83d90f2a4c4c0548127052a263a099c8a1026629d439d86a7085e267c4b889af11d226b428b9043101a237a099ca750d4e06242c293e701d622a440888db02fa165c09948a994ea1cec4d748a192e2263c23e89ac90e71c5436d87e0901b4bac40746a78d4e2574431899b11d225c4217899f0b02234c297851f101a26bc39d8c6710e61bb44a78901131e1b8c09885ed05f24382406c42f133e25c428f817b0e2a15fc4d6880d131d1f861ed83d70fc1218e4cd82fb11a52046217899e897b147c0b0442f90c614a44cd842f10c614b428984bd1352234225ec4bd1306166c2c189f508e616f225ec42f10c629d439d8513135226ba217c983085e12f445488b6897b10bc2398a7510c614a4289859b097a16141df93e7170216f404080eb0e7620444b58483132920461ea83db07b215d425c88331062206c44b8453102219744b648119356517c49144bd885e237423a88e0885f29d443185290a260f541ec842f097a238c46e88a113ea15d447388331026206c46f844d0406520225eca7510c614a428983d507b60f642c283bf27ce020407584bd11621c862ba85d1889a174425c44bd94ea0efc040886307aa2e0425e85b70e7619cc90b89ad0e42198449344bd970229d41df80810a1e161443185290a26166c2de8203097a2064408816111bf0f541eb8a0c897b0f541ec844d089e15d4330891e885f218c28983d507ae12f4419881312ca10bc319897c897b237c431852912ee29d42c293e701d6218c28983d507b612e425e85770d761acc4c048e79322239a4fac57514ea218c28983d507b60f6435c86b30caa1aec524499187aa0f6c4c848cf92ee0bec46748638b3627d42c285b914ea29ec4c183bf010211cc4d789ad0e430f641ea857b089a206c44c88630cba3eb439083850d7e296c5364a7d87aa0f642bd943f28bd27d6353895d0b3626b44c188e913ea29ec4d749f593ea25c253dc5830e7616ea53ac6a712b9270e1ed83d7138520361ed83d9149616543f1880c94db243c3e2891e94970f541eb863308fa10ba442c59b11091a9e3538982943700642b44509a72e142250bc3d507b636644fbc6c72799274e29289708d4f1a9c4d647e18fc253da4b4d4bb09711a9e4b489d3143623444b88a1b12d2274c4fb8a170c660e9c5b38941064e292c4cb9371124e19841488947142a1a9a525c63307aa0f5c2ba852512da10bc40888189437285c50d86611495296e5c088bc943725a450b83d514b621dc40b8a1a94b725c450b8f2f0522292e45e8b811251292622585d1096d286e78d844e93a70f541ec89d2942f23a40da89f6941b18cc21748a9890622a24b6c96d09060f541ec844b089a19840408783124d27de48088bd0eea0f540648935051e263c33d918892d3120c4b449f58cba27d24b4c47912d127d61ea83d90906398a4ecc28f06fe11e433d812493a70dfc2bd865d287e245a4e1c7e1107613a24d8d45f0cca226440d8452935315fc1ea83db20861afc9e648db91b624024d0c59d0b0a16f246dc50f11d1231e46389550f5a236a3eec7dd089904ce38a83d507b60f642bb86bf026511963f1846491cb265408588e487db19741f6499d87aa0f6c35f8577279a0bb24c4c5771311264635f8577096d26261ea83db07b21c5435f8841a032210229ec6bb0d6512f625e853d098107de17e81f6930b2614918841124bd2616212841b24211f861ec83db0fc125d61cf858b1dd925be192832315a9258e2c1873892c3202ca1b807e803f3e5c00f41d581fa202a029c053081a5184a2d81d492a316740a881ae928f0dec8e049338b26306a48ec14122fa05b405a80b90421240e0c089030ad117861cf85e09233178c105490d8042046c09080951e4513ee56b8a7d01e62c0a0f9c26b009607ca0e3c1c709f520260e388088963071c258454b838e152a288c1c70a21143e0e3850e90cb071c43248d5838e2352405c1c71015004e0e38012880b071c2024373838e0dca0a8c1c702a109960e3826486db071c1b6435f838e0d7a184c1c70611054e0e381528423071c108420f838e083a08ac1c7022907160e381c4856b071c15a4179838e05e2010c1c700411b9602786e49213524439a48eb8332066c1ab80db8a9a06ba018c03101b5201e2b885270b2211ec40348c98b0a45e2462c3990dad22fe32f847f0ae24bb2038c0710059229e6bc935f084a4a0a44fc57120463662449c3271bb5221624d85290a15077e0ef88ee83c7078c0e6487f9ea606ba434d44d04491de62ee867081573dcc12280aa81b7036c3bc486780164e1a431c6651611215e2b886c1110a1fda424c39f1f6d211619986ec88bf06b40d5854d08bd20e6007800b02bd20260c281c52255) (q (ReplayFast.packedGroup 6 0x13ce09984f2902704cc42147e18266217a2e4c1330b911d2e099874a8ea304cc3a847598c661c3a352c3a319f1169e2c88b188a770e2445f43db8b223832106c6c11125016e3ac820d00b64f921ebc3af06625462161c63308fa1a9214ac393148504ce09982950376257440a8133052a15cc0bd83db07ae0ecc46988bd1bc2267c29d898f0a3a0b0c376894f0dc61f8427385a71f5220f47fe8813135a0be4525891885870a5440a83b30266234c6f0899f0a3a22f44c7853b0ae645f473c80a9126a26b433d82c2902b04cc14a81b7120114ee29d82948b4f0f5c97d8fa88b470224a38424b921651c2099c1330496269a2a0d31b0e25092e12588e886970f6431c424b869620ec12543d98bfa17ec42443d5833a0d5c6f0434b8696092c1ea87ad135d0d2e125834b07ab149c465434b8496260c2d385a30ae21c541ea83db07b215041a587e3102a21021a5c5a70a8205f41a5883a90831134040884d0ff6266c4a289290736538c1ea83db0d8e36649e584be9077148c4cd453b8b1e14ea1a5d371033a2134451834b11d920ce0ce884d06970d641ab809701220d2a3f3c10905ea1fec405814702dd12e625c90bb020e03f446f43678b3e126c2c48181035a4bc4230815306ce505a2a0c66514f9145e1cd90aa8973050c6f090bb11d60d841ab80b925b63cfc40544718b3e237c0d687e708c1045e24d85890d9e045c26b424b8266269c12588e908e226bc2a088e90a2e12e2406c59f1f620ecc9a68b55096206ba28bc8d316aa03ac9a683d50d120bec480899b02fa164c45088bd101a075225cc54111d225740dc88bd073e20cc46088f5033a23e428b84b890674d34048925516aa167c0a988d3035a02e40ea480d828e22ac75947e78122054a2a0c24b133d11c6238899e8a7b16447494471852a14f44808571117a475c4a7859f1d8224d41d4847112ba2674192899b1e761f14494894505161b046ed447188e2260a29ec17d0b2606e44c4886312b914ee2c8898688e304cc4d383d507b6167c1d98fb10a2206bc722898f0152266c0a6880b08ee11c499a853d104513a6a2f828b0fcd1376251814d02064f8225cc56f07aa0f6425c8f1b089912e61ea83db103220c474d447187ae0f64229c59108d910be23f85a885870f5c1ec847108fe4b7a125c8e9052a234c12582c3115a12e45aa80eb021622c478d842e858722e422982c309ba163c45684b907aa0f642d487d510a2228c40b839b1a1e113226ec133116912e623b88ae858722e4085810908a622c450b88a48497234c099824b05f61eb49b8819d109a0d641ab809701220d2c1618453130215bc4d24453826615c42bd897a8587020409983d507b60f6416189a512f623ec490871502fa165c33287e3102a114a161c08107b60f642c782c302fa236c38a81b90fc6205447044318276051440542c3858623fa1a5cc3911be09940d5424b91a6092c1a58431052a266c5aa80eb07aa0f6c25c883310364d3404083d5131e029c4c144318266239c4c9857512f50d2e099834b0ad614ec2a08df7260621044d2434b935e0d2c07583d507b6266c25c882d104a0b0c0848133086222a449f4431821203f408380eb07ae10c409388dd08bf237c22f434b82660f6c1eb834b1326265c47c89770b1e0b0c0cc88eb0736049c48f84e926ae517a1a5c133069626944bd88fb101a025c04884dd01b6255a406c13307aa0f6c3fd8199127e0e6c3638921096e4f2c43044dd82660f541ec8081012e024404d82651242178c332892f08a6242c21e434b935e163c1ed83d705861fec0cc839b069620ec274812711d622a4478434b87aa0f6c41792eb096e1b1c49c945f121d0b0e040809b130624a41ea83d91361036e13280da8497234c1ea83db07ae05f42cb880d11a2239c46384dd119e23944c0824b266a020416184e91076205c053898a858704c4012894c84970f541ed83d901d6042425c88a1128220cc41b834b06a6206c3ad88e30d8a10bc225824b0585239646888e707aa0f6c9a68b5501d6075425c88f31059233e46388d311a2239c40683d507b2265c467934d16aa02040ea88f3102a113424288e491e7165c0be83db07ae0f6441287e3115613a226ec80d09ba265c86e891e89bb2344473880d0b2e05f41ea83db07ae13749a68b5501d6075425c88a111563ba441644dd87aa0f6c493809b004a033c99a894d015203ac79984dd0971231e46988d1118e239e2b6856f12ed231e46988d1101a239c41688db07aa0f6c5aa80eb097206e446348e791a220342cb817d07b60f5c1ec88250fc613a4473934d11b5239e4738b5511b5239e45581d491c711dc4c548ab87aa0f5c45548d1901a165c0be813307aa0f6c1eb83d9134a264c4bd934d16aa15d40ea80eb097220b441287e309d222ae7b481a500b239da406c59702fa04cc1ea83db07b21c5446893030ff6138c2b580810fc61f844e1881511221b6c0938131115623840dc8921101a25ea470c3d507b2244c4068952915722ac4a4945f1221234638f87150b2e05f41ed83d9108237dc46887e3138620b40988991004a252a420c1331326210449f48df817202d401048dd87b623e403488f091b706e44ac48d182fa06e44aa8841126d22de1dc835f035522a62bb8a1690831c541ea83db07b215dc363884091430f541ed83d90ada) (ReplayFast.packedGroup 6 0x15cc5c948e194e2517c508467591c219d482a826d2095255e81380ce92ab2afca2f8b3092a719743308ac092a319743308bcc929f19743308ca8929b2c2c1f18b249297186c33d8ad0929316843c648e1a346458c135906e91af301c2438bfc832311e446b407f832201fa45fc00b117d04b624d88e0809f013c096490b88ee242a478c69d11e122ae01c88aa8e1b0e543864945876e25422fac22f080d00ce2fa80328167158405942c7a24608bc1d8912b071e0b1a368c28d0da1090638a82408f130c9c3c4464986f61922096c619025921961ca886492830e941d38bd2927f0e941d38bde9277026406b4939874a0e9c5ed4367927237cc49c836708f6375249cc3e106cd24de0538a06841f0e641078734907b20f46d384771b6120f623f84851b410fa632e8efc87cf0fa41f3883c926b08c4119843a92470a2c55f48d78cf61a8e33086a282a7054c0d74565a6ee3662238c37b0ac90d9e58081b915462c0449485a123ae11c449a811311860d043a091e706ce24dc49143678b3e126c1b388d70172033435349378cee47fc36086bf15b924d605389bb137e26e44e289cd125f0c9427449238cee16845708b230d8a148c29c91ec88e316844e7892308e124a658088ad83762a22274c37f09d11626176935907f913761c48125851a0492230c1c5263d0d9e2c4859f06ce025c23041138b3e137408980970122237c0a981ac8227167c26e811308be054c46f88ac924f0e2c6ff882292070aac5f94113872e044c0cc46a3851a1a8a238c59f0e3233fc2c5934d24aa102448184709247167c0c08741281a162c1cf934d16aa49542388103020a240c41d840911a52486676865d19dd0f561ea8a34915b4bc41b188ad08c106860f6803b00720682333c0090cce44aa48fca1d13e602b452f49138c42141a488c74d2539236602188d8921f0c8c8f1490d87b218da2e9c5d31275242e2c8907e9203064412e48ff867a089245fc00f03ba22fa397c72f0cd22a3a333c6550ccd0b1e163825c91f717ec74546418b9e190247cc62b09b123a6a2693df044a4f8c10f422d844a08b410f46b586ea23a435a850a91c7238c8d848f7845e0e3c953935091eb172ca2948f3a33e23c493e8695250923c6348869b24fd23b60c29388842b443410a850c91d715c42b78b1491d31584764837480ff00840e9807e8c23161c30848e780fa15a2472c49b0a0e0174a2448e3a12a12d48c148e1873a153c25087350fc21cda284c1430b3e1424a1947b9830a1ee246eca5d08ee294a2fcc39b25b507de30c85f903ed236e302822091a753ac42448d18ca2232e03e843a9187230c46548cf988e10ea465c96f15c9231e2918d04918725bc461414f82ae053c01048c3864e2b4a460d42d1a7e1afc69d48bf855a175c10948bd949e11dc52b48bb8a9e52d245cca4114e20bb453248b785460c7245acd7b084a106c90148ad8aa201fa453d44d10d64d1a41dc01d09462a3a410c33b03b62e12236c14708d9074e04a81d2900b148c6d647e18cd61b5a38ec523164903162b680c48cfb0aa40e4466d887617742ea86ea839715b42b78c02818b15bc6fc40a7818a06dc4ed89cf014e1684336913903961cf2155c5230555031606289f2895310cc254844a83974f3ca9683b1108608bc0c08b55269a072407e81ca8a6f12041e9446d827a0082155c4850ade1afc32e93c1112e226444d8831103620d42d485450a861144a8688c2814f273c33682ab08da287433682fb14ca19b4155853716aa03f49a68095004200fc04080eb018a27cc2c982fb1f3a136c45d8a55145219f43628851105e230c2a480a714bd19f652a871d14dd14de33682fb14ca03144f98593167229c429b8a2888db042419c82f50ff60254010814702d90ff62c884772929029e2c9817d015a11dc2199495109e21449ae87e3102e11bc2368499014e19fc33e83e707c61f8440283fc8ea7164423b889e8cdb03145208553837227ca1eac477146d0b264109494818b167c456839b018a0ee411792f1035e02fc0a9809d1e0606620a6c54300d1031645683d50b3e0ecc0d7814d1f621a2406282c9107503161d98e45073603145be800d121a4cd21efc67b16390b262cf83b3035e053472281831c8606445be9355266a154c16443d5939e0f542d08745092218fc45389f887ab22b42d083d51f3a37841d0836123ae167c50e8a3314821d14537828f07be0cec514866d041a29c2336c1830b164d3467f86b1081219ac70343df8cda0e6c1ef466d8cda19dc51291cb23fe0f041918a1e8cdb060c2c5934d19fe1ac4204866d1c0d17263a985c8915b22b4458ca41115f06ec4ed48ad8d12273a3bcc1db263e09843958a62847f0dd411f808b1092173c3bc41cb83964d040454239802e002c09040df803a037c11c48ab998a0b3c42448a98a4a1b1438848a587721162451c52319ad074e04e802083a307440e9883c914319eca1341798cd619a40bc48938cf6186a43fc73d26c10d7e1dc822f0736210c43f88b706be099472492f090ff04e407e887e8f3b1e7474048038a5e200a431c35716f911361f1844c90c30c9422d485f891e2682352c3a50d49210e1cd8f1e908350bc44640db812a036a41ec751102520ee1d99518902b197432f8cca8557041c04e933482671c6c155412d826604b235ec1330d79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d65998aa316562b0c59a8b1d0b2e1f6c23c827515a110f61df887301022c5c5998b2b1586165c3308b1d08f209d456887db166a517c2bd88cc876f125c23242e1930a0582162c1c501ad0906332945f125622620a5c3a50419034e58b8b01139e2ccc0698b2f04821dd40a58ad117022a241be828f163a2bcc19293c30fe221e442b8d7685331b8c8e3414b8eea475c5688b2b0eea0edc99c88110b3a06bc0a581c5016a00848eb80c904760a3c1ef8ab303ba2674883826101ae1cfc39585b7238a219c8d785f7232e147c2e24251905e18b20b8c59502e109064e782411601093e24186330d4109065c08a89036a2a8a0c8c32d05c1034e4e78b2f01a606443ba824115fe2b3c4918775159e2c4c38f8955074a2c4c55f86650af622643d7843d0d4e47a2120cb2f01a61dd40c8824115ee2adc2d18ac484832c5c59780d303221c7c3398ac30eea093c1bf8917113221e43d7865d0eea16140648ad1074a13a41ef8fe70481093e1bf89171132206c32e857b049e2b2c53c80892055093e1bf891711321ebc32e89d9053210f20c8cb33139e064458b41b3864a251a0c8cb01032219845614191966a1dd4561837b05222b441d283df049e0644a1380a926720edc0d9419184561edc3da87ab10ea09440c8829981122a02127cad1074a11649a683b701020dec56894710f561fb443b89470322267a0d9c37b15122bcc0448325033f0a64a3840d3965e27e406989cb138a27044da857b07d2226440d89b10e3e254c41583a70ee226f41cb8329010240ac4e340d393f22cbc0698b1315ee2ae454b865f052206d41d38a7f0b0a1dc456c83970f8a040c1948b0f010215dc17686bf03661924114822b064a2b245558ae90176101a069c9f9165e093c49c8abf1542274c567858515fe0e9c332837f0af6517c44b88990f96206c58d843301a611cc2288081033e4c341cb80eb15be1b0419382c481a71c7c57f83a728be2c6c2cc88910f0e16140be857b2856144c557887102062b7c2cf84e50f122bbc36d829b076a07ec18e8127034e02a4069827f10160d6c2e34939960227e438f895315860a442bd83e9140e2262127c92304ce15ec1278aff157e2a844e989390cca1a9e1068efd15be22641cb87af152a0ca2127c24f156e168ea2f889910f21a9a127c71f12a615ec1d2837f07d2226444e87af10f21fd49e189d90b461c7c4a98585049e2a622d1c5a3036a2a022d1ca8d0b4629ca127c17d15760906a38824f03220204120819f072e2b6a4fcc9f9162d11362ba843308ea11324fccb3515462ccc5808ac3074e06d4544934d010219841488b1d142e2b8c3e28b250aea40ac40b887713f1285e1bd866105220c9c1e187f1140f21e44fccf2f02c1248e4fc892315fd27e6147828d156d27d6193847085330a6423849d395fe06d454349c3937e2c72235c595086611d4235459f874e05f414e878882a7167c0a949bf88f2166413a49bb838a09824dcc2590441269e1ad823513b924164d3840082070e5c48281031016067a3edc73b0fb526c614889b8935f0e7439c8e651d010b361668e80935b0e7433585fd0e7126ae90a842324e526a617480d4934f115c4d0467d845e0ed433e49a5884648b24d0c627289a0a0a4cfcaeb064a2be24cec0c907be4722439c50f1545215e3198b0a8d4f064457c43cd8dc6215a184c38d079905466b783f71ad504564088873016a0c24353811506b2025c40581512511266e3d78252932f2f6c1488bc0932b097c74c873893270ea4180498b88ee262a4c8d2351c41263e2ea89e693171214705498988ee0d224c3c2351155101605e8ec11022178c2a685590296258420249798dc631622efc5a10bbd170605e898285ef02f44bc4217817a0ecc1c7822f224617047d2898726824cfc17b821711dd260e1db89830355261e05e8e510bc5260e408814b1016033a4c0cdb328be32c21edc58f07b521fe23f8b8890df044c58b44f7a6d607141ce934109ed044e08989ce90ab19846e4449189224a2a38ec8d110aa10ea08bc5911b69044e08b859f1d82044a08bcaa303722c044e7811310fe164c2b7896f21ba4d340408ac3166612143308117102e21ba08bd0dd10a216a438e8ab307ae045a43fc1b91602044c1d885a110fe25ba437c86f163925f65e586651855088e0fd822292f7402c51f48ab876a4fb2047c22f011d215611b8280901b02dc05d8020822f4d341d89519022e0d0c45583b12a320414a9180bb050609fc31482370d0104161c892d9020a202a3d8c4850fa914ee33d828d0a751b461d486d08eaf0aac5044565870e0224288c661095512be044843308ee0dde3608376895712143f487b128e1044e58b811315a10d9ea0a84ab2781044e1b3897b095e3ec40548b33139e167c2888b25101a2cd40898b1d15c619ec2b2890a895f2ccc2428aa30b26273c4bd84af21ba2b0c58e8275851a08ac1d684330cf609d2257cb33090a2cd425784dd95860f7c26e44af966a2ccc55189cf12f63cec5928b1d0cba12142c9856f015a252c4118757102e4bac42a9415278212bc2d447e98ade20d43f494fe92f70d9c4b78b33163a19ec2c88fb10152186c3ab8855090a15bc7f485a892ef148444f49718a7a304a4b7caa312db06dc544496b8a4e16a24b4c661175925963328e3692bb11dc2428b9692b3) (ReplayFast.packedGroup 6 0x34a497c51d0a462e6a495cce30dc632aa492cdfb0dc63602255c9250956437445644ab89562492493c4770b5124960dd8a890f8a2c5c58e8b350b122c92491c5911731169e2c785a6895706ec4378b1715862a245998b2b06f61f14330934d164a020428a84aa922f385c33d8e3686e74c0c3fd809701220dca48ac811021a23de0a1816e812b025450e48bf8dc610fa04aca29012a273c11e88ae90ef1474533409d8a4e148c6ef4095915e027443b8095067627fa04ec8772606153497b809d14e122061458a0890ef27343e289c7139216244e2409d942228cc4978a54812b04243fd809d012a09940b643e9a0460fa243ac037019d1c2e14e83a91dbe51a2275c6c10e162204441882525d613aa439c3ad258d1f4e1d587d91d991ede09d8eb68f0b15dc1db476986b24fd2007c00f0016058a312c429085a26aa244c00d0911171e15891fe88df0cdc83b836325c910f662f843d190d093e41c86d4845324d42b441a782ea0b6c0b741938b964cfc4f3408f8b0e26ba000c0010326069c04791f51911064e3db8001034e023c0c9833926660f441c58c888327069c614824f0126020486e8bab1c0215f47728e331b1a2d041ce8d6307060a7419185c71c3e161c23787391c2218943b48d2b10420324056950f112638a4411852b0efe08a40c98e8901d633340654769845e3434740446f834e43745d58d630646020414e85c71c3e161c1c18e010afa38cc32a8e112056205c40f87d30f0a0eac0c98e2901d614ac24d84d0849f069c237824f29260cf4644446f86720f443bc8c88849f069c895839d049e08bc1d88d0d11ee09740e4800f117e0ab49a08924849f36346b18323053a069c69590dd1756358c1c186551c0215f4719823b1c2218944108433015a11e4237882326ba1f2440b88750bee40aca0a824f03161da415e48678bee379445447b7834e00043db839d1486371a408d0bb05ea237a1b9c2650a9e15340d781ad06c202e446f837301d11dbe8be814110220cbc3b748578a56126c22c4781a04e1e02415c9a127091e0610884d085df14c497e42738f022eaa0d3ce33011e069c1c98b2f1a1a32220d3cc89165e023c1c9833d14423ae41e483a1105608f45a08ce9185234ac6c68bab051a08ac1c380c910423844312917b1e8202b4552827305de069a415c08f07262cbc19e8a21019220846748d631a563634146832322f51cb61c3872c904338e469547db8732291a3dec62d15ea17da3acc51f0eb11ede1de808e833f0dec0cf46718c023584338476ba95a0c720d0c39f0b16521c0d044598a1242ea114c7c90ed608a422c42a786c20da415385f08f0306d461446a78f921a9a3b7c0b509ca05b2353c7ed08e11a8619a891c85c70cbc171408f811e380222fc52b02dd01fe04d88df08be04fc03f434f86760d3a0cdc39b1086026c0cc80cf01fa2032083c10703351926218816c869f0d3c07f870c8c2f024c236817488c31d14230408f811e371a2fbc3831d61171e1c187bd0d8a1e020d9c7bd210218b2047c2c70366171c71a8e330bee023c61485c58bc602f409c813f038a033a047c22f06fe245c44b87cb0c2e168c6c685c506fe3cec271808f1c3e358c0e786c7057f0c8415f46178ffa17122d1c1fb1d4e17d419a85a28bef38d47198d2b13b238422e3c1b30ce627ec719874319d213de14891c285c70a8c171446b81021fea0d9ce33058e06cc23585c71852178c1dc80bd027204fc27b45c7a1ba17160da8baa8b4702ec05b8617004111ae695828f0e8a3844064876e88b30e744ca434f845e11621a6c0f308d5092e0568892836738cc1638e1104960d34674857d08f210cc1488661011211440da881f0fea1ecc736834f185239e40d98d8c869b33a43308bab0b164d345aa93030f5a0d322ccc327128d092e23c84331a5633a41bd86610b322eac2be8089049611422ccc661269a1eb40408e1f28e215d448a434d810203ac6b18e1f05220d3222dc32708b5139607f810d004111ae362871288cb162c98187ad08c333fca8d86b088b32084230443d851e31221dfc52b21150e2e1b18361067641da163c001139d09d631f8984824b160c39d85bc81a718cc95f4001824a034c1de8b2f04ea068c0e087910ec22ccc58b85ef0eea143c5448ad1166a0f7c32e838b122e226443c824f000109d61df838f17022a2458b8b3315462c742be843d166a19741c5827510461164891822f063e245c44b88990f96206c815808103160b1c12e8ae3039e541a22cc59915a202b44a5443d963a166423c84330fb61ae439d8ad10caa10e41ef80ad129a11bca0c9414877f2ccc58b8459166a2b0c58e857b0712245c44c881b087a020404483bf151111663ed8aa31586270c568443d92a640aa13ad2eb07d904960698b2f024a2e045448b2b16662c5c58e859504ea1e543ba85ef01522cd4493894a84eb2cac1c78b1716662e045448b1d0afa2a8c21e8b350cba0fb4448889711324d743e88755103640ac04081610c6611ac28f827507be2b8c1638ad0887b2a8c5958b330fb6350c56880c9075e0f7c0ae8af30dda04c437190ea84eb1b041d5871115e60c7ca93412581a62cbc13a8b170bde1dd42878b3315862c745448ad1166a11e41c583df024909d60698b2f162e10f413a857b0e3e2ccc5448ac3163a254c1f680891199)) (q (ReplayFast.packedGroup 6 0xabca96808306560c24129432b8a360582184c103185a0abca9688c702060c240818c0a861315945a24253855e044ca96809482272f3c081c2530206044c3e281b91b9a32e46d58d950a7a36d2129c9b10227040c2d287c503460abc2d081130482094c43782d10a660e24595425387620cac338830882271f1449c82af0b42094c4638339071a06dc0898a548b4b06dc54481030e49094e19c867107a1040e08181b904a608f458042539362040e0d182af0b42094c1208de912da162c3e285a50f3e2554081815d0dda0b4429980bb155a503c87081a520f116964e782538b420ce42d28253055e54b4463823d1081094e0db81a30b421ca453b879f12aa1f140ae86ed156a2af4451853304a51ca60db823d16b516962d283610f19101e19d82a303f63a9c49681e1004202dc11a840688f70e5c19d847b00a2515a23dc33b072e0a8c753847b125a1ca4010481599be205467048e192423342324c32f0c9122de9758dcb0e4e3732451c51d11451f6e60b8515183d19c672d874088f7061c4c340c187321d143ed86710e6902fe05f80c108f5138686591b509c24732450c48516651fee10488b683fb07f403047578ae615bc53f463ba7064e3a308c415249912c626d86ed281e168429982d125690a1611b8284861b1ddc186828288d7351423586910d2a4a62235d2a30d364a6a186c27f26824cfc313830c87d308bc1ca863a8483020c04a8240875b12141f4424192de09043e28aa309b60b442d085330f3e0e260ae86ed15e6094e0988f8e84832a8c04bc1b91601020e04b80831296025461181b714ce090412984e3174d094e1c68b2715061f1486e8b1f16220aac5944241984609043928c23036e090411e8ba684832af45938b11137e2c6204bc0831296025404b846a82270eb40be89db142204243fd822b0102090204bc1130672168462b8389036e094c0898339012e0e3425883d107920e2c5a944b1871206dc12981130672025c5d781b716b606dc4df8b9884a70e240db8113071a276c11e82fb0ff6020453781b713b6029c25882530ead12c60538a0f137e29721c4c3890e4a044a1c4c9f302260ce41c6838907a20f241c58bbe8713044c19c8611012e2d146168bcf1836148c2b2424194e2238438a83890cca0902235c083129612c443781b717260ce411e809708d521060db85db875a164c5d78ba11732148c05688a108fe19ec2ed453b836e276a235ca5114a6275449b846b04a5025e08480970ff512c604a8c0a87ab30b45e7853b18250f4e609867b18590bd625881748537148c60b425384560a3442087268483224444c86f10f5e0a6c5dc82528107020c4a5809505ea0f4c1ea81b914ce06ec59f84e3047a1fec5e4824118410f560dc8a9c87a7025404182f515f62fd453383d31b8206dc5bb84e308c632d47be853d1b5d0f4e11e81b716ed0bd60418095180a06e46d2424181020902041c0830372020c17a87c513690bd60418593012a06dc5bd886f072e04240cc83d312d627241cb886f0212066411e82f507aa1f9c4058513028e05840b6848106761f5461943d58102281451c897b0cca148c44d83d50fd125ae1cb886f0212066417a8a351016051c0b6833b18b90f4e1cb886f02120664040823d147e36a46dd84e302c212041e98851102e4bac2268980810725ac4a5809501061f144cf4083837627044de8f71138a270c04149c590de0e5c0848199138a271c4e4c09b014d271e1cb8109033202041d282f5138e202c0a3816d063e0cec2748bb31eb62f1a4e3c9e113da3d2c4ef49c5872e04240cc82f5180627a417684e3101622745e281470fea05b418f847093872cf42c48b3a938330bc4dec955133d26d60db8b7a936306dc0dc8b7a935f01d4010499f83762d124cec5730ada2cf24aec95d171d26560dc8b4491af121446b496b812a2fea4aac23d10dd254e4a9828f05162f2a4a9cbf7051a2f0a4a5c8c719e9192608486490ff5231e5688095118e2f7c0db894b05f62d924a5ca1d17be06dc5b289398672168449c85311f8124e619c8109266a025e0b68091012e11b2392c5a10e49231e49c8ad1012a231c0dc81bb166e118c5eb8bd30b122f52463cbd1036e2d7450987c509c6231c6808c910a7a340a49ccad1012a34bc5ef81b7047a2d9223dc4e502ed025604a847b127233d47268d0a927311ec56848a1851a22823ddc5d71d0d11ee23d87bb1272252c65191f518a9252e6aa8d670a7635a41c98eb918a924e623d8ae2903b1b8c69948118d6e0ab23ddc47b012a35022edc81d0f7511ee04a847b129639343b78d730b4236d42ed86ed1b861b8c3a28dcb019224e22edc8111bc20d841ab85db18c5253628e8c80929711ec04a8e4d1481251e3718a32903b20d440e92e70b511546a4a8b9488f7025423d8b008a2f19ec6da447b87664b9455940d38b2211ec4b5409581a602541de85a10e8a15440dd8d550a2e2dac03f8464917f0c9445f455181a62b8a28bc5170b222dac6a98d5f1ad201fc23b8ca30faa146c6a6451789722daa03fc5170fca210c07e855100fd034e04a80d303762b441b98b6490ff0fdc92b40d381a60252255c95d10fd034e1de85a109560dcc3b7874503762ebc5b680d3174e1bb437180c9173224e633d92d481a70dcc5d788111bc203245cc836106ae19ec2ed8b870c7e) (ReplayFast.packedGroup 6 0x35cc3508c62874b06ec17fc58f03e20244419808317262dac5b684b10ade39e428e83bd09ed07c60f8809110ae168417f83a519c637ec17b82f11c5a262c08386a31ca61cb21d2c1f1070f02440dd82ff906608fe42b8ba683e311fc2d081f119de32e417b82fe83e311fc25884d3047e022404a829d070e15cc0bd82eb09b61bb42c781f105fe34bc70b83a9045611dc191851d0dc616a41d6884e85ff025423f84b10ae605ec17584db0dda0e4c75c80c9074a040a0f8c29d0b1e256c6da8d0b06461474371847708660ea411585a9109e214442987d1104a1bc440b875505fe152438b84510e1e07c427383f709e508fe04a847f096215cc0bd82eb09b61bb47028dab1a2a0e4c492851d1d72380c064823f1be5134e2d082f6896302444198b7b0a3a14c223fc1bb077a163c17580911066020c5c98b6b0ade147437184b10ade178c0938b99108e11dc22ace130fad101604a895f1abd0eb63788f63067a323a1d2c51d0dc631e4646823f87520a742c7847f0cf616a47fe88511dbe3102095c1bb174d041e68586891a4d040e68583931d723132048c10301222992081c091020e04ac048810314ce163c28a823f012a0e9459c836c874b040c0488a6716aa03ac11f80950a2a0e362c7856d16720c862ac85a8847f14542c78083167208fc190836d913e29c2190c083194635546a9853d1ad108fe1dc81830e322d542c5836d073e277411a823e820f0244081810714ce42ec7ab91d70bc202541de832114e1041e1de856d0122040c2c78515020e2ce42d4885125d622e428a856d0b1e2ce42d48851105e2d540758fd4864328745008d57146504ae3448a40820f020c514409181220e3408184b902550246048838d020612e471e810719c638bc706853d1bf5041e083809506420e946da8e17075a00946c143a5820e02543a98dcd07223ae464743219b5633447028df3075a00941904091871a040c083809509722d5492a934d01d603f404888df04ca4f942b68dc31b5616246da438d820612e41c684051c4a33747048df91c7a14f21c6c103020e025425c83a5114610141c68cd4874b11540818107012a12e420283db1c7a0a2c1d2856d0b1a134c1068e1689a715b4269458d841a38122c4c3fd0ab3241c7ea44558206041c25c840508aa345c68985891a49115668d8d15131234ba202c3bd02060f3604185a108c10e36677875319a10c866c0853d1b2104e6115828b06f20c8435384710e261fb435d87ab1a6a2122083cec10bc602f42a68559027e04e44058961020e008214ac6c5079909461d28b648207040c532810317160e3422a88b10d12299c2c78497080a025407980690b1a0a5446e82508b1b22c43448a67012a16342c7825108ee0b54517458d85aa28b2202c103071a22c43448a67092e11540418a2901e601a45388103080a22c21c6c10313b5045e28e83ac8207040c08b81bb071a156e6de86891c310e3608b81bb0206136c095cdf91b7a337471e8e090a7a38941c98eb918fd045e5d081039716040c0dd811702560e3434483db19c637ec706882908ee1dfc4288e3d0b510e3634480831abd094628a838c825704ac28a868907b6094442885d90b5104ae28a868907b602542f180bd1cf2049c06a84730b52213c412812b0106207208bc0831b5632e46a08829022e36d43bf847710a236542d4410382061a245d385150a632e4c5ad8b990a7a2ec41c98eb916a512ae3718b6c82072e2c255810323ae2e9c97b858d01062dac28a84f797262d6c5bd8b9916ca134e23b85a910b61fd44fa4103971612ac491808316d6148c08144b18b1e040e5c98b5b16da2dec5cc8b65064211dc081847089573d5c05e8ba712462e2c28a80d5019e11cc04085a910a2205c5c98b99089a2e1a22ac51514ce1a244584405872634344ff43cd86463b321d6c32307990e362d4825110a103b628a80ec87130a2c10643738a2a227a16ac29d06461ef2081c4550b5102fe1458b468107020c2b9856d0ade02fc53f87c5161d030619c93f8817f020c2b593030ade2562041c083017e273a041c0bf02062a8c05f82af0482020c0608405125103062d080830e8a02fc43780c10f8a12c459540c18b42020c3a280bf10de0b5442588ad15f6147406042d5915a12c46e1411389562572060c3db107a16a442888b7071102fe05f82af02260254760855b0a9a155c05e8373077237840c180830182144c1c681bb125e044497c84d305960b541ba82350f02033a1c6c2af012a0ee46f0894c871332e40dd8b5a81830abc0898095017e0ee46f08ec10a9a0f6c05e83730106168406083ad07120e34246cdab03762e4a1c4ccb903760e245ab43ad9b9a06ec5d8438d8a7a1ec470a438983760eb45ac4113820602fc1c487c5071a044a1eacc2b17f2198427b438d8a261f9c60a411382260e2411e8103185e302c08189708713040c041832b933e2fea129c00f204e4df405240bf86564c0c2a6823d01060abc12980950772378405f8cad10ee16843a08389167249ea1c4c5a1091902fe19587c5055e094c04a93030a9a0ee49788de10b4214c405f432b9162020e1578083048237a45594253820627ca041c38d055e0ce4129808286131cf438440838206020c157952d07aa231a041c339071a0abc0418253a7f20252041c083020608f461740839c9a))) (q (q (ReplayFast.packedGroup 6 0x6dc1d18b691b1e2e940f88b60874705f41d18b6a875b14ac24d81771a62133a1d1c38117262d945b6866104560a34191829d1e4a1ea21c4c0d3036e021404e82fb16a50e1e30580068627149c243858f11120bfa069c0d3010a1684184831286db1cf47f740d38122034c6164321844e087c311937300ae255a069c0d3013a02141c9838907020bec04885a1168a2f7c0bd822b051a0c4c19e8a210f1a2fbc1d08323053a3c943b687af0e5a302a189c091177d034e0428393012234345df409d813a034c66e412b89020582069c0d3010619dc095809d0b421b14339873d11c24b3a069c0d3269a02045aa80eb013a33442608cc68257027409540d381a606dc04e8b5a81a710bc04ec09d01a629920a6c14d113d0bd62b6858f06410ab61998174850f0f4c5ef40d3813a293404e85230122020c14382ad01a6164c306836c81a715b45138a252062226c41a80d314450a1e143809d16aa03ac9a6808109822952156c9e313e2201c4f54287813a024429d89f284930a1c7a3824920210a1e8978f1d2359090e156831283ab035c06a80c585ea05da04ec09d018a021404885a10e7a1c245df8593191e32343d88c74818b0a1c2c980850106090c0d08b55269a03ac04081d5018a31d41f083871c4613046f543878b52214440b8661089e31fc1f18c6e83ab4d345aa81d5067a087c11382051219090e14381b7050e02141c98b531a1a090a143c08507260244041838716aa4d345f580eb0102302c2738c1712660a1a1c3c091010a0e4c1c38a21177d0e1e0418091133a2fac60d8bef06460a745a28c2d0bee1f3441a83ad18250afe71283fd1b210a1e1c0856f0cc2121428885a910a2205c41784510a8e12ec5eb8d0d1775090e2ed8b64810b021465c8085070e090c14382bf111e21da15fc52314710a1e0428243050e28fc51a853d146d0a1e0428243070e4d3404887ad16aa28d451c80eb010213040b04243810a0e1c0488287057e090c0b083a3111e36521d1d45f1132206c44d88350cca112c24087d50fd2164c040884d17e5090e15f8287010a02441218161129a3db215fc287010a024404181611a6e201c6d04287812202141d18287057e0e1c04185a102c2114c4478dba88a734fc25383e30d8a19dc3a0923c87470a1c042838701221eb45aa934d01d602041d18160850f02141c3809101062fc469b8da90b260e040d087ad16aa4d347d08da31b2a03ac0ea86c518ba0a1c6b68323053a0b043e68835107a16a21fec6c506461f4a15fc08301220e1c04282bf02c237343d68b55269a03ac04083a3898236f215fcbf11a6e36a46d281a10f5a2d549a68fa11b4603ac0ea8fd5105a1f441d58d6d050e31720e5c4810395090e2c7859317e9072e28d87d4826b199442a4085837210bc0dc8091010a27ca07ac14925f902160dc8387039602441c4808501ea114c09a8161100e303209ac091096204d404240f5810602441c381cb096213cc1c4808528be22743fa889b106a226440d88970f9619941bd813d0292051c405884d0cee03d45f686c107460a741ea82bf0f12090c72f4135a8be226c41a88991036199407ac44b02c102161c484f3070e12c40e584db0122020c1fe84530cee3d5460c86c502c20f8c04280810982434407880f5008604d40314085890223f42b78085019d114e085845e87fb024427988fd07120e1c258856f039604f40a3880b109a30647aa80d702c2033c23980858152304421983fd109e21449ae8817105e114c4858613010913de4fb945e889712042b783e30a6e151422544f383720e1c5aa934d010203ac3d684b10122306c273cc01098315bc24083e30a42130442885a90a8a150c2e844c1902e20bc2f244b18372024460544af8a820f5224cc1d516a90fe696e859887ab0e8c8b743cd8cbe38120e5c1b9070e02442d081cb0f5a1d0c33983cd185a0a4432f91c2879b0f5460441cb837202441e681cb07f2226c41a8498879b0f341c34499895e126460d44af8396301c3ed83a5181d126680a88d70b5214546114223866a088a248c6c71b324f2c260447f901a033a1fccc2d0e4e30ba06ec52b2659021e0ba80dd0245021621986c507c611342e183f9089612dc043808501e21d4432d86630932204a0f8c17d026207c223bc3ab0fb20bfa217c091179d0e260488388880b254c4cb43ad8b2210ba1d2c591124d0e260418bea870f02441c38b7b036e2fea1c3c1b906550dde09181850ec9055628481548257020c651409186ee04ac04887ad0c0e0bec2d087430ce62ce42484377825622c41d9894906030cf44ff42ff86461b8c3ac425188660dda0f8c3a9053a163c191851d0dc61c2c1808549107d04ae048885703e204ac1d28387025707c40958091010611dc04a82510b1e15c41c48405075a0bfc6da43899b020eb46d54251837602440958477012a15c441984b116ca2d6c128838888ef07c409580831cf210162c785711a66360c6c082ff88ee0f720f8c1f10256024442b883301062e9c2028ce31bf612bc70641f1825607c408b809483e302f4095808301aa11cc0f882ff022e328a17fc58f0a3a1f520f8c1171aa504ae048885703e20bfc09583a59b160eb46e1412b812220cc42b812b05ff07c404885a105fe0bdc1d283ad1b0232ac67e851d0aca363a1d6c33312390e9604881f1074a) (ReplayFast.packedGroup 6 0x4dc4421812b04ca025406d80eb01da22f42b8805b010a029c03f40db81b64cd2095c05b14aa04ac02d8a55010a4dc402d8a650396021402d80a70692299a168c05b14810b2602c805d27c909961af80848397072c0418a7113b6290459c89cf16aa03ac26d82fb047a38f453282f51451072e04181cb14cd09061488a10847f0604084832f28ae014445542178cf631e20f8c58f06e5074e19a87b703a605146a441cb90de029c042407f80fe299a0d5c623063106661f184f6828306d460d41398dc635ca08bd38705f201640d5411584ca06b206fd387012f0164067408380b621bc59585a101061cf402d809701be25b444a824115c6037c02d85a101061cf404b8895162e0e4408a8a210746164c55888a107b9045602d80df0106090443781151e762b4409c811715e504e657881f115810456a0786ed0b4219dc1688533057e1b04958408380b621bc595809701be016c4b690dd010604541eb8b1715c62ccc579856f090a115208ac05b1565025e02d809701bf04540a081390592016c43780df1d82178c2e0854d042e20e49f380832825037e02d83b30482177c1c8871916aa437472c88ed01be193c469413980b62a8c0a085a102720bdc04a41398b420bdc09c41418592045402d886f03323b0405e85e30a9a05044c187e51072020ca098b550395066608a814100b609040cc823f10de168416885330e8219dc95986c1166908fe02d82410b424374230411580b604542698aa2822b016c551805b0332045411f81050e42168424542efa81e2caa11fc1150273016c1e9823f076621bc2d083930f1a0c7c5688b3316560f7c43785a7162e2c7428e83a5106a213c3eb935d0c362acc0548a2127ca2bcca078127053a264a08ac05b02823cec08a83d3162e2ccc56884dd1669045602d8f3b16020454437934d16aa020407582ef159a2af409c8aec85df016c08a824110de16843a283411186503c73442c980b62a8a0e5c05b166a2c5c02d886f15862cac0e58b0a855705ec385423f8eae21bc2d3886f16560f7459a419984820254548414180b605040dd8b008283016c5444107803a0662081c22f076a071c0e480b70176084418240d3820e2f7a03fc58f07b9016e02d808500fe0e3c0b08eb918dd01fe11f805b80fe02142d0805b0b8a034c1c791d52a5a0db40db8c2d17de0aac5f5405b81a601fc2d0805b02061cf438481b7177d040e069805b00fe040c24381b702810aae0db86330a4e15cc1c18323053a0c4c4338c231836161c295849b05361aec38888830f920b0407584d08537161c2674141810a47545f785a101920a1c5df833d266e1c241c58beb0916243a081c07f036e30b202dc527010a034c8ea838f077a01fc2b985a10d120ecc3618eb901920f6c376878d0e7a016c31f831f0206323424386330b52214c3aa87110d76122c9e4927f04da4582069c5d90b421d1403f8573031202140dd81b70656372c0698633028235cc191829d0626219c6e188570ab505060a0848b0c7e4a0a11fc07f0376367a0ccc33b09ca1c320a0d1d702821a84177414d865e2192089cf8b07823f7a03fc11300fe02142d0814d0e7a1c249b083630ff90536089807f0b421cf43848b528227021486e8baf03320534042807f21ba044c06491d50b422d945b68b99064619ec5a9833d0916478a0ccc08500fe43745b5933306c2112c5a9414d80fe02141c78d0d21ba2d4a0a5c691235101fe042807f047e43743f284e303364dc42b5814b05360aac2c9814d1b7237246d38d99113620d429b8d9a829b164c0be808521ba026c271819b26e21f942b5839b03320a6c0758367090a05341648ebf1122226c9ae8835049620142d442c9890a164c6d98dbb0592092a0a6c4851a12341438a865d1d7e05344488899103612a468143678b2636a46d1845b1b250aae03f8085047e43749b8839b02962fe45f8890317ed0a6e69b8be11a7e34f469d894b1a7219742c9817d090a10cc1258823102e4bac1b385ea829708fc042809b0736066407593710336138c86e807f0b4206e422f814b1856305c60386c705361d1c33b8453029a110c81b414b810a4374271819b26e20e6c22f81b90fca15ac23782ab185e0a3c0a542ab97ae0aac5ee446f98122f4c4a0828f0419117e0dc8be317ce2fa44a589d917c911562c9851d08aa0eaa11fc23f16f50c26049822f075a11b44f292e0847f265403fc23f010a01fc5bd423f810a01fc5d780850b8a01fc064811301a6168424687450612117c11f808500fe248c2e285510efa2d92184c56f010a01fc4918973010a01fc49185c501a6213c184935d22fa02a45cc889316c9117e18491d7174d116e243897688a715dc24841cb8b1e072a225c46f1fe50b361b482cc874b15bc1d243d586f20f52217c10908f507f605d81fc87d3144c31243e186f2116a1e9c5f3058d0eb604c83e8830b061433e43a391d60b1a120c2af0481039e073881087431c643974389830a20ea06fc18501bd0c8638d89088613216c3fa8b7b06f22d945b6828f07a9034e2e28094813b4d14286409187ee2832042c0d3012202140db8bce810b034c042809d05f62d6a069c0d3036e0c2200fc01f01f10c260428309013a0bec4ed4309810a16841c483090712021419e80d3013a0bec04185a10726161c3c68a2127f20e8419081cf075a)) (q (ReplayFast.packedGroup 6 0x40a150c05b000214bc3768bef0dc6304c48285ed18010a7e14f83e10fe221e40da8c13058630020a0c241052a05040b8cba7036a308a0a0c141054205c415acb4517420ff45b685a316a505c619381b502f6306c6098c0b0c5a15e43de8433105a0d4c0b842a196ca0a7e0da8bde82830f843f687f1105e21e40a08b9905862e1a0a0c62d02810a566168289836a2eba120c05b0002152c66985c50dda4e1c120852f04ca0a247068de31a4e0a2e1618a1507c10a26064828919fa34441268d1a85130a3c1f087f10fde21e43aa82891afa0b0c6c142898dc60bfc15c91c684cb38b46f58d8f1c2a093637185ec84830de411e823f1c322e9c6c58d2701e61b1414784ae847f08fc5b68b6517420a3c0e5423f847e0f8467e82d51a3d08fe3f687ef105e1d543168d8705fe377a11ece2d1b1e388c16a8bae8207071c05d88090205088e60b81b517390826651805b000208242a58cd3044614bc6718b5b19560b5466e4223a70e335467186ed198e24ac2f64209979e06d45ad41f183e224443a691f10dfe4b020f8c6bb10b21d3494f870523e5074e1f481d31356107c91041d388563eca0e8c05b0cee171a099c05b1bcd031e0638c7d0d823142063c6bf0d8a314a060d0e3034a41ea03fc05714ce020c2c2848f22f1015e099839700ae03040998b6703a2031c0e9805700fe10bc17141d383a204cc5b3839700ae08bc11f807f018d074611e8133826628a20ccc577033104ce09982fb00ae020c0e98c6d01d6143c0e881f1070a1b040348d8718360a7419187c7075507c615f8c2e83a70bec39d86b90d6644e4a8d41d198da03ac1c88d0d05f6319c647806918fd04ce04181d30e3e1cfc42f8209026607c43718bef1b1e16141d381d10cde361c9b88caa841304cc09c81f18106136c09986ed03a61c7c39f86c125ae19dc2978643097a4ad20e9c133010629c402b88a513e61eb451983fd14c907461d38327117e01a44368d8f01d60a4496d839b1405072e14a8c5b07a904ce0e98083039604cc38f86770e7e334c19386c123fe0cd45df8a6f0106072c09986c103a60e9c19381d10e9e28420e9c083039604cc38f86770e7e23046e5858503a61c7c65c865f0ce64b3a0e9c39b25b603ac0348dbc839716143d6810b0a5e1cfc2dd855709a104ce099808319a6072c61781a103a62efa0e5c05719a6136c3c181cb177d04ce5378a65026607441d3832706f21b1428c824107861fbc3aa8b6f0e221b6c318863303e21cfc33b8c8f066a250a0f8c0830342074c63741d180ae020c26d8783039627fa099c1330f5a3732099cdbd03a21b1428c8dcd269a020c0d081d316aa03f41cf871900ae0ed42c284db030226cc4d389dd08ca25d413f8303026601e46348209094a15a41a585ad122253ac34041d380ae07ec1cf83b50b0a26cc4d38289267e4ecc11141d18106015c3c184db18c6072e1da8ec72696074a0ddc59702fa1c543c2417f80b638d20a8c05b191104fe02d8c28822b016c67440ed9ab622fc699405781062d9c02b8a28818f016c534407f8f8a016c51d807f14c1025602d8d6280ff016c45f8a3080af045402b808300fe03b40858d1e80af0454063805700fe02540418cd301da03ac085888102fd04ae91a865f0cba332208ac07f0106025409580ed8b0a1674986886325b5015e03f8095010616142878cd30b3a1c7c157839b056a4dc442192db002a04fc08a805700b203b40a88a6482ff0e1436084af1b0d05464a38327087d03b626d86ed0cee230409c917521da49bc26f92b102d6054417991fc812b2874063809514e1031e03f80830a1e290203fc0c700fe03b449f858502fe4dc41de8a0100fe03b449f820d0af629520bfc327077a2994034886d01d617e450040c780b627bc02d807f01da2b1c063817d070a1c5450c88b30d820c9c52c80ad26e22134505808104560a2c238820d0ee21fac3f6853f0cb21e1c3da86f10f561f240bf8873284e0a8414f824d025e19fc0e840c780b60abc38f867705622864530832707fa28c44fe80c714b20cd46a341b980b639d20dbc65f0cba32ba095c0eb00d103b650e80ed00fe04ac63680eb05f601a4532412b81da01fc1c28a3d025628e49b8884d14022814040822b28521c8a095c577147a16143fb8069113203ac3d7930d25b602041cd8a01140a08ac4464069892e146403440ed80b628ec4f782fb14c20ff451883af277227f206dc05b1a5501fe5388a1d00fe025653787ad14ca0c9c1f086c50a321fbc3aa87110c662932045c08b2001021614e83232a1d01fe03f809501b60bec0638595185e34bc7028e371c4a247c064817d122e021206dc0830e761c244ff40959b9a1eb404a40a780b6371a04ac0c70b2a2fec6858dbd1b56372c48f80c902fa145c042c4970aea10cc4498e89099501fe03f8db51c2e0bec15783ef0107016c535407f80fe4dc4704407f9b6a009460983fd1b05016e04189cf010a01fc02d88ae810b025403f805b010a06e41af89f2812b03b406d809500fe016c04280a714ce06ec4ed937114ca2ce40f840ed81b6025403f805b010a029c53381bb14e2276c5aa937101d629141c68a6481b701fc02d855280ff036c03f82d1010a03b48fa805b13fd03b602d81b713e501fe03f80db8106273a03fc07f00b6276a03fc2d100b6072c04280a714ce) (q (ReplayFast.packedGroup 6 0x4b942f7837b0122093449e8677023e0f7c0bdc4fb215d049e1d583b3042e4b943ca80a90bde0dec0488297024e34cc6aa8d690da22daa093c1270d120eac579829707020244115828d0eea03240938795015217bc1bd83a9053a0aac5d8891702f63d0455242ab87020244115828d0766085c97285ef0e2a1b04391824d112219dc7a28afc852f049c34483cd1585049e1e683ab0766085c97285ef06f6049c5ad8cab194633bc49583230d820a5c992412781220dec2f79313024e0ecc10b92e507560f34155879501520f4c7178ba70da2362a1e9c2170eea0eac064809106f617bc989812707664b941e682ab0cf60a343ca91b90c1e465c37691c707ee1b8c6be42ab9c1a360c70b8b991aaa335437183230e2a0aaa1e6c21723ea08221e1d1c70d3a4a3a126c01904990eae2ce92f70411085e04883c3042e1dd41d583b3022e032431f925b245a104463743c38c6631ba1d5c68904110d36280866d0ad109362c08795016a02e42ce818323ae126c2b4843b01f617742ea86eb084d034e9a6873e812302443ba8ad0812309343ba81a31a360d3426d84b901a62d9468a80911a210d363ba824d0a96344468d8d151a4e334c1f183f7270e349c67e86ed0dc6483a126c775069a347c2a58cd30eea14bc42b93870dda33f468d824d1a4d0d363ba8d1081230824669877507c60d3467e880f11060c942928633012222a469383a519e90d363ba92eb260a34bc41788170f920f8c2418cd30afa1dd42c18cfd1a361134a0a834d0caa33d47e586bb0316170a1d2c52d12290e8e0958cda873f23841cf866107990e7e4b28e0287372d5c32f8b90872f25445e2865f18110e364be8c0687172d644b48b8e870b08241c2833d06660dbc0c183b107160a044f384d50c461a140b0438b870a0cf40c1886b02c218fc342438587620d741e4437b8a1e020c76d850f0573000439e410980ae0424533814902d90ad615c82bf05220ad20f1c39506ea0fac0f1809906f50e0e47888f30d2e1a7c95b403d838a00f4010437b86b239021b9c4010eee4f7a1b6c3b50dce1fea02dc05b1d550d9e02d882086bf016c21e400180b600021a5c05b0e0d0ac602d82b08693016c4fd432b80b62a7a189c05b1a510c1602d89a28607016c71842ff80b637ba0dfc05b037d070602d81c085eb016c61242f380b63712171c05b165d0b5602d8b2c85a3016c67242c780b6312215fc05b18750ae602d8c5e856b016c64342a980b6383a150c05b1bf90a7e02d8ba8852b016c70d427380b6309a134c05b1c65099602d8e0084af2134085852f086205ba11fd29b16420a1a11ec641268906e67ac885c8227016c0dc8ec702260d640fd83b5058e0cd4a0f8315041b4d040a48c688373016c0dc809b00fe0b1a0dccec70372095c0fd82210c524c8a104c05b058d06e676385f503f608bc1da81b9017620240e282a906ea4cfc87993088373027c761940311aa077487985fb0441044e1178ed1265d040e006800b075a032a07ec3f708fa4912076c0fd0a96202a048c47d012102be1ab8798812b044c0b0406f85f24e1c033cf3702dd009e02d80ed004e019c0008d5d1746389c1939325112222743e887f5036a11c460e8d211cf2178c6c481b91e19019e01381030eea357c6938e2d1bc60a2c706402780b6050400080ed04761d0413481a3012a0c9c10482671cf2178c05e8ec103721bb484380cf0aae1534900804102d2059495a90b10a3e146401380670eba1dcc057806f0f02387a104c05b064e000471a8d2b09d238020a0c1030eea334c07686ed0282082411f877519a63d7c2cc87ef0eaa1fc443c82910b3a200c239823d04ca19841068c931bb109966c082ff1ba908f619384ab0eb22e1a104ccd3047a334c2a5852f270e09920a0c10319a61bb43ba854b1ace4e1c0a0410381da0a540818209036a304c605820d85220dec2be8479011219842198451103e1fd43d983f884130a445a283a70b321fc443c8b99172611e43308c93170d05c637685ec82070a7c5b540ed80b608247148209020638bc07682a1041205c43ba8cd30d4a09cc2bf820d051e349a139cb5f051e08342bd8b8c8413016c08182091c6a0824076810304e6334c2ce8bb10e7e1d8c15f42738412040c15c820902062ec2104c05b054203b4104826904964c9444e87f507c233a42e28d2a84d3016c139424b80b62eaa104c715054203b4081873f041205ec9928891112e227441887f50c5a0f840da824b19a61dd432182688497306c5ef852f18263004482851f10fd0826081873f0496334c321820884972d6c08182a10e7e03b45a28597056a14bc5cc8b93170e092c28f83f716ca241492b42b5968a0e9c1938ba1056a21b41478b64854338b415081031c6d0afe6c882d51c490ae60da8c2e8543016c07681031c662ebc9928897106218b444e87f5112205ec38a829519a61dd434582698fa20c9c1bc8d1f1b0e3d7c9e186e304d109060da8c2c84132e8445f8b6c81db040c6b48d5f00b6358c0818b6b053e334c34580ec8207016c000820902062dac120829f836a2faa120cd671abe152c66985c5270e1bb40a0cd3319ea03246a68d550dc619ec7f84103848205040b88241052a0a7c5cc8b45172616541258b6502062db423b8b8684970f843f9824a853f0a7c08181b50541040e02d80010a5e) (ReplayFast.packedGroup 6 0x404087880d12ae393a161c3b107a20f3c10482b3067a18fc6f8835b26c21dd479b82a905c10ace1e883b1079e08241ad833d0eea00941598e5101760aa431f82e085670f44104833d0c7e05bc29689050eea0b82154d383270908b60d18160841b25a41cd41fb8b9e4dea012c1fb004a3232044c6c10d8a3882012c2b307620aa41e4835906b600941068208804b0b0c89183b11a8600940448c4083f70ec40fd833114420d6c11694de804b0094104420d8ace0834a6f42c382a20ae475042c1a36e1a3c8dc42bf8b060002154c2a905670ccc10442a9a7f20d641c7839305510aae15582b3187e31ca159c65f0cba30da155ce03187a199464542a9876a0c540fd8c8d076a0c540fd8c41076a0c540fd951901132d4c63a8c8f011231e2150c3b524c90a7e1da876a853318542824297a042493c2249204852b16c4277428ba3a210448ec42658e6a1cdc19087e084a314a4213830f21d1072e1968e66811315fc04481ca815b0a1c63c80ad1899093e127842b08521842127c45d085a1064920417d82fa372a126c54f293908f62c189ac8347068c21588b4845325e464241d1868a0b7a0e5c65d119a0fb20ddc0ed1c59068e45a841f082a481a0ccc05b290505f628b8d0a82f7237c9ec417186de08a20a0c0271181034694a92c301a248f2095c8bb22f103c6296806996f22e9410480ed00d203c414f883305e903c603480ed077a14bc07888330f5a3cec3e2884d181e30aca158c071796359c040847304a103c6076852f00d2136c5a18b9719a6152c6c7938702e22e0a034c0ed09b60ef403480f10f5a14bc0a081110d9e0b92076c0ed175e06d46f58c2d04d22ccc07683bd09b6050466984db0dda152c9c38e1507ee363c19286e323be0cec64640ed84d204ac0bd85130412388c0be934d16aa03b4616417d892e04bc6b38b8102fa334c6c788bf1c6d05f65e58bff18560664603417b825609a41de8c2d1f121cfc9a68b5501da08220b8c6e302e104ae0c4817d0b2e03c4034812f16aa359c0758e031c460c9c1bc84970d8a15d470a9317086620b441b87e30eb60d4c16040699c6e2ebc0788597034604bc6b38327041201a412b8d8f02621b8c25e84ea80d32e041bf8d67064e19cc2c28677025601a445f81bb087e03ac6c786db261a4b6c218835906ae0c5c19a8c71086631da095c6c1064e37d466c812b0b3e47dc6c7833518f504be5b3820881e3165c0be829f05aa0004181871506fe03c498184630ad60a8414a83b708660aa2078c00106060dfc1de8747060a359c19386c102f60a540e88677092e1464034843f0aee0bb407881bb25661b74370889702d220c415090ef096e10dc21a812f07cd05ee000830306fe0e9c0be8f3b0216213415083490ce60b44856808128be1e2444c83510566266a08bc59b0a5a29ea054c58309e1023617b80010e7a03241b380a9000204cc36183d12392045c936841b257e0234965817b043a44ec122811482f705ec163408d811a51da08bc2c9270a4e3404692bf0d364b2a054c00102661d0c0548367022d03f691d8425257d02f6179828f062502a60008133077202f40e5933f268203f411785f10e8605fc24580a92516197413240fd80021d0c07e8132839700043a181331caa03f208bc0c9091602a494840918122045c0e582f70191072e04881cb05ee0d9a0e5c09100021d0c099923b084a104495f926d299a188485d8400822f024409983b30d12045c24580a901aa02f41b380c9248a104490c418ba4c21a6c92d417b851a0afa07ec3490ce6122c94580a988fa120c17f4091815214b4669813303160244297854b0eea03249c3817b0a5a1bb414780fd1b163834161828b10fa357c3fa8b67174e0df443040fd8532360c1fb80fd0b6e49b20bdc28f0cf60bc41058e09064a1b8c3ac88bf0396222c70b8d550fea160c981886106fa2e62054c1330152062c048828f19a61dd40bd86ed047a0bc4105851f1ce508f63ba80c9235e152c0bd93870eea032420c919684571064905420b8cf6360a0cfcf19084610648bf418b815205ec2a58cd3015202443ba81330a2e03249c386ed027249ac2089238827304e46e1417b8a5a08520afc47d09063682099c22b0266062c0bd815f01522c2c6be832517021dd40a180271bc61bb4064820b0dc647ec19d8c6e8317331c0bd8d7d045604cc05480912a42067c5c3823d0e7e4d34040818a847b04cc048822b051e1dd4064820b2391067e6ea817b1afa08ac09980910112062e192819e82bf04cc2ce8dd90316057c48c93a91baa11e48d1422b826602a46cf415f826602a40af8090831704cc054809102be04cc2ce81af06ae06b40668329016a02e448c93a90152068c80b90c70412010c96487610f2206fc0e0818b212e13948e480270b6e085210bc5bf284216e210ad1d70eea152c85d8143122a116405a82150946008447b817500760cfc11094cd047a14320bdc3ab0265057e1478d9e824f1a6c8e440a981221e541bd85ef0152085c1d581270c66057c8fa824c82bf1dd4093863307560ecc10b92e50bde0dec989822b049e057c33b80c9041624f40bd415fa6261e5405c83ab0456057c07181270c660ecc05a80a90bde0dec048859d0306160400c824d0f160e3c467424d970e37646f68cc70da235f2115c7750192049c31983b3042e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e041ce941d02b6057402e86d50d9e0a8c16a819105d903de06282bf012252c400040f38c1e0352062c2bf0122074c4d68001170204cc17693450c6e03cc07b86b3041245e412380d5004e031419a8139020e057e0af8e0308ea36c2083c13324f2108c90e40f78122074c15f89ad0c6e03cc17681cb237d024604880d481e718bc31181a281d319ac1ce81c7054e074431481fe812300045c082bf073a08ec38c809104ce039c05b80bb101206a407480f31276008407b818522f2035c376813308ae08d40d189ad0c6e18fc30485d70baa188c08386d70876009c39c82a90ad204e412c80e50516063c14987c10f7e4e4434381d903ea43e207bc0f3012202ec05b800101ce09dc010818501ee0d04461830502ba13e4081c285026503de04880bb016e008407481a910120e7411782bf0e320fac0e6827d01ee0e2429a40f7812206140d480b7045e09dc000839d0b9a1754334896304be194c18181db02ba18e417040f381d206a404880bb101202dc117827700022e0415f839d0e3203cc08f8103039a00840098fbb0ad210ec32689630606097a079c0e90352024405d80b700022e0415f871922f2139406b84570132068c1bb89ad01ee18da074c1a9012202ec4048001073a02dc073822f04ee2e0415f85570b3616b439b873501ae19ac0e28259030a09540e4827904ca03a415280f308ae08b2152c6f3043e180a079c4e501e509960ae816908ae087c1684255873a0d8415282648353024405d80b70002039c13b82bf073a14bc2948905034626b431b863f0baa187421d8ec702ba06a42d687351096133417f41a990120afc38c84c9098a0b7c162409180020244071c52f0411024600082bf073a1c6404880b901c606a417387390e6a195433485ad001210ec06b856904aa072435b84a522f20822173c2bf012206a40658059034626b422282e701e50bfe1a0830485cf068c31f81cb848e0822071c0e30353024c06b40e3812202e42448001057e030c065844500b2068c071873b03521c2431f41a98e764b8a071c3bb01c6068c0d481cb048e18fa0e5c001170204740e5863e83530afc0d189ad01e746fc31b40e3857e068c4d68001073a1acc39c83bb01ae0964071821f295e0c62071c3bb0346082419a863e8173007400b80ca812300045c082bf073a1c640c185ef0b3a02d405c80d70b7a071404c894505fe038c1b081a9061a1ce4334825907420e2407082e7060a0d040138091046a2de46b380f31b710c3615f839d0e321cac12f8605060615a49d680e10dae0b64182c16d04110c0e2af843b01d20b74a7540e3830600040e480e30d950bfe1b1893526390bde000873b07a10bbe04c82ee818b031406b42f583ba0bbe9ca848883a7074c09942ed826618fc0e941bb837604e2170c4f903450b7e24f84d6846b04cc11a93990c8d0b560ed82d18c7e068a164c2bf0b06020a163c3f702650b0e4a38a6685530aa4208841524350aa6923841f24190a2e8d3841523310a16145841f082a473a13bc77504a3023413441a3834604ca127c999026508de1f1813282c308dc961816125ad08de11b86f50e024ad211bd2c50dee4a820b0c6fb256504ce0b08a4d026637aa11ac235213610ac84f4235884a107c85341e3a70e005400b86de833b2e0403f419388761944142417f81aa27420a8c08300021cf43848150811302246b341638a5a05ba0acc80903c504260bf81058002020a063c32f0211008e073802305660ec46a18775004a035c06785b5040616dc2d78385016e02ec08280c72a5a0822063c6770c7e19cc0b08999220211ac06382ab085a4ae2082c0190ce637a433b80ef041205dc0ba8013001e0d341cf838681cf448c07380ef867a0822073c2b300320824a9683b1004a08bc0c99123071e008c3ba80ef070a02ec453837501ce04140ac816f01c60c3c4bf816282b323b41e581ef04b9041605b822f0b5a16cc2b488d1131e10ea077cb81045e393c72880d51e6e16dc0b74023856600941d8802322460064082852f0b6e03bc1a18bd9075a0b1a077c1050a520acc2d685b701de00640119123045e0e3c2c08025076237a443880d5101202dc31d83751d4615a40d1821b0e3904160119123045e0e3c2c083b11a861dd401281050b36126c26884cf05b61eec26c879d110a239419e8158820b16040778019004608bc1c783b11a861dd40128105046a05740ce8de903fa20241ba8ea313324d0c267419d833a03ba11ac0ef00460ec499b819d8c7e2662082c63b0619008e3ba8161033a44b40128235020a08dc06a8277120a068c89683b11a86008c1614235833a44b4082835b0eea14bc68689050c7e093c0b0419d820a08d411b837106de0d6c2c082b30eea00942db85af087615a424f849b04120674128800f021e05ba128c0a508fd041608282c904120acc00c85af0b6e1dd401283b12a5a0b440b781771ca20f1c1c280bb06ea0aa4071825102c50b4619e8176859304142c082090a5e52c2163c80d01a90b0e37682ef1666001c1e186910d1e469a129c22728fa087a082c10504120404087847e820b0ec46a18775004a00dc1618105014a007405b91f91c9e37a408d833d0a5e05d499f934104a61b4c3ef42c3876202ec813827f0f8a0e44a8c819d2a450ace01283b126c244e41e883cf06b6082419e82b30586) (ReplayFast.packedGroup 6 0x7400980fd1702021c1b9845705f24f640ba8602810f0afc0008013007a02e4043801d01fa04cc5c08999135a18fc31b810704a6188c30e81dd01220824080802702fa02b64068282812302b4211822a810f00f400e8013000202440998b81057e0e74059859d0b5e1cdc39a866b017207540728999021e021c104410f85ba094c31f40e5a70e0be40ba8e6a81670afc1ce803d003a1c6405987390caa19a43358009022e15a4045808e816700f400980b3017305dc10440b381721cac15f839d007a00740098719041205d405981710392097c0d482dd237d02e615f80010b7600f600e80130002024415f839d0e3216dc2d587370e6a19543348009022e15a426493ad225212940708304803b000409680010b36004c15f839d0e32007424d829b02e20724367803d11d20574740403d8266141c9a28998803b0afc000859b02661c6401e801d002e0e243dc85cd0baa03ec31b8998807b00042cd82bf002603f41ce8719041208540bb8175007a07540a3846d0c2e202447380ce807b00042cd82bf0b760e7400980fd02662e0410a817702ea075427f81230c2e26643bc863e802703f4000809102662e0415f839d0e3200f439c87350caa19a433585af0b6e002408b85690026022c04784a102f2082410a80b902de13fc0a38999038a18fc067821d05ea240205cc13303aa048c19d82d70c7e26641ff80f6811f3ddc0d4408b81c203940e64013800202441ce82bf007a1cd42d787390caa002438c8669022e15a42db80fd0fbe127c24e801305ca08240e88655001204cc5c08111004e043c0b2821102f6022c8b48457120a05f46e586330321004e15f839d007a1ce400080910e6a16bc32a80090e3219a408b8569093a05e424f866b0fbe03f41179459019e037c117823106c60da43ef85b702662e044cc82e50c7e4d1431180b90026023c0b982088173043c10440ada4a21044912408f8192004c08d831d039500f607e8001012204cc15f839d0e3202e401e81c902321b24367808f0b3616bc39b80ad045e516406f930e815b16bc2ce859b026613440ea815f0159075601d82ef10e902b62cd81d10b5e16742ae8b810236009c010808b289a140c06f916908ae241412c8dcb044202b2045c1650266266431f833503fa022a0e8c133002a024c9c3825d29b62662047c03d0392046436780b900022e0415f871909a2023c32a86690e5600243b185690876003400e811a811f00f415f80b903920464000839d0e3205c426886cf01fa04cc5c0808f04c6097c10e8093013226640e88401270e0be4482835525f6175400b843b023615a497e8027027205f47fd41d183a217541ff8389004107469c2801711ca046c07a84d88393000404882bf073a1c6433586050e6e097c2d781708233000405c81190b3606a48df82db03a204cc4cc81c7838e18fa0d4c1330c6e10044cc4119857e000401e80b90e3205c408c85690b760e74395826304be024c16c94eb0875046615f871902e20e740998365101244ac004865504be155473f821d237e1b5c08c84010d5a544a01ec1c9007a000415f839d03521abc05c80fd02662e044cc863f135a4d149d9821d11de1b5c2138209066a072e013817d027203a420c926a839300f415f839d03521abc05c80fd0e3251340ea86d729d6072c0e441d58936131c0e8c2f9039b05bc10441cb857e26b446d41c9a89a1abc2b18557067e0d1c1668e8106c607240f182f9098e05ba0e4c5630abe4f4427f831c807b0afc1ce81a90d5e158c2ab80b902661c6436782cb05b60b64366825f06c608c411983f1038e18fc4cc81e307fe0e2401e41c7867608220d4c5570172000415f815d8e5616ea074c0c902fa04e495640b981fa00040488133057e0e7438c85b70b561cdc32a86690cd6002408b84c9275a02e436b94a502f208bc16c825d019a2684074833b04e9045e204843b00fa033a05cc2bf073a024400085b70e6e195400485ab0e32045c1b1893502e2516426493ad2252033c0d780b9094a04b62968208822f0afc1ce8091000216dc39b8655001219ac33485ab01fa1c6408b852d0712057404c80cd081209640e288870ad24eb414a934900c204b40bc8307040a0b2c0e8415d857e0e7404880010b6e1cdc32a80090cd216ac38c825d019e0b6409688cb0ad1045e099811704ba037c7308984822f195400480cd0812045c0d6856902b313249d69128822f19540048093081215a426493ad0a6a129436b8017065e0eec0ac40fd8002024415f820301ce17bc39d86b90d660bdc6a1866b06ca057406684090412045c19e8845067202b42d5852f1c0d02b631f813313320be407e82f109c21a54056907c81fb18fc09980c901f9064606489a5047d057e00b9387261d05761ce80010d660bdc6a1836301ce17bc12e80cf05b2122407794b882b718cc09940f7838a2402062d1bf2709024600082bf01220314a588091000209340008091057e0bb40ad80c50266057407b8b81099e1b3c104833d004e057a0adc09102b606160ba8208820f076c12940f7818a0afc04881d3135a000407b815b020e4d144424107841203dc0ad80c50122074c0008b81073a04440ba85bf0cf2536c8ab873b0e564e8412f8027020e0da41b1831d0271056e048815d02b605940ea415d818a44b4000415b818a000415f8091280a)) (q (ReplayFast.packedGroup 6 0x4e62033c5fd0bf60004a2085ff0b9616dc200933f00ce1a4413891b280cf4ab40cf926a80a717f42fd8001288217fc2e583310d22019c02980f90b6e100499f9131033e447a029c6190002172c2f381c300221e4c34386e50e961aac1a085b708024cfc955805324d10d0686d8ff7062d019e2e58401267e019a198c0010b9609dc0e180110f260cc48a085b702660724200915486631a1c2e585e70c321b943a586ab234a43242db8ff702660c8e0e492528227009c10d85ff0bf617f42e585cf0bce03bc39f86e90662198432b811304ee472c8e691450386004435586190b91044e32e8dcd0e7e1a441478d2f064638bc330865d0dc633bc0898d90864718c49b18322866345a418142bb85da0a2e2db8302841b072492140ab8392407a033c1c922b5009e07e85fd04d2019c01382030d660cdc18b80890fbe0832013c027066a0822013c06704d2081c10d80fd0bfe17ec31885cb0b9e009c15d86ef052a0a7c0038449267e0a0c05580cd0b6e0a2a16ac33b02bd0aee13482370bfa0aea013c06704d208dc10380fd0bfa009c320829f052a0aee3ef8e22804f09a415d85b7283609a42fd85fd0e7e055c1ec83411c461f7c01380e8857709a4a0d821b0bfe17ec2fe863128820c0c32080ab0fbe34744c882d50ba502ae14a8323239a44f48bb826d01550836134820306621bb414a829e80cf09a411b85ff0bf617f42e685cb0032083415d89a9299a4e3420094d5002a005c00587df087605ec60b835300ce0d8485c81a520890d862db8ef526910d4e1a685b706a33d3c9a4434da0ae0694862406784d2091466c820917023e0429680668577083422382370a2609a418f85fd0b964e3420094d5002e002c3ef820906760cd40b78d671b0a03ac0918a2b07b23882106c237026617ec2f4801904d217f42e685cb135253349c6840129aa005400b800b0fbe10ec0bd9349182e437c0d2907481fb17ec2e58473069a380c53780fd08820d4207ec34d0bfe17ec2fe8353041a08241a282bb03a2443c8bf80fd239d0aee19d8d67040a07448879205057605ac84c434f8bfe087a07ec3c1048a0adc07e834f1acd0d4e2e5834d14de11cc4d4434d869a08b21a8c9a906890d3e7e392e4845b08b452f434d88e617ec2e5933f13520d1e1a2869d0d1e08548c4434583a208549044343a1420aec92343278392497a192c1c9042a4912191d2bf25aa07ec9a241c18646418a024c1a500921e3c0e04323839241a2190d0cf0392435218ec1d1042a484218bc20d248e072490d4313842a49f2187d22503b2482a098c1310dc6439411990d2861b198440a43078456306a182c233241d0c0e93381c9246d02166df8bf71b6235c468380851acd0bfe6c7894f1afe197c65340e98dda05f409c80e903b249aa17ac2f5244605e491542f5846604cc94c42ef85da488c0ec920885db04cc0e4924e85cf0854102922285cb0b2c91542e1a4ba0724917420d842a07449064087810e06d410640ed81da03240be8db1058e49aa14ac2951c5908361c5820d16b506de6e681b7196e197c09a8e0285bf49d4921911921b10b761b680ca818f0824017c02f0a5a05241978174805f020c01780c7049653cc3b7813f036a029a16cc54d0a9e0b62017c02f05921e7c3a0402f8162031c8eb802e829b02c431f834b23760b8c1af814d0569031e2c280c705c50b66a03850685ab033447d42cd869e057a165c231033e4962162c1ff02b646aa160d18f0392466a15fc1c924950aa60e49182847f08fc11ac235035208c48c942a796ea08dc5b842a5815e4d1a151c2a3026607640bc905d271a418a151d06104660724839938d20cd015e02b8a6685330a6447f429fa43a0724924429b92ce4d1214cc7770345071e0e38dac852b1b8c6c7428ba03a40940cf902e838f08dc6d0407389fa140c3109385002e005421d81c700e50a161028133230109c613881d9026645fa13ec205235109c631f821b026644fc13e813304ee070c310885d23161bdc8c686370bf6461c2e794cd1e4e086c11582850412414c19d8335267a46241418615009609c432287a70d7a33c2142c6210c6e173c42e8019259a082419e83350dde4f443ef898c84fb04cc8c7427784ee440c09990fc812302444f5427784ee441411990fc84f30cc43a2427784ee43fc0e490fc84ef09dc36c910884ef18fca5090b304ee086c87890fd00561dea13bd44d043d09d622b80d484cb004c39f42638a5a057a12ec15b14dd095645d909c809f1914027424782b601a412a81b5048d09560ad8c60848f056c5de423fa30a46540cf91aa846b460c0ea917e8267108c0994233884a04ca118c421026508b623e8132845714940994215883e04ca107c41d0265081e1f28132840b10a409941ff8a3e04ca0fec41b0265076620c813283ab105c09941d1882a04ca0e5c4130265072620881328353103c099419f881a04ca0c8c40b026505e6216813282e310ac099412b8a5a04aa063c649018d057e1de80268097012c14c415d8592083a054c0a90209055e1648fca825b067c099411982ae02ec103829e821f254c2028bd0820f0a441478c3081fb359c1fd8cb681cb1cdc46287328167276c0da8a40812328dc0da89d6803b00745374087872e0e3201ec38311e60b0447986930d3246f200eca5f0cf62872009c001007a) (q (ReplayFast.packedGroup 6 0x10e0138011043617fc2fd85cd008644548a680291d2a4fc491940438082010c0138033002217fc0328063222616dca508269010642d4000808d034a1d1c19e832a80cb009c2e59385002217fc0208063004e017485a81a5004e017401994cd0bfa45a424587df27b20c1a031c02902a5010e02180270022086c2ff9151222e09140fc923b0146506a021c5fb246d009e03180270bf617fc00880330086482488780291ee61e4c34381e926c6482a031c04f004e00cc2fd81d900c6488c2db8493009e00cc2db82b880c7076402785fb0bfe00440198027008601942db9113005209140fc8f7300c64892032c1050e7a013e01392110bf6009c027923680c71e4c3438072809f009c2ff91170bf600440198027008600a47b987930d0e06340f48267283648ea021c21b229a454410d914703b2452c2db82690d224d8c8a740278066004410d85fb0392010c0139159009e4d8c8ad404f8d2209a42db915c804f010c0e48033002217fc013936300c616dc89080d924d9009e02280430056072401985fb0b9e0194031849324ce506c027800104ce001c3a38619067a07d43fc802680cb17ec021828b0065018e022802b16fe09a4021802b039200442ff85fb0bfa4d6c9c8806324c64474013806502d6428a031cf610d22447a027c2792679010e0e481330022086c2ff85fb05da455488d8f610f261a1c0f4936324a1009e01985e70a72129c249802707e500ce07e821b002217fc07c814b009e010c2fe8317224e17ec0778f730f261a1c031879b0ffe0724850801f0065018e8a4920303d2063403192188087052c02785ff01fa03e42fe94a10086486c84d88d92199010e0a583f5009e144c2ff80fd01f217ec2fe85cb00864a1c16f80312151010e07e821b0296528402185ff224e03e40088153aa063dca00fc027003e020a021c045008642f20a5c5ff01fa449c07c8011043617ec2e7814b023e04cc8af92751ee61e4c34381e924ee21ac83681f310f60bac30c933d24f1052e08f921722923dcc3c9879b0d0e0c6c0f4921910d6545c82f411f823e484c0ec9202823f04cc0e4923e81df083490b40a1a29207248a9409f864a4862039c18d00c7099ca0d401181fa17fc2fe8277002246048d28285233a014ca5090c30062424c027c16b041100c625a80308023013c2ff85cd0bfa17ec138809f29aa431413b802922d2533410d9143008a3cd48c1848b0fbe0d349ec8c1b0ef6238c03191b30ebe01cc9c882490021013ea7d80a10146506ca66804f017b016c8e440aba882044c24940a3a99a086c9b18282814302842db82c08143124c15c82c0813f09c404dc2a92325013e02785b7003217342e59169270a005421d8350809f528410d80fd0bf617f42f391a1234a430c36c91a726c6450433a804f2345024e9f8828280cf1cfc8da401f804e086c07e85ff0bf6123c07c801f04764c2433380110f261a1c049809b013e4d8c033409f8b9a172c8b493850b36005421d84ed0b71026e2e685cb050a46740e4919122d24e149a984ec812703f410d8027003e08f447d848f0b9616142c0809f270a014c013848f0bfa172c47d809f270a0c5c2ff80fd01f208ec00887930d0e086c2fd80672836077c1ca8a2480cf072419281e922a5007e2ff848f046e17ec2fe85cb003e112430386b907b2258c051835706b64cfc80982811401014e0e49190803f08348b493850fbe028400f8a08804f08dc07e85fb0bfa172c013805302ae0cb4049809b017a03bc055806681df17ec07e85cb072a077ca0d92910296019a05ec053066e17f42fd81570e7d02ae330865d0b96173c66d894f0fbe0c3437784010dc60a7a04dc09300a60cdc2fe85fb02ae009c055873f0bf617fc2fe8157066e197410d933f073e12b447d83950136077c06685d326722f741988b628157024c0298337003217f42fd81570e7e17ec2f485cd0b960c0c8b4938502660054954843b2691024e0298337003217f42fd8157004e03f42ff874709164a2c7e291a90cba0d2405e84ad1261014e2fd80fd004e024c0298153011a000410684490cba0d2405582730136092c0da80ef05e5014e2ff80fd012603e40298027046e17ec2fe859b0fbe0aec10684490cba19840558353068600dc0ca8cdb0136047c091852d02ca392a0cac013032a258a1a9cd59002632721a1c1c906850aee04981538b9626a2049c053046e17ec2fe85cd0b96024ca6681530bd20aec24587df270a535400a8017001605ec21d8c1b06a60d842db8363034a04cc86f4363826641d21b0c0190b3617a49a48b0686a7166c36c84fd06823e144ab43418b6a286a15dc5fb261223ec04d848b0bf617a42fe85cd0b961f7c9c294d5037a3cdc9a481cc82a7024c0a98053004e08dc2fe85cb0cba198424587df19b64e14a6a8b811e6e058c1044153a99a172c00983d912ae4e12049c053004e08dc10d85fb0bfa0aec33080930002004c35c896302261f7c659835706b64cfc096828f05023252049c02700a60aec330865d046e17fc2fd85fd09161f7c66d84ad170223ec04c8093173e054c60d8209067a0cc60da8dcc857717ec15d848a822700042db944080a7009c10d80fd0bf617f42e581130002510402980670b6e1004176406793520832029c5cb0b9e1ba41ec8013046e1124330865700a6019c14f9029204e) (ReplayFast.packedGroup 6 0x524017808d0a5a028c97e85b519a60064000817502de093c19783330156031c00a800b1e6e01640c0819d01b20ed40c9806481b303640ad8c8c81b3032406c810f050e46e206ccb21045631fa063d3850dce1cfc3b48963002618f2051c149011a03442cd852d08723e1484e825502c6031c3738f3701450236046863e81a3122c01740ab8616319202dc179026648c2017c02f25a2016c01780010292041404180d701aa01d4068852b01ba084407a80ab01760d7a068c0d701aa01d402180331352016431082dd05620342055c27d2369016e70e802f805e14b402d802f0a5a0542046c3350006013c0d58636805f0524017817506660b648bc805b820a1d02017c149289a00bc18c833302561d12017c4fd02aa1b9c9c28149005e0ba40ba89a9066601fc0bf402f829223248bc912d02de00bc79b404f8c7e000c9a240018002013c633808d0155013e027805b0e7d02ae000852d0292069c33b40a3a70a093a02dc00100b614b42cd85832575016e000852d0b36013c0a4805b110a43a412b809b811a1b9c9cb9385019e024e39f8013204d016e000804f00b619dc39d80010a5a016c33b804f02924bf400991bf10ba53ac340872b049e51341748283191a11ac631810702f204cc8c2405b800214b40a481a68003013c041800100b619dca79874080b700040a4852b055a1d02027c04f0106016c19a8333065e013c00086771d1a1eec295834b254246ec0cc82b503b208bc92f82a12709016e02780930106000433b8019029a101c474805b0192009a019c31d0065024e0a4852b02e9013e21c804f065e024c33b404f8a5a525a018c22d14dd00ae8cd8031242208cc015925f0c7e000c9b1825324da086474a915c806348440b590a502d2435c297823324be398431f9121009e0cec0188637237e49c2049c583213902362948149055901b6302942280cb04640a793d100c1018e8cd81a9231d011611788a704fd00fe0328045245100a601485b7007d014e19392308097078c2eb8400808f0d14077404384a2020a020c63f000618da01fc03f008249640c8927c8083083c0d49242807f48ac90481cb242d00a601482cb05ca07549044029a4464a640d4924e804f48ec0e4926c800f1a4401a4003800e03f42ff85fb0bfa000c07c8029004e513401a831701de00b415b9363013e1a446b381571f8e4b9439f402981fa000c014944d006500d6029918080670afc90f40298006001c07e8028805b47440e491d8805317fc07c85fd0bce487c8b291e5006a075c3c986870bfa4a542fd928b0bfe03e40e185cb0bce4d8c94886150c8a012c3a590710d560ba494b924b262a1902001c48b004e513400385ff0bfa000c2db8029005a00cca2682c100e21a4404681c924da09eca0d40338582445c0318047242100b62db85fb289a0c0a014c0030b6e009c2fd944d0606000c2db8027000e17f42fd80ab289a17fc16080711c0616dc1e880e301120fec4c882370052091409a83c1221500a635f8cea8007009ca268029091e17fc2fd85e7019a00cc124809b05de00fc0e4911b20420a5c0318003005900fe9029113008e018a019c5fd0066001c0214029804e513400385fd0bfe00a401f8041054500a6019809300da00a488981c92235024e09981d9239e443c014c0292a06534a046c02b039241ac8f091210402534a039c1c922a9010e09981d90e0a473a019c043006501c691e81c924e101b68e981c923b501960ec8133242101160e4925680870764099920c80670c8c9134027800e0d3a00fd3630e7e258c1ab932880230ec41e493632651001e0228043002204cc00f826b000d007e01394d50b964e148b485fb00e20114021821b0bfe17f42f39167218245b487b802b006242440b5801f055e08040eb401f8016005c2fd85fd0472046c3ef83d90e7a45c2003c5fd0bf6009c021807129aa04cc0158007254a019487340078086179c00f80450056001c1f988010ece545a003c5fb0066009c021807122d253542e59385026617a42e684a7096a001c76290df211205ac11c8e6b0a720b4c9a481bd0651001e02184b5094e17ec2ff802700e2007c02285cb270a04cc015820100da44bc84786d9014605ac11c8007065a0bf467b406d8056179c0364071808604cc021801101b23d843cb87910f261a1c1228033012601cc04685b5008a0064013821b0bfa17342e585e722d24e14a6a801f0fbe01c408e90bf1d7a403c43d81bd0c324f44870411d834a082419d816f037e062479b40d98126023400880450086009ca66821b0bfe17f42e585cf026644cc87a802b22d24e14a6a87df002e002c85c93d9034a1dec89a80d91d2a0cd499e913081b3036408e812f0241036684684b51535024e00880450082018c021802b004e004401994cd043617fc2e6808d0b6e024c87d8e95283644ea046c48b006501ce02185ff026644dc00880430266086c8b580270b9a09140fc93f1255d0116021802b004e533410d85fb008a413c1b194a1207601963bd86d9000d0116021802b0266009ca668011043617fc022903f209a3d84a50879b025240e2022c045008600ac0998027299a00442ff80731d2a0192039c0632089019601394d50086533400885ff0db2028ca0d9047207a420c12281f68087009ca668011043617fc2fd804320824194824804500c5)))) (q (q (ReplayFast.packedGroup 6 0x3540d18059041204a49c34007868e027c0238347000d005604994fb002a030400a80930806024c01894fb03464d8c4db80410c7e188c04f823b11ea02843958317006a09b406187a10f464e443e1809d043a00b41e08292818702840f4809e8183038c0429119034502be02b82c302aa00ea00cc2750345005600a809329f6006401881a30bf64d149b189b7008218fc311823b11ea063c395829f013e028418b86f9005a087401a8cbf013b449c77880f88033005404994fb010a068a00ac09329f607d4049813f021e006405780c108024e1c2ea88f5002a10ec08d8731013a00ec0c084c525b5030604980b382520822057c183029e06bc02c845707722b9c276409d8236024c29a809780fe00ea049c09d023623d402081d3091e02bc04e811b11ea010433989a9012e024a057c09d023623d4056c041049d02760568041013a188403b40ad83a6123c04280e3049e074c174809304ca033c4349385289a19cc813822116aa0b5c167409d810a123a04bc2e9289a26e40674093a9f6041432a863f0412123c071824f001203749c2840103e6017404b849b001605d409783390125021e0779185026646aa042c0e3008101de08f820500ed01f69288133061d01de08f81d1042a4812037c18b0d2a1a4492c405f82520272028c1490082013c489403b816627ca005c00b025205240a3817502de093c04b83ff002e074ca2680011e6e51740c081510362006402f803b015a44940f984a104424cfc028824280bf04a41278097001600040f282cf001900ee0948149002e051c0b7824f012e517400c8f37036205440c0817500b2066ca2680010442014435a8077007501461e2833e80775134110814900a20362011c129049e074ca26803b00464e140a881f90442038c15582f4804700ec094824f029200049c285d501c6008c09e814309fe017c4dd812102d601bc03e80cf0f0206f40c381f280fb1e94061807d03e501be41580b70f4a03ec0f9403b8252093c000944d270a172c071800d03d6079c01c803b019e02bc47b806e80bf050c09e824f2746017402f944d270a172c071800d03d6079c01c80cf015e01be022848880bf03140a4944d270a088407189bb00a20cfc0f8405185ea06ac1cf402380be093c006816f02ea006c9c2862b00a200dc43a833f0326008c244405f828e05bc00d8f36805f0bd40b281d3049e1f9c4f28339264e0b4c08680ff05b6245400c815700da098425692e101ee03341b783ff06121a0c39f802f0ba62ed40608c4a8097006c127800d02de05d40e982f506aa012c19c82db02ae1cfc0b0404b880217549c3800b002e037c091945d030203f40a880190096041439b82aa8037093c006816f02ea074c085811100364e1c97d80df204e004c17a833f0402054a00dc1a511f20662006c00d003605ba006c1d3049e21a40b293a300ba0cf419d8019289a4e1417c82210b96052409e814309fe013417a81d7237e017c0f6800d007203ec0a68569059201b604381b680bf01340ee81c50042033c03e81f302c1006e127817506760cf400d85d70b96189c315862f04420bd401d81ed002605443698051020206640bd80ad08ae057c6e68085018e197406082c51b49014603781230292022c285401b849e4e140ba833d06760c7c075824f002a005c005809700be08840e7805105ea10040a4806d0246060407e8151034207b400d81b705fe17341bc829d08760af42b487cd0f92125441387ed07aa083c14883a319a21b14106420f9c0602244c8820d846e15d425f40c185ea036c34880c080db0524090810b09361e040cc944b002601b2101c2231b71080623582010cba07fc641420183fe37ea0fcc499269902fe05f8bb283ef0f0465e901a820f041c619828d188902fe0da80bf169107d607189a8808736e411b8e02805700ac02141f38682010a014c0290085007e00f804283c7098c02141df874a010a0ebd4350085039e07380428047008c02141d58566010a097c12f008505ee0bd80428397093402141c3842e010a078c0f1008506fe84e8042824b049402141b19f0a010a0d5ca7b0085069e4b18042834b2214021419d8ec6010a0cdc54b008506663ef8042832b4de40214193a626010a0c8c6b3008506369a480428313350c021417f8f2a010a0bcc4b3008505ae21c804282c70fbc021415599a6010a0a9c203008505465c08042829f4f64021414da61a010a0a5c1b1008505262cd8042827f16b402141358b56010a095c52f008504a6296804282431604021411d8b3a010a08dc73b008504662de8042822f16ec02141158b6a010a087c5b3008504262d88042820b16bc02140fd8b0a010a07ac1fd046645fa077c1790466460a071c63d002623d206ec64d022d036e318817908d503460688233042a4a02068d22f02e24872063cbf10cba2fda05ec62700cb025c9c2404380ca010a055c6230081029e1d792e91485020e19c820880cb05441044043814e0414134874300ca04143a18109014e0b8c02180ab027e020c1348105036a092c0cd81150cbe2d2a055c269014e0b8c0218083052204fc08a819b036a092a032c065051e036a051c19b0599026e10f822500763292033c3330e7d019606480bc805f019c8dd8231231d00060688001091e00ba000c0a30a5a00040a48065186a221404d91ee80cb) (ReplayFast.packedGroup 6 0x7f40b89248801b0a7c005c21503a2483a002c001000a00bc03b400583a6000600293630002038c020800480030014005800d29f6000400782ef0d220122007d4fb02590036007800d0581003e000800d001e1a44013400f86060036002800b801653340674005800200340078013002e53ec002801a802f021c009800f001a0004002846b05ea1a44099922c8027093c007800d000253ec009802b2456072492c4013a9f600348dd400f81c6003c00a8016801b0034000801f002a038c009800f00c61a540114013a1e6004c035401f803e00a417a94fb000a005a014c0010d3600a40028062805353ec0028234803f0004014801f0d1a1a6ca7d9189046211aa014c001005253ec17a4029a5961a548e1401b803e4af2006c00d0036172c0078016804748ec0d4926c803f007c3468126803f4afc34891ba8037172c020400da67e172c00094fb002a003c020846b005208fc348869b00de067c916400180020034a7d800526c6005a006c001001a4d8c127400d800a0002004d44d0089001600580bc80030004004800f001a0012007c00b00c900060058001001e02cc06f400f800253ec0048016801b53ec00b40058012093a000c009000a099c10480e302a6002c12780df07fe033c0008023001a077c09780cb00f6021c98080bf0035001600481530016082412780df07fe008c0ef812f000a341c5ed81b516c100162ea800b019e232c12780df07fe00140118149016e13940e684ff03e6003a004c0410baa002c06788cb02a6007c084813529f6038c31186211c06002450d8037004e0b04181803f03ee3984130839e807f002c0be82a5036d00dea7d810901c6172c2eb80e50986044a004c00b030606041ae800922561cdc036401f8082188401f81530016034c08a81050082002c06785d5003e060c05a843b1436002c067808b11be054c6e580410c42172c2eb8209006e050c02f40378116002c252815f25f22a4c7c3401f82a6010431080371b96002c06780bb000a045408285d5016e10ec50d808b101a038c311861f0c42054c10482410c7e007c03481e1077e46fa01bc04902fa0a24143401b82a6372a005c00b026a052400d9169020a00fa00dc00b020a04d4007400b8016042408a801b007e00be31080408037042408a800f80b64a8411992288017003c0de85d50016006c0bc82088037003c00594fb037a175402080178086497c1199210801706f42ea80ad037a17542e680dd00f203eca26840100ba36740e69345030a0824000801b001a002a007c209001e00bc06680170082188c30e86210bae00dca7d804b00c20124096828300a60a0c0ec90611eba0132029d20520ba08ac02940618092380c096820702663a54039405383fe09bc691849b1a3901362348d18809704b404e804980fa07241874037822e0674894402f819a005c02086230c3a0a0c31085cb009e18fc00780610412017c046802f033a1c241608027013a0bc414a80ec805f53ec045808f02e605d4405815f067a03a2015c69b00a5005e00b8208801700bc0058022802f00dc0078017022e022c127944d0056012402684a505f20d540e6804b02ea131c3b481a700cd0136127944d09fe00040e68175001a00bc19f4049849e513404585630ac223fc024849b09fe07340ba802f078a002c0f74049849e022c252938705f20bec02591d5204d00ae2e7849d0942023a00bd4fb002e175c0bc802a802f04a409594fb094a005c9c3802b8056010e0fe8092806f033400a80e3022e021401b83bd07a207540a9817f284a010c339838f079e0ebc10481bf02f205a40ca802705e20a1c0ad813103820c8410580488087003c00a8117010a00dc1e880130322130c0418162806f00dc00a800f00860304071840100261d2412c825b002a1294070813702a2004c5db8209028201c2021c0150166045a01bc015022e003c2b18561019a19cc021803716aa4ec43588d3101c24eb430094a5094a089c0c6809518c5010e08b85630ac2052c0d681590e6900de00a80c1001e158432a8015022e19cc0719027270a158c24a80cd010211cc10481bf006e02840e3804d0085028604a81e305aa0cbc1b5839902ba084c325864f05064002026c0150caa0a9c02682371b4a0266163802a809b306c6d18db70afa0b1c0ad8f990c6900de01b80a1013202940268dac814b306c0da809505aa2d3a026c20316ea15f402640a19c0633441488da51b420b1c0ad92068133144c0408473089e15d440c8831096e1aec054815f013201340788dbf0366359a04ccdaf16e618b469c404d819a0204239843302b63de40e092071eea119c3ee403781ea4612007ca1b0012195450d80a1022e0d740c08365030e060c0668099002606240d39027014a00dc0e684d101720134020863f00a246fc196800e809b0134043824f289a440441582212a6a041c62540998302061c04c80a50e7e0d741b7825f01ce1aa40a980c901b6398400480870d223f6204cc00901320e7a050ca1b00120d740c08365030653ec1e787370142026403640a1a9f60284060c19d0411028650d835d06de061c0c080a504be53ec39b820906ba0d94a7d83cf037e02840ed863f1fc60d741b283cf0302060c12340a18302050433b9006813b1a4434a809d29f60054177409d8606038c01f802b28ee024e0e49230805b)) (q (ReplayFast.packedGroup 5 0x46003802a801300541648011023204740044011802e002c094801102aa100c16186ed0025005e247802f009e001c09480af00190056003873f003600cc201800b8016123c0038129001602bc00a802f009e0032005c015005e18fc0279363011a04a40038001001600d4006809f052a04e40168291014624aa00ac00702520054000801102aa053c05786ed08ae004a00ac1a30252115c0a7827500110046a7d800700fe04a453380910132001c12e8355015e4b12004c097000f00dc013801f002a002400380110256005c02093630f3e188c7ac8a25007a53ec018801d2519005e008802529f6005a012c037004a005400480070062032400e927f0dfa478a01bc027003e00540048007002204ac01b84f5009e07ec3e78031003a00eca7d80b1144a4b4a01dd27f23c61c0c94640258012001c0128010804f002401b82c3006e00443768009000e009601880c9003a4a3ca7d92d4803f046c00bc3d1002b0c04004c011004e0044000800b000e00dc004829901aa183c020804f0192027c0068623014e00b2004c0090022000431f802302d900260008007002200dc0b380d701aa064c03a80090c7e111400094a9003d0026000801101aa0bdc09580370532183c02781b9062e040c37c800c800f0ec40c48011025600dc0048001001600940ea952d002a19dc3768007052a022494940098762123c00b891b00120b4200bc673073e005a008c0370022093c3bb88ff007500f61d7831506b2065a008c03d00220ccc05580a6802300bc31f8037067a001401e804126c6188c008801d058649ac0ec92ac807b00dc376861f006e0ccc521817702ea0e3c18894ab0f3e026a01bc037025201440e58005091d00ee0e9800113fd00de0948005091e074a016c2f10dc60a541058cfc8027004c170402b8252015c01d4029823a00ea007c00f2502074492e40238806068a00fc2290dda034200cc001003e00d2005c00102520064079812b005600a414d8041003e008c00583c10df20c5c18e8f59027e049409c4019800204a400c402b80520004015863f011a000c0a2813b04a6035c06a8039135d00ae000802c805304a400081690052023400c4029800204a400c80270256000409480f30536010400580e3000e06ea013c33d0666000406a81290c7e068c02c936901c618ac003829501a1008e10a81d1239d007e10a81d122fd001e0008007007a035443581a2800f00049b180410c42001a00bc0170036011a00bc017005e0bd400f823329f64af200fc02f002e08cc1894017802e48ac8b4801b242e02cc173401b8002123a00bc1710c620bd490b94fb246d004e0fe8304801f) (q (ReplayFast.packedGroup 2 0xc5208209000e0ef4000801b0385001e00280030292082402b80288007000c1044005800e0822001c0050003001c094800b02d2002400080d701aa01d402a800f0c7e013c001802f04a6003400c810300720f04010813b0271003e00080228013002c0948007002e0024a7d80af002205543768403001d) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33629 : (runProg 6 (evenMask 217) (s33629,get4 s33629 0) p33629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h12 h16 h20 h60 h63 h64 h68 h80 h88 h98 h100 h102 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33629 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z6698 u64 64),(R u1 Z3 1)⟩,⟨Z970,(R Z4799 u8 8),(R Z7732 u64 64),Z970⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z5276 u63 63) u100 100) u127 127),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2553 113),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3858,Z7165,Z247⟩,⟨(R Z1196 u88 88),(R (R Z4913 u12 12) u103 103),Z7806,(R Z1196 u88 88)⟩,⟨Z2041,(R (R Z5404 u20 20) u120 120),Z2041,Z2041⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6142,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z489,(R (R Z4251 u63 63) u127 127),(R Z7504 u88 88),Z489⟩,⟨Z1383,(R (R (R Z5011 u12 12) u63 63) u127 127),Z1383,Z1383⟩,⟨Z2231,(R Z5533 u102 102),Z2231,Z2231⟩,⟨(R u60 Z3066 60),(R Z6412 u98 98),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4615 u102 102),(R (R Z7644 u88 88) u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5152 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R Z6554 u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z7002,(R u65 Z34 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R (R Z4828 u8 8) u100 100),(R Z7748 u98 98),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1832,Z5301,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z5848 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z3979 u8 8),Z7257,(R Z296 u102 102)⟩,⟨(R u29 Z1261 29),(R (R Z4933 u12 12) u120 120),(R Z7822 u64 64),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z5441,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2861 u64 64),Z6214,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z509,Z4351,(R Z7538 u64 64),Z509⟩,⟨Z1414,(R (R Z5038 u12 12) u120 120),Z1414,Z1414⟩,⟨Z2253,Z5572,Z2253,Z2253⟩,⟨(R Z3179 u64 64),(R Z6448 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z722,(R (R Z4692 u63 63) u127 127),(R Z7662 u88 88),Z722⟩,⟨Z1553,(R (R Z5177 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2435,(R (R Z5717 u102 102) u103 103),Z2435,Z2435⟩,⟨Z3500,Z6586,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R Z7085 u98 98),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R (R Z4858 u8 8) u63 63) u127 127),Z7770,Z1101⟩,⟨Z1936,(R (R (R Z5326 u20 20) u63 63) u127 127),Z1936,Z1936⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),Z5947,(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z343,(R Z4055 u12 12),Z7327,Z343⟩,⟨Z1330,(R Z4964 u12 12),Z7840,Z1330⟩,⟨Z2162,(R Z5467 u100 100),Z2162,Z2162⟩,⟨(R u60 Z2959 60),Z6272,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z544,Z4463,(R Z7570 u88 88),Z544⟩,⟨(R Z1462 u124 124),Z5068,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2301 45),(R (R Z5607 u63 63) u127 127),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z6479 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),(R (R Z4740 u8 8) u12 12),(R Z7680 u88 88),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u16 Z1623 16),Z5208,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R Z2487 u80 80),Z5741,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3546,Z6622,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3773,(R Z7130 u98 98),(R Z139 u68 68)⟩,⟨(R Z1144 u88 88),(R Z4884 u8 8),Z7787,(R Z1144 u88 88)⟩,⟨Z1989,(R (R Z5369 u20 20) u120 120),Z1989,Z1989⟩,⟨Z2750,Z6090,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z441 65),(R Z4159 u103 103),Z7381,(R u65 Z441 65)⟩,⟨Z1355,(R Z4989 u12 12),Z1355,Z1355⟩,⟨Z2199,Z5497,Z2199,Z2199⟩,⟨(R u60 Z3007 60),Z6370,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z563,(R (R Z4553 u100 100) u102 102),Z7606,Z563⟩,⟨(R u93 Z1489 93),(R Z5111 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z5645,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3353,Z6524,Z3353,Z3353⟩⟩,⟨⟨Z923,(R Z4770 u8 8),(R Z7704 u64 64),Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),(R Z5777 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,Z6668,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z6708 u64 64),(R u1 Z18 1)⟩,⟨Z980,(R Z4806 u8 8),(R Z7736 u98 98),Z980⟩,⟨(R Z1817 u103 103),(R Z5283 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R (R (R Z5822 u63 63) u103 103) u127 127),Z2575,Z2575⟩⟩,⟨⟨Z267,Z3863,Z7183,Z267⟩,⟨Z1200,(R (R (R Z4920 u12 12) u63 63) u127 127),Z7810,Z1200⟩,⟨(R Z2053 u8 8),(R (R (R Z5411 u20 20) u63 63) u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6155,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z497,(R (R (R Z4310 u20 20) u63 63) u127 127),(R Z7510 u88 88),Z497⟩,⟨Z1394,(R (R (R Z5017 u12 12) u100 100) u120 120),Z1394,Z1394⟩,⟨Z2237,Z5540,Z2237,Z2237⟩,⟨(R (R u60 Z3074 60) u64 64),Z6420,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z671,(R (R Z4636 u103 103) u120 120),(R (R Z7648 u88 88) u98 98),Z671⟩,⟨(R u29 Z1509 29),(R (R Z5157 u102 102) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z5693,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3462,(R Z6564 u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3688,Z7014,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1042,(R (R (R Z4837 u8 8) u63 63) u127 127),(R (R Z7753 u64 64) u98 98),Z1042⟩,⟨(R u4 Z1836 4),(R (R Z5306 u63 63) u127 127),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u113 Z2614 113),(R (R Z5856 u63 63) u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z300,(R (R Z4011 u8 8) u100 100),Z7267,Z300⟩,⟨(R u93 Z1292 93),(R (R (R Z4942 u12 12) u20 20) u100 100),(R Z7826 u64 64),(R u93 Z1292 93)⟩,⟨Z2138,Z5452,Z2138,Z2138⟩,⟨Z2893,Z6240,Z2893,Z2893⟩⟩,⟨⟨Z524,(R (R Z4367 u63 63) u127 127),Z7542,Z524⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5045 u12 12),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2269,Z5579,Z2269,Z2269⟩,⟨Z3183,(R (R Z6456 u88 88) u98 98),Z3183,Z3183⟩⟩,⟨⟨Z767,(R (R Z4708 u63 63) u127 127),(R (R Z7666 u64 64) u88 88),Z767⟩,⟨(R u29 Z1564 29),(R Z5183 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),(R Z5723 u102 102),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3527,Z6595,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R Z7097 u98 98),(R u1 Z99 1)⟩,⟨Z1111,(R (R Z4863 u8 8) u100 100),Z7774,Z1111⟩,⟨Z1943,(R Z5335 u20 20),Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6046,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4081 u12 12) u100 100),(R Z7340 u88 88),(R Z351 u103 103)⟩,⟨Z1336,(R (R Z4970 u12 12) u102 102),Z7844,Z1336⟩,⟨Z2174,(R Z5474 u102 102),Z2174,Z2174⟩,⟨Z2978,Z6286,Z2978,Z2978⟩⟩,⟨⟨Z548,(R Z4479 u102 102),(R Z7589 u98 98),Z548⟩,⟨(R u29 Z1471 29),(R Z5074 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2307 45),(R (R Z5613 u100 100) u120 120),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3317,(R Z6484 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4744 u8 8) u12 12),(R (R Z7684 u64 64) u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5216,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R Z5748 u120 120),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z6632,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z165 4) u12 12) u20 20),Z3799,Z7139,(R (R (R u4 Z165 4) u12 12) u20 20)⟩,⟨Z1149,(R Z4896 u8 8),Z7791,Z1149⟩,⟨Z1996,(R (R Z5376 u20 20) u100 100),Z1996,Z1996⟩,⟨Z2769,Z6106,Z2769,Z2769⟩⟩,⟨⟨Z455,(R (R Z4187 u63 63) u127 127),Z7390,Z455⟩,⟨Z1359,(R (R Z4993 u12 12) u102 102),Z1359,Z1359⟩,⟨Z2211,(R (R Z5502 u63 63) u127 127),Z2211,Z2211⟩,⟨(R (R Z3046 u124 124) u127 127),Z6382,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z601,(R (R Z4559 u100 100) u103 103),Z7614,Z601⟩,⟨(R u93 Z1493 93),(R Z5123 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z5652 u63 63) u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3363,(R Z6535 u98 98),Z3363,Z3363⟩⟩,⟨⟨Z932,(R (R Z4775 u8 8) u102 102),Z7712,Z932⟩,⟨Z1730,Z5245,Z1730,Z1730⟩,⟨(R u49 Z2523 49),(R (R Z5784 u100 100) u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3613,Z6674,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z6952,(R u65 Z22 65)⟩,⟨Z985,(R (R (R Z4812 u8 8) u63 63) u127 127),(R (R Z7740 u64 64) u98 98),Z985⟩,⟨(R u4 Z1822 4),(R Z5290 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u49 Z2579 49),(R (R (R Z5831 u63 63) u103 103) u127 127),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z275,Z3873,Z7222,Z275⟩,⟨Z1216,(R Z4924 u12 12),(R Z7814 u64 64),Z1216⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z5420,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z2844,Z6180,Z2844,Z2844⟩⟩,⟨⟨Z501,Z4323,(R Z7523 u98 98),Z501⟩,⟨Z1406,(R (R Z5023 u12 12) u102 102),Z1406,Z1406⟩,⟨Z2241,(R (R (R Z5550 u63 63) u100 100) u127 127),Z2241,Z2241⟩,⟨(R (R u60 Z3078 60) u64 64),Z6430,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z686 16),(R (R (R Z4648 u63 63) u103 103) u127 127),(R Z7652 u88 88),(R u16 Z686 16)⟩,⟨(R u93 Z1529 93),(R Z5163 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2384 45),(R (R Z5707 u63 63) u127 127),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3471,Z6572,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,Z7028,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4844 u8 8),(R (R Z7758 u64 64) u98 98),(R u93 Z1076 93)⟩,⟨Z1871,(R Z5313 u20 20),Z1871,Z1871⟩,⟨Z2628,(R Z5864 u120 120),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u8 8),(R Z4023 u8 8),(R Z7292 u64 64),(R Z323 u8 8)⟩,⟨Z1309,(R (R Z4950 u12 12) u20 20),Z7830,Z1309⟩,⟨Z2151,(R Z5456 u103 103),Z2151,Z2151⟩,⟨(R u113 Z2928 113),(R Z6254 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,(R Z4405 u120 120),Z7548,Z531⟩,⟨Z1444,(R (R Z5052 u12 12) u120 120),Z1444,Z1444⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z5588 u100 100),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3199,(R Z6464 u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4732 u63 63) u127 127),(R Z7670 u88 88),(R Z774 u80 80)⟩,⟨(R u93 Z1581 93),(R (R Z5192 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,(R (R Z5728 u103 103) u120 120),Z2472,Z2472⟩,⟨Z3533,Z6604,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7106 u64 64),(R u1 Z103 1)⟩,⟨Z1119,(R (R (R Z4872 u8 8) u102 102) u120 120),Z7778,Z1119⟩,⟨Z1948,(R Z5345 u20 20),Z1948,Z1948⟩,⟨(R u113 Z2719 113),(R Z6062 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z4115 u12 12),(R Z7359 u98 98),(R (R Z402 u68 68) u88 88)⟩,⟨Z1344,(R (R (R Z4978 u12 12) u63 63) u127 127),(R Z7848 u64 64),Z1344⟩,⟨(R Z2184 u98 98),(R (R (R Z5480 u63 63) u102 102) u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2993 u124 124),(R Z6354 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4512 u63 63) u127 127),(R (R Z7596 u64 64) u98 98),Z555⟩,⟨(R u29 Z1477 29),(R (R Z5084 u20 20) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z5623 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R (R Z6492 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z900,(R Z4751 u8 8),(R Z7689 u98 98),Z900⟩,⟨(R (R Z1657 u80 80) u88 88),Z5224,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R (R (R Z5757 u100 100) u102 102) u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,Z6644,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3816,(R Z7151 u64 64),(R u1 Z195 1)⟩,⟨Z1167,(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z7795 u64 64),Z1167⟩,⟨Z2003,(R (R (R Z5386 u20 20) u102 102) u120 120),Z2003,Z2003⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6124 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z469,Z4203,(R Z7489 u88 88),Z469⟩,⟨Z1366,(R Z5000 u12 12),Z1366,Z1366⟩,⟨Z2220,Z5514,Z2220,Z2220⟩,⟨(R (R Z3050 u124 124) u127 127),Z6390,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),(R (R (R Z4587 u63 63) u100 100) u127 127),(R Z7626 u64 64),(R Z614 u80 80)⟩,⟨(R u93 Z1497 93),(R Z5139 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R Z5659 u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3375,(R Z6542 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z954,(R Z4782 u8 8),Z7720,Z954⟩,⟨Z1736,(R Z5259 u102 102),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R (R (R Z5792 u102 102) u103 103) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3617,Z6683,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z6987,(R u65 Z26 65)⟩,⟨Z1019,(R Z4821 u8 8),(R Z7744 u98 98),Z1019⟩,⟨(R u4 Z1827 4),Z5296,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u49 Z2590 49),(R (R Z5842 u63 63) u127 127),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z285,Z3877,(R Z7248 u98 98),Z285⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4929 u12 12) u103 103),Z7818,(R (R Z1227 u8 8) u20 20)⟩,⟨(R u45 Z2089 45),(R Z5433 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2852,(R Z6194 u98 98),Z2852,Z2852⟩⟩,⟨⟨Z505,(R Z4334 u102 102),Z7531,Z505⟩,⟨Z1410,(R (R Z5030 u12 12) u103 103),Z1410,Z1410⟩,⟨(R u60 Z2245 60),(R (R Z5562 u103 103) u120 120),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6440,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4668,(R Z7658 u88 88),(R Z718 u80 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2397 45),(R Z5712 u100 100),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3493,Z6579,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,Z7055,(R u65 Z67 65)⟩,⟨Z1091,(R Z4852 u8 8),(R Z7764 u98 98),Z1091⟩,⟨(R u45 Z1886 45),(R (R Z5319 u20 20) u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z5879,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z331,(R Z4043 u8 8),Z7313,Z331⟩,⟨Z1323,(R (R Z4957 u12 12) u102 102),Z7834,Z1323⟩,⟨Z2158,(R (R Z5463 u63 63) u127 127),Z2158,Z2158⟩,⟨Z2942,Z6262,Z2942,Z2942⟩⟩,⟨⟨Z539,(R Z4435 u102 102),Z7559,Z539⟩,⟨Z1451,(R Z5064 u102 102),Z1451,Z1451⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5600 u103 103),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3209,(R Z6472 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4736 u8 8) u12 12),(R Z7674 u88 88),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),(R (R Z5198 u20 20) u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2483 u80 80),(R Z5734 u120 120),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3540,Z6612,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R Z7117 u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1140,(R (R Z4878 u8 8) u103 103),Z7782,Z1140⟩,⟨Z1983,(R (R (R Z5362 u20 20) u63 63) u127 127),Z1983,Z1983⟩,⟨Z2743,Z6082,Z2743,Z2743⟩⟩,⟨⟨Z406,Z4136,Z7372,Z406⟩,⟨Z1348,(R (R Z4982 u12 12) u102 102),Z1348,Z1348⟩,⟨(R Z2188 u98 98),(R Z5490 u120 120),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2998 u124 124),(R Z6364 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z559,Z4547,Z7600,Z559⟩,⟨(R u93 Z1485 93),(R Z5098 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z5636,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,Z6510,Z3337,Z3337⟩⟩,⟨⟨Z908,(R Z4763 u8 8),Z7697,Z908⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5230,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3579,Z6658,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3829,Z7156,(R u65 Z227 65)⟩,⟨Z1191,(R Z4907 u12 12),Z7801,Z1191⟩,⟨Z2033,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z2033,Z2033⟩,⟨Z2787,(R Z6132 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R Z481 u12 12),Z4227,Z7499,(R Z481 u12 12)⟩,⟨Z1374,(R (R Z5004 u12 12) u103 103),Z1374,Z1374⟩,⟨Z2224,Z5526,Z2224,Z2224⟩,⟨(R u60 Z3056 60),(R Z6402 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z618,(R Z4596 u102 102),(R Z7638 u88 88),Z618⟩,⟨(R u29 Z1501 29),(R Z5144 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),(R (R Z5668 u100 100) u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,(R Z6547 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z962,(R (R (R Z4789 u8 8) u20 20) u100 100),Z7725,Z962⟩,⟨Z1772,Z5266,Z1772,Z1772⟩,⟨(R u49 Z2532 49),(R (R (R Z5801 u63 63) u102 102) u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,Z6692,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z6700 u64 64),(R u1 Z8 1)⟩,⟨Z971,(R Z4801 u8 8),(R Z7733 u98 98),Z971⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5278 u102 102),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2555 113),(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z255,Z3859,Z7168,Z255⟩,⟨(R Z1197 u88 88),(R Z4915 u12 12),(R Z7807 u64 64),(R Z1197 u88 88)⟩,⟨Z2042,(R Z5406 u20 20),Z2042,Z2042⟩,⟨(R (R Z2835 u120 120) u127 127),Z6146,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z491,(R (R Z4252 u63 63) u127 127),(R Z7505 u88 88),Z491⟩,⟨Z1388,(R (R Z5014 u12 12) u100 100),Z1388,Z1388⟩,⟨Z2232,(R Z5534 u103 103),Z2232,Z2232⟩,⟨(R u60 Z3067 60),Z6414,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4619 u63 63) u102 102) u127 127),(R (R Z7645 u88 88) u98 98),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5153 u100 100) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3456,(R Z6556 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z7006,Z35⟩,⟨(R Z1039 u68 68),(R (R Z4830 u8 8) u103 103),(R Z7749 u98 98),(R Z1039 u68 68)⟩,⟨(R u4 Z1833 4),(R (R Z5302 u63 63) u127 127),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u113 Z2605 113),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z3991 u8 8),Z7260,(R Z297 u102 102)⟩,⟨(R u93 Z1281 93),(R (R (R Z4936 u12 12) u63 63) u127 127),Z7823,(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z5442 u63 63) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2864 u64 64),Z6218,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z510,(R Z4355 u120 120),Z7539,Z510⟩,⟨(R u60 Z1417 60),(R Z5040 u12 12),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2254 60),(R Z5573 u120 120),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3180 u64 64),(R Z6450 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z724,(R Z4693 u120 120),(R Z7663 u88 88),Z724⟩,⟨(R u29 Z1554 29),Z5178,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u16 Z2442 16),(R Z5718 u102 102),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3501,Z6588,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,Z7087,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R (R (R Z4859 u8 8) u100 100) u102 102),Z7771,Z1107⟩,⟨Z1937,(R Z5328 u20 20),Z1937,Z1937⟩,⟨Z2681,Z6030,Z2681,Z2681⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4058 u12 12) u20 20),(R Z7335 u88 88),(R Z348 u103 103)⟩,⟨Z1332,(R (R (R Z4965 u12 12) u63 63) u127 127),(R Z7841 u64 64),Z1332⟩,⟨Z2165,(R (R Z5469 u100 100) u120 120),Z2165,Z2165⟩,⟨(R u60 Z2961 60),Z6274,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z545,Z4464,(R Z7571 u88 88),Z545⟩,⟨(R Z1463 u124 124),(R Z5069 u120 120),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z5608 u100 100) u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z6480 u88 88),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4741 u8 8) u12 12) u100 100),(R (R Z7681 u64 64) u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1628 u64 64),Z5211,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z5742 u63 63) u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,Z6624,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z162 4) u8 8) u12 12) u20 20),Z3774,(R Z7131 u98 98),(R (R (R (R u4 Z162 4) u8 8) u12 12) u20 20)⟩,⟨(R Z1145 u88 88),(R Z4887 u8 8),Z7788,(R Z1145 u88 88)⟩,⟨Z1990,(R (R (R Z5372 u20 20) u63 63) u127 127),Z1990,Z1990⟩,⟨Z2753,Z6092,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z446 65),Z4163,Z7384,(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z4990 u12 12) u63 63) u127 127),Z1356,Z1356⟩,⟨Z2204,(R (R Z5498 u63 63) u127 127),Z2204,Z2204⟩,⟨(R u60 Z3009 60),Z6376,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z564,(R (R Z4554 u100 100) u102 102),Z7608,Z564⟩,⟨(R u93 Z1490 93),Z5113,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z5646 u63 63) u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3355,Z6527,Z3355,Z3355⟩⟩,⟨⟨Z926,(R Z4771 u8 8),Z7708,Z926⟩,⟨Z1723,(R Z5238 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,(R Z6670 u64 64),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z6710 u64 64),(R u65 Z19 65)⟩,⟨Z982,(R Z4808 u8 8),(R Z7737 u98 98),Z982⟩,⟨Z1819,(R (R (R Z5284 u63 63) u102 102) u127 127),Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R (R Z5824 u103 103) u120 120),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3864,Z7207,(R Z268 u8 8)⟩,⟨Z1203,(R (R Z4921 u12 12) u20 20),(R Z7811 u64 64),Z1203⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R Z5413 u20 20) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6156,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z498,Z4314,(R Z7512 u98 98),Z498⟩,⟨Z1395,(R (R (R (R Z5020 u12 12) u63 63) u100 100) u127 127),Z1395,Z1395⟩,⟨Z2238,(R (R Z5541 u63 63) u127 127),Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),Z6424,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4643 u103 103),(R (R Z7649 u88 88) u98 98),(R u16 Z682 16)⟩,⟨(R u29 Z1510 29),(R Z5158 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),(R (R Z5697 u63 63) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3463,(R (R Z6566 u64 64) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3691,Z7017,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u29 Z1044 29),(R (R Z4839 u8 8) u100 100),(R Z7754 u98 98),(R u29 Z1044 29)⟩,⟨(R u4 Z1837 4),(R Z5308 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u113 Z2615 113),(R Z5858 u120 120),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z314,(R (R Z4012 u8 8) u100 100),Z7285,Z314⟩,⟨(R u93 Z1293 93),(R (R (R Z4943 u12 12) u20 20) u102 102),Z7827,(R u93 Z1293 93)⟩,⟨Z2144,(R (R Z5453 u63 63) u127 127),Z2144,Z2144⟩,⟨(R u49 Z2895 49),Z6242,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,(R Z4384 u100 100),Z7543,Z525⟩,⟨Z1440,(R (R (R Z5046 u12 12) u63 63) u127 127),Z1440,Z1440⟩,⟨Z2272,(R (R Z5580 u63 63) u127 127),Z2272,Z2272⟩,⟨Z3195,(R Z6458 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z771 u80 80),(R Z4715 u120 120),(R Z7667 u88 88),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5186 u63 63) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2466,(R (R (R Z5724 u63 63) u102 102) u127 127),Z2466,Z2466⟩,⟨Z3528,Z6596,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z7099,(R u1 Z100 1)⟩,⟨Z1114,(R (R (R Z4864 u8 8) u100 100) u120 120),(R Z7775 u64 64),Z1114⟩,⟨Z1945,(R (R Z5336 u20 20) u120 120),Z1945,Z1945⟩,⟨(R u113 Z2708 113),Z6050,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4083 u12 12) u100 100),(R (R Z7342 u64 64) u88 88),(R Z352 u103 103)⟩,⟨Z1337,(R (R Z4971 u12 12) u103 103),(R Z7845 u64 64),Z1337⟩,⟨Z2175,(R Z5475 u102 102),Z2175,Z2175⟩,⟨Z2979,(R Z6292 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z550,Z4487,(R Z7590 u98 98),Z550⟩,⟨(R u29 Z1472 29),(R (R Z5078 u20 20) u100 100),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R Z5615 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z6486 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4747 u8 8) u12 12) u120 120),(R (R Z7686 u64 64) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5218 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2506 113),(R (R (R Z5749 u63 63) u120 120) u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,Z6634,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z166 4) u8 8) u12 12) u20 20),Z3800,(R Z7144 u64 64),(R (R (R (R u4 Z166 4) u8 8) u12 12) u20 20)⟩,⟨Z1154,(R (R (R Z4897 u8 8) u63 63) u127 127),Z7792,Z1154⟩,⟨Z1998,(R (R Z5377 u20 20) u100 100),Z1998,Z1998⟩,⟨Z2778,Z6114,Z2778,Z2778⟩⟩,⟨⟨Z459,(R (R Z4188 u63 63) u127 127),Z7393,Z459⟩,⟨Z1360,(R (R Z4994 u12 12) u103 103),Z1360,Z1360⟩,⟨Z2212,(R Z5504 u120 120),Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),Z6384,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z607,(R Z4563 u100 100),(R Z7617 u64 64),Z607⟩,⟨(R u93 Z1494 93),(R (R Z5126 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z5653 u100 100),Z2329,Z2329⟩,⟨Z3368,(R Z6536 u98 98),Z3368,Z3368⟩⟩,⟨⟨Z933,(R (R Z4776 u8 8) u103 103),Z7713,Z933⟩,⟨Z1733,(R (R Z5246 u63 63) u127 127),Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,Z6676,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R Z6974 u88 88),(R u65 Z23 65)⟩,⟨Z986,(R Z4815 u8 8),(R Z7741 u98 98),Z986⟩,⟨Z1824,(R (R (R Z5291 u63 63) u103 103) u127 127),Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R (R Z5833 u103 103) u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,Z3874,(R Z7230 u88 88),Z276⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4926 u12 12),Z7815,(R (R Z1222 u8 8) u20 20)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z5422 u102 102),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨Z2846,Z6182,Z2846,Z2846⟩⟩,⟨⟨Z502,Z4327,(R Z7524 u98 98),Z502⟩,⟨Z1407,(R (R (R Z5025 u12 12) u102 102) u120 120),Z1407,Z1407⟩,⟨Z2242,(R Z5553 u102 102),Z2242,Z2242⟩,⟨Z3105,Z6432,Z3105,Z3105⟩⟩,⟨⟨Z696,Z4655,(R Z7653 u88 88),Z696⟩,⟨(R u93 Z1530 93),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),(R (R Z5708 u100 100) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3488,Z6574,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,Z7029,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z7759 u98 98),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),(R Z5316 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2645 60),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4029 u8 8),(R Z7308 u88 88),(R Z325 u8 8)⟩,⟨Z1315,(R (R (R (R Z4951 u12 12) u20 20) u63 63) u127 127),(R Z7831 u64 64),Z1315⟩,⟨Z2154,Z5457,Z2154,Z2154⟩,⟨(R u113 Z2933 113),(R Z6255 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4407 u120 120),Z7549,(R Z533 u12 12)⟩,⟨Z1445,(R (R (R (R Z5053 u12 12) u63 63) u120 120) u127 127),Z1445,Z1445⟩,⟨(R Z2291 u124 124),(R (R Z5597 u63 63) u127 127),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3205,(R Z6466 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z776,(R (R Z4733 u8 8) u12 12),(R Z7671 u88 88),Z776⟩,⟨(R u93 Z1582 93),(R Z5193 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2473,(R Z5730 u103 103),Z2473,Z2473⟩,⟨Z3534,Z6606,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R (R Z7108 u88 88) u98 98),(R u1 Z104 1)⟩,⟨Z1120,(R (R Z4874 u8 8) u102 102),Z7779,Z1120⟩,⟨Z1949,(R Z5350 u20 20),Z1949,Z1949⟩,⟨Z2731,Z6066,Z2731,Z2731⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (R Z4119 u12 12) u63 63) u127 127),(R Z7360 u98 98),(R (R Z403 u80 80) u88 88)⟩,⟨Z1345,(R Z4979 u12 12),(R Z7850 u64 64),Z1345⟩,⟨Z2185,(R (R Z5484 u103 103) u120 120),Z2185,Z2185⟩,⟨(R Z2994 u124 124),(R Z6356 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z556,(R Z4519 u102 102),Z7597,Z556⟩,⟨(R u29 Z1479 29),(R (R (R Z5087 u20 20) u63 63) u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R Z6496 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z901,(R Z4757 u8 8),(R Z7690 u98 98),Z901⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5226 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),(R (R Z5759 u100 100) u102 102),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3574,(R Z6652 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z218,Z3823,Z7152,Z218⟩,⟨Z1169,(R Z4904 u12 12),Z7797,Z1169⟩,⟨Z2030,(R (R Z5388 u20 20) u102 102),Z2030,Z2030⟩,⟨(R (R Z2784 u102 102) u120 120),Z6126,(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨Z478,(R Z4215 u100 100),Z7493,Z478⟩,⟨Z1368,(R (R (R Z5001 u12 12) u63 63) u127 127),Z1368,Z1368⟩,⟨Z2221,(R Z5517 u120 120),Z2221,Z2221⟩,⟨(R Z3051 u127 127),Z6396,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R Z4588 u63 63) u100 100) u127 127),(R Z7629 u64 64),(R Z615 u68 68)⟩,⟨(R u93 Z1498 93),(R Z5140 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R (R Z5662 u63 63) u127 127),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R Z6544 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4783 u8 8) u63 63) u127 127),Z7721,(R Z957 u20 20)⟩,⟨Z1737,Z5261,Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3618,(R Z6686 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z6991 u64 64),(R u65 Z27 65)⟩,⟨Z1024,(R (R Z4822 u8 8) u120 120),(R Z7745 u98 98),Z1024⟩,⟨(R u4 Z1828 4),(R (R Z5297 u63 63) u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u49 Z2591 49),(R Z5843 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z3878,(R Z7249 u98 98),Z287⟩,⟨Z1254,(R Z4930 u12 12),Z7819,Z1254⟩,⟨(R u109 Z2110 109),(R Z5434 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2853,(R Z6196 u98 98),Z2853,Z2853⟩⟩,⟨⟨Z506,(R Z4336 u102 102),Z7532,Z506⟩,⟨Z1411,(R (R (R Z5032 u12 12) u103 103) u120 120),Z1411,Z1411⟩,⟨Z2247,(R (R (R Z5565 u63 63) u103 103) u127 127),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6442,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4671 u63 63) u127 127),(R (R Z7659 u64 64) u88 88),(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),Z5172,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z5713 u100 100) u120 120),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,Z6580,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,Z7063,(R u65 Z69 65)⟩,⟨Z1095,(R Z4854 u8 8),(R (R Z7765 u64 64) u98 98),Z1095⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5322 u20 20),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z5906 u88 88),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩⟩,⟨⟨Z332,(R (R (R Z4045 u8 8) u63 63) u127 127),Z7323,Z332⟩,⟨Z1327,(R (R Z4958 u12 12) u103 103),Z7835,Z1327⟩,⟨Z2159,(R (R Z5464 u100 100) u102 102),Z2159,Z2159⟩,⟨Z2946,Z6264,Z2946,Z2946⟩⟩,⟨⟨Z541,(R Z4436 u102 102),(R Z7563 u64 64),Z541⟩,⟨Z1453,(R Z5065 u103 103),Z1453,Z1453⟩,⟨(R u45 Z2297 45),Z5601,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3306,(R Z6474 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4737 u8 8) u12 12),(R (R Z7677 u64 64) u88 88),(R u16 Z793 16)⟩,⟨(R Z1604 u127 127),(R Z5201 u20 20),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2484 u80 80),Z5736,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3542,Z6614,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7125,(R u65 Z128 65)⟩,⟨Z1141,(R (R (R Z4879 u8 8) u103 103) u120 120),Z7783,Z1141⟩,⟨Z1984,(R (R Z5363 u20 20) u100 100),Z1984,Z1984⟩,⟨Z2744,Z6086,Z2744,Z2744⟩⟩,⟨⟨(R u1 Z408 1),Z4147,Z7374,(R u1 Z408 1)⟩,⟨Z1349,(R (R Z4983 u12 12) u103 103),Z1349,Z1349⟩,⟨Z2189,Z5492,Z2189,Z2189⟩,⟨Z2999,Z6366,Z2999,Z2999⟩⟩,⟨⟨Z560,(R (R Z4549 u63 63) u127 127),Z7601,Z560⟩,⟨(R u93 Z1486 93),(R (R Z5101 u63 63) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),(R (R Z5637 u63 63) u127 127),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,Z6512,Z3339,Z3339⟩⟩,⟨⟨Z920,(R (R (R Z4767 u8 8) u63 63) u127 127),Z7698,Z920⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5231 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5769 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3585,Z6660,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3830,Z7159,(R u65 Z232 65)⟩,⟨Z1193,(R Z4910 u12 12),(R Z7802 u64 64),Z1193⟩,⟨Z2035,(R (R Z5399 u20 20) u120 120),Z2035,Z2035⟩,⟨Z2797,Z6134,Z2797,Z2797⟩⟩,⟨⟨(R Z483 u12 12),Z4235,(R Z7500 u64 64),(R Z483 u12 12)⟩,⟨Z1377,(R Z5006 u12 12),Z1377,Z1377⟩,⟨Z2225,(R Z5528 u120 120),Z2225,Z2225⟩,⟨(R u60 Z3060 60),(R Z6404 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4603 u102 102),(R Z7639 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5147 u63 63) u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z5670 u100 100),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R Z6548 u98 98),Z3422,Z3422⟩⟩,⟨⟨Z967,(R (R (R Z4790 u8 8) u20 20) u102 102),Z7728,Z967⟩,⟨Z1788,(R (R Z5267 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u113 Z2549 113),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,Z6694,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z6704,(R u1 Z9 1)⟩,⟨Z972,(R Z4802 u8 8),(R Z7734 u98 98),Z972⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5279 u102 102),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2557 113),(R (R (R Z5816 u63 63) u102 102) u127 127),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z257,Z3860,(R Z7169 u64 64),Z257⟩,⟨(R Z1198 u88 88),(R Z4916 u12 12),Z7808,(R Z1198 u88 88)⟩,⟨Z2044,(R (R (R Z5407 u20 20) u63 63) u127 127),Z2044,Z2044⟩,⟨(R (R Z2836 u103 103) u120 120),Z6150,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z492,(R Z4265 u20 20),(R Z7506 u88 88),Z492⟩,⟨Z1389,(R (R Z5015 u12 12) u100 100),Z1389,Z1389⟩,⟨Z2235,Z5535,Z2235,Z2235⟩,⟨(R u60 Z3068 60),Z6416,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4620 u63 63) u102 102) u127 127),(R (R Z7646 u88 88) u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5155 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),(R Z5689 u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3458,(R Z6560 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3684,Z7007,(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4831 u8 8),(R Z7750 u98 98),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u4 Z1834 4),(R Z5303 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u113 Z2612 113),(R (R Z5852 u63 63) u127 127),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z298 u102 102),(R Z3999 u8 8),(R Z7264 u64 64),(R Z298 u102 102)⟩,⟨(R u93 Z1286 93),(R (R Z4939 u12 12) u20 20),Z7824,(R u93 Z1286 93)⟩,⟨Z2133,(R Z5444 u100 100),Z2133,Z2133⟩,⟨(R Z2865 u64 64),(R Z6232 u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z511,(R Z4356 u120 120),Z7540,Z511⟩,⟨(R u60 Z1420 60),(R (R (R Z5041 u12 12) u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2256 60),Z5575,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3181 u64 64),(R Z6451 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4703,(R Z7664 u88 88),(R u16 Z729 16)⟩,⟨(R u29 Z1555 29),(R Z5179 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u16 Z2450 16),(R Z5719 u102 102),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3505,Z6590,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,Z7088,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R Z4861 u8 8) u100 100),Z7772,Z1108⟩,⟨Z1940,(R Z5329 u20 20),Z1940,Z1940⟩,⟨(R u49 Z2682 49),Z6034,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4065 u12 12),(R Z7336 u88 88),(R Z349 u103 103)⟩,⟨Z1333,(R Z4968 u12 12),(R Z7842 u64 64),Z1333⟩,⟨Z2166,(R Z5471 u100 100),Z2166,Z2166⟩,⟨(R u60 Z2962 60),Z6276,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z546,(R (R Z4467 u63 63) u127 127),(R (R Z7577 u64 64) u88 88),Z546⟩,⟨(R Z1464 u124 124),(R (R Z5072 u63 63) u127 127),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 Z2303 45),(R Z5610 u100 100),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z6481 u88 88),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4742 u8 8) u12 12) u102 102),(R Z7682 u88 88),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1639,(R Z5213 u102 102),Z1639,Z1639⟩,⟨(R u49 Z2494 49),Z5745,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3550,(R Z6626 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z163 4) u8 8) u12 12),Z3793,(R Z7132 u98 98),(R (R (R u4 Z163 4) u8 8) u12 12)⟩,⟨(R Z1147 u88 88),(R (R (R Z4888 u8 8) u63 63) u127 127),Z7789,(R Z1147 u88 88)⟩,⟨Z1994,(R (R (R Z5373 u20 20) u100 100) u102 102),Z1994,Z1994⟩,⟨Z2754,Z6094,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z447 65),(R Z4175 u120 120),Z7386,(R u65 Z447 65)⟩,⟨Z1357,(R Z4991 u12 12),Z1357,Z1357⟩,⟨Z2209,(R Z5499 u120 120),Z2209,Z2209⟩,⟨Z3015,Z6378,Z3015,Z3015⟩⟩,⟨⟨Z594,(R (R Z4555 u100 100) u102 102),(R Z7611 u64 64),Z594⟩,⟨(R u93 Z1491 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R Z5648 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3357,(R Z6532 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z930,(R Z4773 u8 8),Z7709,Z930⟩,⟨Z1725,(R Z5239 u103 103),Z1725,Z1725⟩,⟨(R u113 Z2521 113),(R Z5781 u100 100),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3595,(R Z6672 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R Z6712 u64 64),(R u65 Z20 65)⟩,⟨Z983,(R (R Z4809 u8 8) u120 120),(R Z7738 u98 98),Z983⟩,⟨Z1820,(R Z5285 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R (R (R Z5827 u63 63) u103 103) u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z269 u8 8),Z3866,Z7208,(R Z269 u8 8)⟩,⟨Z1205,(R Z4922 u12 12),Z7812,Z1205⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2841,Z6162,Z2841,Z2841⟩⟩,⟨⟨Z499,Z4316,Z7514,Z499⟩,⟨Z1396,(R (R (R Z5021 u12 12) u102 102) u103 103),Z1396,Z1396⟩,⟨Z2239,(R Z5544 u100 100),Z2239,Z2239⟩,⟨(R u60 Z3076 60),Z6426,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4644 u103 103),(R (R Z7650 u88 88) u98 98),(R u16 Z684 16)⟩,⟨(R u93 Z1527 93),(R Z5159 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R (R Z5701 u63 63) u127 127),Z2382,Z2382⟩,⟨Z3464,(R (R Z6568 u64 64) u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,Z7019,(R u1 Z41 1)⟩,⟨(R u29 Z1056 29),(R (R Z4840 u8 8) u102 102),(R Z7755 u98 98),(R u29 Z1056 29)⟩,⟨(R u4 Z1838 4),(R (R (R Z5309 u63 63) u120 120) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u113 Z2616 113),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,(R (R Z4015 u8 8) u102 102),(R Z7286 u64 64),Z320⟩,⟨Z1304,(R (R Z4946 u12 12) u20 20),Z7828,Z1304⟩,⟨Z2145,(R Z5454 u100 100),Z2145,Z2145⟩,⟨(R u113 Z2921 113),(R Z6246 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R Z4388 u102 102),Z7544,Z528⟩,⟨Z1441,(R (R Z5047 u12 12) u120 120),Z1441,Z1441⟩,⟨Z2275,(R (R (R Z5583 u63 63) u120 120) u127 127),Z2275,Z2275⟩,⟨Z3197,(R Z6460 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z4719 u63 63) u120 120) u127 127),(R Z7668 u88 88),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5188 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2467,(R Z5725 u103 103),Z2467,Z2467⟩,⟨Z3530,(R Z6598 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7100,(R u1 Z101 1)⟩,⟨Z1116,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127),Z7776,Z1116⟩,⟨Z1946,(R (R (R Z5339 u20 20) u63 63) u127 127),Z1946,Z1946⟩,⟨(R u113 Z2713 113),(R Z6054 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,(R (R Z4084 u12 12) u100 100),(R Z7354 u98 98),Z383⟩,⟨Z1342,(R Z4973 u12 12),Z7846,Z1342⟩,⟨Z2178,(R Z5476 u102 102),Z2178,Z2178⟩,⟨Z2990,Z6350,Z2990,Z2990⟩⟩,⟨⟨Z551,Z4507,(R Z7592 u98 98),Z551⟩,⟨(R u29 Z1473 29),(R (R Z5079 u20 20) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R Z6488 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4749 u8 8) u12 12),(R (R Z7687 u64 64) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5220,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z5752 u63 63) u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3569,Z6636,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z167 4) u8 8) u12 12) u20 20),Z3811,Z7145,(R (R (R (R u4 Z167 4) u8 8) u12 12) u20 20)⟩,⟨Z1155,(R (R Z4899 u8 8) u120 120),(R Z7793 u64 64),Z1155⟩,⟨Z1999,(R (R (R Z5378 u20 20) u100 100) u120 120),Z1999,Z1999⟩,⟨(R (R Z2781 u102 102) u120 120),Z6118,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨Z465,Z4195,Z7395,Z465⟩,⟨Z1362,(R Z4996 u12 12),Z1362,Z1362⟩,⟨Z2217,(R (R (R Z5505 u63 63) u120 120) u127 127),Z2217,Z2217⟩,⟨(R (R Z3048 u124 124) u127 127),Z6386,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4583 u100 100),Z7624,(R (R Z612 u68 68) u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5137 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z5654 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3370,(R Z6538 u98 98),Z3370,Z3370⟩⟩,⟨⟨Z934,(R Z4777 u8 8),Z7715,Z934⟩,⟨Z1734,Z5251,Z1734,Z1734⟩,⟨(R u49 Z2525 49),(R (R (R Z5788 u63 63) u100 100) u127 127),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3615,Z6680,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R Z6975 u88 88),(R u65 Z24 65)⟩,⟨Z988,(R (R Z4816 u8 8) u100 100),(R Z7742 u98 98),Z988⟩,⟨(R u4 Z1825 4),Z5292,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u49 Z2588 49),(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,Z3875,(R Z7231 u88 88),Z281⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4927 u12 12) u100 100),(R Z7816 u64 64),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2083,Z5424,Z2083,Z2083⟩,⟨Z2847,(R Z6186 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z503,Z4328,(R Z7526 u98 98),Z503⟩,⟨Z1408,(R (R Z5027 u12 12) u102 102),Z1408,Z1408⟩,⟨Z2243,(R (R (R Z5558 u63 63) u102 102) u127 127),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6434,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z714,(R Z4659 u120 120),(R Z7654 u88 88),Z714⟩,⟨(R u93 Z1531 93),(R Z5165 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R Z5710 u100 100),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3489,Z6576,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R Z7030 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R Z4850 u8 8) u102 102),(R Z7761 u98 98),(R u93 Z1082 93)⟩,⟨(R u45 Z1879 45),(R (R Z5317 u20 20) u100 100),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2651 u20 20),(R (R Z5868 u63 63) u127 127),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z328,(R Z4031 u8 8),(R Z7310 u98 98),Z328⟩,⟨Z1321,(R Z4954 u12 12),(R Z7832 u64 64),Z1321⟩,⟨Z2156,Z5458,Z2156,Z2156⟩,⟨(R u113 Z2934 113),(R Z6256 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4419 u63 63) u127 127),Z7550,(R Z534 u12 12)⟩,⟨Z1447,(R (R (R Z5056 u12 12) u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5598 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3207,(R Z6468 u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4734 u8 8) u12 12),(R (R Z7672 u64 64) u88 88),(R u16 Z780 16)⟩,⟨(R u93 Z1590 93),(R Z5194 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2475,(R (R (R Z5731 u63 63) u103 103) u127 127),Z2475,Z2475⟩,⟨Z3536,Z6608,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R Z7110 u88 88),(R u65 Z125 65)⟩,⟨Z1131,(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127),Z7780,Z1131⟩,⟨Z1950,(R (R (R Z5351 u20 20) u63 63) u127 127),Z1950,Z1950⟩,⟨Z2734,Z6070,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z4120 u12 12) u63 63) u127 127),Z7364,(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨Z1346,(R Z4980 u12 12),(R Z7851 u64 64),Z1346⟩,⟨(R Z2186 u98 98),(R (R (R Z5487 u63 63) u103 103) u127 127),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2995 u124 124),Z6358,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z557,Z4527,Z7598,Z557⟩,⟨(R u29 Z1483 29),(R Z5092 u100 100),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6498,Z3333,Z3333⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4759 u8 8) u102 102),(R Z7691 u98 98),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5227 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3575,Z6654,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,Z7153,(R u65 Z221 65)⟩,⟨Z1172,(R (R Z4905 u12 12) u20 20),Z7798,Z1172⟩,⟨Z2031,(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),Z2031,Z2031⟩,⟨(R Z2785 u102 102),(R Z6130 u98 98),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z479,(R Z4219 u102 102),Z7494,Z479⟩,⟨Z1369,(R (R Z5002 u12 12) u100 100),Z1369,Z1369⟩,⟨Z2222,(R (R Z5520 u63 63) u127 127),Z2222,Z2222⟩,⟨(R u60 Z3054 60),(R Z6398 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z4592 u102 102) u103 103),Z7630,(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1499 93),Z5141,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),(R Z5666 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R Z6545 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4785 u8 8) u20 20),(R Z7722 u64 64),(R Z959 u20 20)⟩,⟨Z1765,Z5262,Z1765,Z1765⟩,⟨(R u49 Z2530 49),(R (R Z5798 u102 102) u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3619,(R Z6688 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R Z6999 u98 98),(R u65 Z28 65)⟩,⟨Z1030,(R (R (R Z4825 u8 8) u63 63) u127 127),(R Z7746 u98 98),Z1030⟩,⟨Z1830,Z5298,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z5845,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z290,Z3879,(R Z7250 u98 98),Z290⟩,⟨(R u29 Z1255 29),(R Z4931 u12 12),Z7820,(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,Z6198,Z2856,Z2856⟩⟩,⟨⟨Z507,(R Z4340 u103 103),Z7534,Z507⟩,⟨Z1412,(R (R (R (R Z5035 u12 12) u63 63) u103 103) u127 127),Z1412,Z1412⟩,⟨(R u60 Z2248 60),(R Z5568 u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6444,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4672 u63 63) u127 127),(R Z7660 u88 88),(R Z720 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5174 u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),(R Z5715 u100 100),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,Z6582,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3721,Z7064,(R (R Z87 u68 68) u98 98)⟩,⟨Z1096,(R (R Z4855 u8 8) u120 120),(R (R Z7767 u64 64) u98 98),Z1096⟩,⟨Z1925,(R (R Z5323 u20 20) u120 120),Z1925,Z1925⟩,⟨(R (R Z2678 u100 100) u124 124),Z5931,(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z334,(R (R (R Z4047 u8 8) u63 63) u127 127),Z7324,Z334⟩,⟨Z1328,(R Z4960 u12 12),(R Z7836 u64 64),Z1328⟩,⟨Z2160,(R (R Z5465 u100 100) u103 103),Z2160,Z2160⟩,⟨(R u60 Z2950 60),Z6266,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z542,Z4444,(R Z7566 u64 64),Z542⟩,⟨Z1456,Z5066,Z1456,Z1456⟩,⟨(R u45 Z2298 45),(R Z5604 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z6476 u88 88),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),(R (R Z4738 u8 8) u12 12),(R Z7678 u88 88),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨Z1606,(R (R Z5204 u20 20) u120 120),Z1606,Z1606⟩,⟨(R Z2485 u80 80),(R (R Z5737 u63 63) u127 127),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3543,Z6616,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R Z7128 u98 98),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),(R (R Z4881 u8 8) u103 103),Z7785,(R Z1142 u88 88)⟩,⟨Z1985,(R (R Z5364 u20 20) u102 102),Z1985,Z1985⟩,⟨Z2748,Z6088,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z434 65),(R Z4151 u100 100),Z7377,(R u65 Z434 65)⟩,⟨Z1353,(R Z4984 u12 12),Z1353,Z1353⟩,⟨Z2197,(R (R Z5493 u63 63) u127 127),Z2197,Z2197⟩,⟨(R u60 Z3002 60),Z6368,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z561,(R (R Z4551 u63 63) u127 127),(R Z7604 u64 64),Z561⟩,⟨(R u93 Z1487 93),Z5104,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z5638,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,Z6514,Z3351,Z3351⟩⟩,⟨⟨Z921,(R (R Z4768 u8 8) u20 20),Z7699,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5233,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5772 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3586,Z6664,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3832,(R Z7162 u64 64),(R u65 Z233 65)⟩,⟨Z1194,(R (R Z4911 u12 12) u100 100),Z7803,Z1194⟩,⟨Z2036,(R Z5401 u20 20),Z2036,Z2036⟩,⟨Z2803,Z6136,Z2803,Z2803⟩⟩,⟨⟨Z486,Z4245,(R (R Z7502 u88 88) u98 98),Z486⟩,⟨Z1380,(R Z5007 u12 12),Z1380,Z1380⟩,⟨Z2229,(R (R Z5531 u63 63) u127 127),Z2229,Z2229⟩,⟨(R u60 Z3061 60),Z6406,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4607 u102 102) u120 120),(R Z7640 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),(R (R Z5148 u100 100) u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3427,(R Z6550 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z968,(R (R Z4794 u8 8) u20 20),Z7730,Z968⟩,⟨Z1789,(R (R Z5268 u100 100) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R (R Z5807 u102 102) u120 120),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,Z6695,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R Z6706 u64 64),(R u1 Z12 1)⟩,⟨Z979,(R (R Z4804 u8 8) u102 102),(R Z7735 u98 98),Z979⟩,⟨(R Z1815 u100 100),(R (R Z5281 u102 102) u120 120),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2574 u98 98),(R (R Z5819 u103 103) u120 120),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z266,Z3861,(R Z7172 u64 64),Z266⟩,⟨(R Z1199 u88 88),(R (R Z4917 u12 12) u120 120),Z7809,(R Z1199 u88 88)⟩,⟨Z2047,(R (R Z5408 u20 20) u120 120),Z2047,Z2047⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6154,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z496,(R (R Z4274 u20 20) u100 100),(R Z7508 u88 88),Z496⟩,⟨Z1391,(R (R Z5016 u12 12) u100 100),Z1391,Z1391⟩,⟨Z2236,(R Z5538 u120 120),Z2236,Z2236⟩,⟨(R u60 Z3072 60),Z6418,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4627 u103 103),(R (R Z7647 u88 88) u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),(R (R Z5692 u63 63) u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3460,(R Z6562 u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3686,Z7011,(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4836 u8 8),(R Z7751 u98 98),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1835,Z5305,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z5855,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4010 u8 8) u100 100),Z7266,(R Z299 u102 102)⟩,⟨(R u93 Z1287 93),(R (R Z4941 u12 12) u20 20),Z7825,(R u93 Z1287 93)⟩,⟨Z2136,(R Z5445 u102 102),Z2136,Z2136⟩,⟨(R Z2866 u64 64),Z6238,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,Z4363,Z7541,Z512⟩,⟨(R u60 Z1426 60),(R (R Z5043 u12 12) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2259 60),(R (R Z5576 u63 63) u127 127),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R Z3182 u64 64),(R (R Z6454 u88 88) u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z750,(R (R Z4707 u63 63) u127 127),(R Z7665 u88 88),Z750⟩,⟨(R u29 Z1556 29),(R (R Z5182 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2453 16),(R (R Z5721 u102 102) u120 120),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3506,Z6594,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,Z7091,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1109,(R (R Z4862 u8 8) u100 100),Z7773,Z1109⟩,⟨Z1941,(R (R Z5332 u20 20) u103 103),Z1941,Z1941⟩,⟨(R u49 Z2687 49),Z6038,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4079 u12 12),(R Z7339 u88 88),(R Z350 u103 103)⟩,⟨Z1335,(R (R Z4969 u12 12) u100 100),Z7843,Z1335⟩,⟨Z2172,(R (R (R Z5472 u63 63) u100 100) u127 127),Z2172,Z2172⟩,⟨Z2965,Z6278,Z2965,Z2965⟩⟩,⟨⟨Z547,(R (R Z4468 u63 63) u127 127),(R Z7588 u98 98),Z547⟩,⟨(R Z1465 u124 124),(R Z5073 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2306 45),(R Z5612 u100 100),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R Z6482 u88 88),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4743 u8 8) u12 12) u103 103),(R Z7683 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5215,Z1645,Z1645⟩,⟨(R u49 Z2497 49),(R (R Z5746 u63 63) u127 127),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3563,Z6630,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z3794,Z7138,(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨Z1148,(R (R (R Z4893 u8 8) u63 63) u127 127),(R Z7790 u64 64),Z1148⟩,⟨Z1995,(R (R Z5375 u20 20) u100 100),Z1995,Z1995⟩,⟨Z2757,Z6096,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),Z4183,Z7389,(R u65 Z452 65)⟩,⟨Z1358,(R (R Z4992 u12 12) u100 100),Z1358,Z1358⟩,⟨Z2210,Z5501,Z2210,Z2210⟩,⟨Z3045,Z6380,Z3045,Z3045⟩⟩,⟨⟨Z595,(R (R Z4556 u100 100) u102 102),Z7613,Z595⟩,⟨(R u93 Z1492 93),(R Z5117 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z5649 u63 63) u120 120) u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R Z6534 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z931,(R (R Z4774 u8 8) u100 100),(R Z7711 u64 64),Z931⟩,⟨Z1729,(R Z5243 u120 120),Z1729,Z1729⟩,⟨Z2522,(R (R (R Z5782 u63 63) u100 100) u127 127),Z2522,Z2522⟩,⟨Z3596,Z6673,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,Z6925,(R u65 Z21 65)⟩,⟨Z984,(R Z4811 u8 8),(R Z7739 u98 98),Z984⟩,⟨Z1821,(R (R Z5288 u103 103) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R (R Z5828 u103 103) u120 120),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,Z7210,(R Z270 u8 8)⟩,⟨Z1210,(R Z4923 u12 12),Z7813,Z1210⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R Z5417 u20 20) u63 63) u127 127),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z2843,(R Z6168 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z500,Z4319,(R Z7522 u98 98),Z500⟩,⟨Z1402,(R (R Z5022 u12 12) u102 102),Z1402,Z1402⟩,⟨Z2240,(R Z5546 u100 100),Z2240,Z2240⟩,⟨(R (R u60 Z3077 60) u64 64),Z6428,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u16 Z685 16),(R (R (R Z4647 u63 63) u103 103) u127 127),(R (R (R Z7651 u64 64) u88 88) u98 98),(R u16 Z685 16)⟩,⟨(R u93 Z1528 93),(R (R Z5161 u102 102) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z5704 u63 63) u120 120) u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3469,Z6570,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,Z7020,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R (R Z4841 u8 8) u103 103),(R Z7757 u98 98),(R u93 Z1070 93)⟩,⟨Z1839,(R (R Z5312 u63 63) u127 127),Z1839,Z1839⟩,⟨(R u113 Z2617 113),(R (R Z5862 u63 63) u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4019 u8 8) u103 103),Z7287,(R Z321 u8 8)⟩,⟨Z1307,(R (R (R Z4948 u12 12) u20 20) u120 120),(R Z7829 u64 64),Z1307⟩,⟨Z2150,(R Z5455 u102 102),Z2150,Z2150⟩,⟨(R u113 Z2927 113),(R Z6248 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,Z4403,Z7547,Z530⟩,⟨Z1442,(R (R (R Z5050 u12 12) u63 63) u127 127),Z1442,Z1442⟩,⟨Z2281,(R (R Z5586 u63 63) u127 127),Z2281,Z2281⟩,⟨Z3198,(R Z6462 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4731 u63 63) u127 127),(R Z7669 u88 88),(R Z773 u80 80)⟩,⟨(R u93 Z1580 93),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,(R Z5726 u103 103),Z2469,Z2469⟩,⟨Z3531,(R Z6600 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7102,(R u1 Z102 1)⟩,⟨Z1117,(R (R Z4869 u8 8) u102 102),Z7777,Z1117⟩,⟨Z1947,(R (R Z5342 u20 20) u100 100),Z1947,Z1947⟩,⟨(R u113 Z2714 113),Z6058,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z4087 u12 12) u102 102),(R Z7356 u98 98),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1343,(R (R Z4975 u12 12) u120 120),(R Z7847 u64 64),Z1343⟩,⟨(R Z2183 u98 98),(R Z5479 u102 102),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2991,Z6352,Z2991,Z2991⟩⟩,⟨⟨Z554,(R (R Z4511 u63 63) u127 127),(R Z7593 u98 98),Z554⟩,⟨(R u29 Z1474 29),(R Z5081 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R (R Z5621 u102 102) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R (R Z6490 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z883,(R (R (R (R Z4750 u8 8) u12 12) u63 63) u127 127),(R Z7688 u98 98),Z883⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5221 u63 63) u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R (R (R Z5753 u100 100) u102 102) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3570,Z6640,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3813,Z7148,Z194⟩,⟨Z1158,(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127),Z7794,Z1158⟩,⟨Z2001,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z2001,Z2001⟩,⟨(R Z2782 u120 120),(R Z6122 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z466,Z4196,(R Z7396 u64 64),Z466⟩,⟨Z1363,(R (R Z4998 u12 12) u120 120),Z1363,Z1363⟩,⟨Z2219,(R (R Z5508 u63 63) u127 127),Z2219,Z2219⟩,⟨(R Z3049 u124 124),Z6388,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R (R Z4586 u63 63) u100 100) u127 127),Z7625,(R (R Z613 u68 68) u80 80)⟩,⟨(R u93 Z1496 93),(R Z5138 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z5655 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,(R Z6540 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z936,(R Z4779 u8 8),Z7716,Z936⟩,⟨Z1735,(R (R Z5257 u63 63) u127 127),Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R (R Z5791 u102 102) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3616,Z6681,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R Z6978 u88 88),(R u65 Z25 65)⟩,⟨Z1017,(R (R Z4818 u8 8) u103 103),(R Z7743 u98 98),Z1017⟩,⟨Z1826,(R Z5294 u120 120),Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R (R (R Z5837 u63 63) u103 103) u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z284,Z3876,(R Z7234 u88 88),Z284⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4928 u12 12) u102 102),(R Z7817 u64 64),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u45 Z2084 45),(R Z5427 u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,(R Z6188 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z504,(R Z4332 u100 100),(R (R Z7530 u64 64) u98 98),Z504⟩,⟨Z1409,(R (R (R (R Z5028 u12 12) u63 63) u102 102) u127 127),Z1409,Z1409⟩,⟨Z2244,(R Z5560 u103 103),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6436,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z715,Z4667,(R Z7656 u88 88),Z715⟩,⟨(R u93 Z1532 93),(R (R Z5168 u103 103) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),(R Z5711 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3491,Z6578,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R Z7035 u64 64),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R (R Z4851 u8 8) u103 103),(R (R Z7762 u64 64) u98 98),(R u93 Z1083 93)⟩,⟨(R u45 Z1880 45),(R (R Z5318 u20 20) u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z5871 u63 63) u120 120) u127 127),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z329,(R (R Z4035 u8 8) u120 120),Z7312,Z329⟩,⟨Z1322,(R Z4955 u12 12),Z7833,Z1322⟩,⟨Z2157,(R Z5460 u120 120),Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z6258,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4427,(R Z7551 u64 64),(R Z536 u12 12)⟩,⟨Z1450,Z5059,Z1450,Z1450⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z5599 u102 102),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3208,(R Z6470 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z781 16),(R (R (R Z4735 u8 8) u12 12) u20 20),(R Z7673 u88 88),(R u16 Z781 16)⟩,⟨(R u93 Z1591 93),(R Z5197 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2478,Z5732,Z2478,Z2478⟩,⟨Z3538,Z6610,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R Z7111 u88 88),(R u65 Z126 65)⟩,⟨Z1138,(R (R Z4876 u8 8) u103 103),(R Z7781 u64 64),Z1138⟩,⟨Z1980,(R (R Z5353 u20 20) u100 100),Z1980,Z1980⟩,⟨Z2737,Z6078,Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),Z4132,(R Z7369 u64 64),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨Z1347,(R (R Z4981 u12 12) u100 100),(R Z7852 u64 64),Z1347⟩,⟨(R Z2187 u98 98),Z5488,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2996 u124 124),(R Z6362 u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z558,Z4535,Z7599,Z558⟩,⟨(R u93 Z1484 93),(R Z5093 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5633,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z6508,Z3335,Z3335⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4760 u8 8) u103 103),(R (R Z7696 u64 64) u98 98),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5228,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3578,Z6656,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3827,Z7154,(R u65 Z226 65)⟩,⟨Z1190,(R Z4906 u12 12),Z7799,Z1190⟩,⟨Z2032,(R (R (R Z5393 u20 20) u103 103) u120 120),Z2032,Z2032⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6131 u98 98),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4223 u103 103),Z7496,(R Z480 u12 12)⟩,⟨Z1370,(R (R Z5003 u12 12) u102 102),Z1370,Z1370⟩,⟨Z2223,(R Z5523 u102 102),Z2223,Z2223⟩,⟨(R u60 Z3055 60),(R Z6400 u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R Z4595 u102 102),(R Z7632 u64 64),(R (R Z617 u68 68) u80 80)⟩,⟨Z1500,Z5142,Z1500,Z1500⟩,⟨(R u45 Z2335 45),(R Z5667 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3413,(R Z6546 u98 98),Z3413,Z3413⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4788 u8 8) u20 20),Z7724,(R Z960 u20 20)⟩,⟨Z1770,(R Z5264 u120 120),Z1770,Z1770⟩,⟨(R u49 Z2531 49),(R Z5800 u102 102),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3620,Z6690,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3679,Z7001,(R u65 Z30 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R Z4827 u8 8),(R (R Z7747 u64 64) u98 98),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u4 Z1831 4),(R Z5299 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u113 Z2603 113),(R (R Z5846 u63 63) u127 127),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3881,(R Z7251 u98 98),(R Z295 u102 102)⟩,⟨(R u29 Z1260 29),(R Z4932 u12 12),Z7821,(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),(R Z5439 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,Z6210,Z2859,Z2859⟩⟩,⟨⟨Z508,Z4343,Z7535,Z508⟩,⟨Z1413,(R Z5036 u12 12),Z1413,Z1413⟩,⟨(R u60 Z2250 60),(R (R Z5571 u63 63) u127 127),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,(R Z6446 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4691 u63 63) u127 127),(R Z7661 u88 88),(R Z721 u80 80)⟩,⟨(R u93 Z1536 93),Z5176,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,Z6584,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7082,Z88⟩,⟨Z1098,(R Z4857 u8 8),Z7769,Z1098⟩,⟨Z1930,(R Z5325 u20 20),Z1930,Z1930⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),Z5939,(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩⟩,⟨⟨Z340,(R (R (R Z4048 u8 8) u63 63) u127 127),Z7325,Z340⟩,⟨Z1329,(R (R Z4962 u12 12) u120 120),(R Z7839 u64 64),Z1329⟩,⟨Z2161,(R Z5466 u100 100),Z2161,Z2161⟩,⟨(R u60 Z2958 60),Z6270,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z543,Z4451,(R (R Z7568 u88 88) u98 98),Z543⟩,⟨(R Z1461 u124 124),Z5067,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2299 45),Z5606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6478 u88 88),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),(R (R Z4739 u8 8) u12 12),(R Z7679 u88 88),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u16 Z1620 16),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2486 u80 80),(R Z5739 u120 120),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3545,Z6620,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R Z7129 u98 98),(R u65 Z130 65)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),(R Z7786 u64 64),(R Z1143 u88 88)⟩,⟨Z1987,(R Z5368 u20 20),Z1987,Z1987⟩,⟨Z2749,Z6089,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),(R Z4155 u102 102),Z7378,(R u65 Z440 65)⟩,⟨Z1354,(R (R Z4987 u12 12) u120 120),Z1354,Z1354⟩,⟨Z2198,(R Z5495 u120 120),Z2198,Z2198⟩,⟨(R u60 Z3003 60),Z6369,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z562,(R (R Z4552 u63 63) u127 127),Z7605,Z562⟩,⟨(R u93 Z1488 93),Z5109,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),(R (R Z5642 u63 63) u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,Z6518,Z3352,Z3352⟩⟩,⟨⟨Z922,(R Z4769 u8 8),Z7703,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5234 u63 63) u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,Z6666,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z244,Z3854,Z7164,Z244⟩,⟨(R Z1195 u88 88),(R (R Z4912 u12 12) u102 102),Z7804,(R Z1195 u88 88)⟩,⟨Z2038,(R (R (R Z5402 u20 20) u63 63) u127 127),Z2038,Z2038⟩,⟨Z2806,Z6138,Z2806,Z2806⟩⟩,⟨⟨Z488,Z4247,(R Z7503 u88 88),Z488⟩,⟨Z1382,(R (R Z5008 u12 12) u120 120),Z1382,Z1382⟩,⟨Z2230,(R Z5532 u100 100),Z2230,Z2230⟩,⟨(R u60 Z3062 60),(R Z6410 u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4608 u102 102) u120 120),(R (R Z7643 u88 88) u98 98),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5150 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),(R Z5678 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3452,(R Z6552 u98 98),Z3452,Z3452⟩⟩,⟨⟨Z969,(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127),(R Z7731 u64 64),Z969⟩,⟨Z1811,(R (R Z5273 u100 100) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2552 113),(R Z5809 u102 102),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,Z6696,Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33629 ok33629)
