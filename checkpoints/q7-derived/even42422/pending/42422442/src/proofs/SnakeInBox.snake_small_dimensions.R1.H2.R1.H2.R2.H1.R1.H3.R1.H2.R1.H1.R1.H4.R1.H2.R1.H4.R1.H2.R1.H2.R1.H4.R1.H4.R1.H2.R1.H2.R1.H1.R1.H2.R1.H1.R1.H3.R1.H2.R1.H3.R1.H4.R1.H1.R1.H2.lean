import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s25095 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95668450738206) (lf 57349) (lf 57349)) (node (lf 90673421238057828838834188) (lf 810743593928343582) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644899552838074382) (lf 6789140486433576091660) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140753663525096)) (node (node (lf 1138699) (lf 918839882200670272) (lf 1138699) (lf 1138699)) (node (lf 93091568025196665124454420) (lf 8855446056262632734764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622395033) (lf 1153055654555844622) (lf 123709622395033) (lf 123709622395033)) (lf 210014640521278)) (node (node (lf 5704687637) (lf 774698305979777040) (lf 5704687637) (lf 5704687637)) (node (lf 1414164371881738282) (lf 9298239989218691383372) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1876131) (lf 135250937036836) (lf 1876131) (lf 1876131)) (lf 3522875)) (node (node (lf 794649) (lf 7822194189957278826520) (lf 794649) (lf 794649)) (node (lf 46734143692805) (lf 1269808) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925227) (lf 134152767569976) (lf 1925227) (lf 1925227)) (lf 3473789))) (node (node (node (lf 1597587) (lf 13086867486) (lf 1597587) (lf 1597587)) (node (lf 25841409253391) (lf 918834384642424862) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400518164) (lf 118756651761676) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 134706483601589)) (node (node (lf 112709673787531) (lf 1135019267223158860) (lf 112709673787531) (lf 112709673787531)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 118757188632596) (lf 2056415) (lf 2056415)) (lf 3293443)) (node (node (lf 30238650327059) (lf 7084369458605781860368) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 85221681004558) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 118758396592166) (lf 7315693637) (lf 7315693637)) (lf 3457357)) (node (node (lf 11611185285) (lf 810731501045317656) (lf 11611185285) (lf 11611185285)) (node (lf 43435608825863) (lf 1130537659237564472) (lf 43435608825863) (lf 43435608825863)) (node (lf 130307900154029) (lf 129755526299716) (lf 130307900154029) (lf 130307900154029)) (lf 878296495001272336))) (node (node (node (lf 13221666949) (lf 900827139401121836) (lf 13221666949) (lf 13221666949)) (node (lf 35737416622125) (lf 1008916274136809502) (lf 35737416622125) (lf 35737416622125)) (node (lf 16577667283) (lf 90169483231246) (lf 16577667283) (lf 16577667283)) (lf 7986913385)) (node (node (lf 43432789794827) (lf 1135039060579942512) (lf 43432789794827) (lf 43432789794827)) (node (lf 100617327796375) (lf 8855446060660679245876) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 828744798566744086) (lf 8389369933) (lf 8389369933)) (lf 3522845)) (node (node (lf 31337759301653) (lf 8855337954478412857360) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 1107986671322202160) (lf 7449944167) (lf 7449944167)) (lf 3408225)) (node (node (lf 127005875364007) (lf 8855301930079440338968) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270277) (lf 972886381565771846) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 129756868477016) (lf 7584211023) (lf 7584211023)) (lf 1135014318145765392))) (node (node (node (lf 11208417415) (lf 1008901984982138926) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 1135039055815114782) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 108861181181966) (lf 1777753) (lf 1777753)) (lf 2056435)) (node (node (lf 9731956877) (lf 810727101253795856) (lf 9731956877) (lf 9731956877)) (node (lf 11511056563710617616408) (lf 9298059838636526469184) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1843423) (lf 828752495148138532) (lf 1843423) (lf 1843423)) (lf 3457327)) (node (node (lf 172045) (lf 810731499300306968) (lf 172045) (lf 172045)) (node (lf 106115624304824) (lf 1130537657895387172) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 1062968266563715120) (lf 16040911015) (lf 16040911015)) (lf 3342703)) (node (node (lf 7181017131) (lf 1134990677303214104) (lf 7181017131) (lf 7181017131)) (node (lf 112713566560397) (lf 16510050422) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 17181868148) (lf 62129856946281) (lf 62129856946281)) (lf 107212584894488)))) (node (node (node (node (lf 1138821) (lf 98960543219742) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 95662746484766) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 91268860657676) (lf 14295916691) (lf 14295916691)) (lf 16577880275)) (node (node (lf 13624254603) (lf 1080969471201927232) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447589) (lf 7379562416274619760686) (lf 103916265447589) (lf 103916265447589)) (node (lf 761931) (lf 9002749779680795328532) (lf 761931) (lf 761931)) (lf 141304224686273)) (node (node (lf 117110136283283) (lf 9297933711458680799248) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548443) (lf 9298240000213807661152) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 9003074047650059616292) (lf 1892515) (lf 1892515)) (lf 3178821)) (node (node (lf 4362280977) (lf 6715398552731947221016) (lf 4362280977) (lf 4362280977)) (node (lf 117111747322053) (lf 130852286480432) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906726059) (lf 9002983986652628320312) (lf 15906726059) (lf 15906726059)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 123158389325854) (lf 4630618117) (lf 4630618117)) (node (lf 91277957880799342247591950) (lf 1080963973643681822) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510599237781) (lf 134149814779916) (lf 121510599237781) (lf 121510599237781)) (lf 134705544077493)) (node (node (lf 112711552868493) (lf 131952334995534) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508503) (lf 8855256909476329340980) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 134150351650836) (lf 1728667) (lf 1728667)) (lf 3482023)) (node (node (lf 10256632912558071889926) (lf 8264961079325340647440) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094074925) (lf 1130534357884059662) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 134151559610406) (lf 6778560549) (lf 6778560549)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 9297969744653746339864) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1130512371275055172) (lf 15503794375) (lf 15503794375)) (node (lf 132507057627309) (lf 17181474884) (lf 132507057627309) (lf 132507057627309)) (lf 878300893047848976))) (node (node (node (lf 2617368583) (lf 954857689941966892) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688721) (lf 1008918473160097822) (lf 62125695688721) (lf 62125695688721)) (node (lf 16577667271) (lf 9529851918) (lf 16577667271) (lf 16577667271)) (lf 7986815033)) (node (node (lf 96216999387271) (lf 6641512492847125954576) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653869361651925142) (lf 8855301946572114755638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 101165136543766) (lf 15101305037) (lf 15101305037)) (lf 3195173)) (node (node (lf 5972893717) (lf 8855355968876922372112) (lf 5972893717) (lf 5972893717)) (node (lf 516151) (lf 1130511268676403222) (lf 516151) (lf 516151)) (node (lf 7986864231) (lf 1044942872669356080) (lf 7986864231) (lf 7986864231)) (lf 3195235)) (node (node (lf 15637733541) (lf 7822320290746845429784) (lf 15637733541) (lf 15637733541)) (node (lf 1663051) (lf 1130534361642156102) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 17181638744) (lf 7449927759) (lf 7449927759)) (lf 774708756306296856))) (node (node (node (lf 13490069639) (lf 918841538447507508) (lf 13490069639) (lf 13490069639)) (node (lf 16308953267) (lf 7822230229749414133804) (lf 16308953267) (lf 16308953267)) (node (lf 48933972287513) (lf 129751902421006) (lf 48933972287513) (lf 48933972287513)) (lf 1711436585663037500)) (node (node (lf 10134659219) (lf 918813493921300496) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 1080969471202017344) (lf 12953526455) (lf 12953526455)) (node (lf 141302345474265) (lf 101166076067876) (lf 141302345474265) (lf 141302345474265)) (lf 3244337)) (node (node (lf 10551960982613777367054) (lf 918817891967811608) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140750441922744) (lf 1130511269750145062) (lf 140750441922744) (lf 140750441922744)) (node (lf 1908841) (lf 1099008059235991600) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 11745452171) (lf 8855446045267516456984) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 1130531064315183192) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171752) (lf 1153049062452035672) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1008895936929988632)))) (node (node (node (node (lf 1138823) (lf 105564055535646) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674252) (lf 1135002771930857502) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 46734814781461) (lf 1098955282677366796) (lf 46734814781461) (lf 46734814781461)) (lf 2007157)) (node (node (lf 1155085) (lf 1080973869248479299) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 8265006131814288850990) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558297154291384394) (lf 1107966880112836628) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 141304157569216)) (node (node (lf 810731505810817156) (lf 8264925050528321617936) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564827) (lf 1130494775330652172) (lf 1564827) (lf 1564827)) (node (lf 1990851) (lf 972868784883105830) (lf 1990851) (lf 1990851)) (lf 3211591)) (node (node (lf 1368227) (lf 7822203197156533583896) (lf 1368227) (lf 1368227)) (node (lf 125907840311429) (lf 138005219033136) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129722712141) (lf 9003074058645175894072) (lf 62129722712141) (lf 62129722712141)) (lf 3506559))) (node (node (node (lf 1155205) (lf 138546787147806) (lf 1155205) (lf 1155205)) (node (lf 131403384971407) (lf 105558351282206) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470204565) (lf 9076770938758344933388) (lf 134704470204565) (lf 134704470204565)) (lf 1103514964915290292)) (node (node (lf 918828891648401546) (lf 138551552344142) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93696104730989123407855638) (lf 9298023803242437673012) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 1153049057888632852) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 100615582834823) (lf 7527136352371890192400) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107757) (lf 1130494775867523092) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 9076870032243798425638) (lf 15638241445) (lf 15638241445)) (lf 3424597)) (node (node (lf 10847144912193109418018) (lf 819738700300075032) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729259987013) (lf 1044942876092203076) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 118760544075846) (lf 139104127393965) (lf 139104127393965)) (lf 918841536031588368))) (node (node (node (lf 4765048839) (lf 1135001675037114412) (lf 4765048839) (lf 4765048839)) (node (lf 11215908654132681342992) (lf 123151745400862) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716375) (lf 1107963581577953294) (lf 16577716375) (lf 16577716375)) (lf 7852466233)) (node (node (lf 95667176464522) (lf 7526956208386795044880) (lf 95667176464522) (lf 95667176464522)) (node (lf 1515577) (lf 8855355989767643299894) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 118757322850326) (lf 16980353229) (lf 16980353229)) (lf 3211559)) (node (node (lf 12416393367) (lf 8265096187314162008080) (lf 12416393367) (lf 12416393367)) (node (lf 12953575607) (lf 1130531059885998102) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 14496235568) (lf 7986798631) (lf 7986798631)) (lf 3228009)) (node (node (lf 1515685) (lf 918817892102406168) (lf 1515685) (lf 1515685)) (node (lf 1053954476615417994) (lf 16846094424) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192058031) (lf 135255500439656) (lf 132507192058031) (lf 132507192058031)) (lf 819744752580083736))) (node (node (node (lf 1187973) (lf 1080962877555081268) (lf 1187973) (lf 1187973)) (node (lf 64324987412517) (lf 7379562415175108132908) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973286937) (lf 8560262105793049591822) (lf 5973286937) (lf 5973286937)) (lf 141304224719085)) (node (node (lf 14161207443) (lf 1080943082922557456) (lf 14161207443) (lf 14161207443)) (node (lf 106115288703129) (lf 8265096218100487585864) (lf 106115288703129) (lf 106115288703129)) (node (lf 140752589668572) (lf 107763145932836) (lf 140752589668572) (lf 140752589668572)) (lf 3522869)) (node (node (lf 794655) (lf 1080947480969068568) (lf 794655) (lf 794655)) (node (lf 614467) (lf 1130531060959739942) (lf 614467) (lf 614467)) (node (lf 13282160193960349040712) (lf 1108019656671526960) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3449251)) (node (node (lf 24741897609229) (lf 819749693805658142) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1130537662458789992) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303419363565) (lf 1153055660595642472) (lf 141303419363565) (lf 141303419363565)) (lf 1080947480969371672)))) (node (node (node (node (lf 1204363) (lf 109962102112286) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 1008905279020367902) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632900) (lf 8707691942095406694412) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852564533)) (node (node (lf 42334217707533) (lf 112163272900684) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759956) (lf 1008901980485697582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056413) (lf 9076626827968315326484) (lf 2056413) (lf 2056413)) (lf 3162371)) (node (node (lf 954862087049461892) (lf 7527082309176361648144) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1400987) (lf 1130533258238197772) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 9002839861568947552294) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 10773348927599370608674) (lf 6715425574329711493144) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8412670170696942895236) (lf 16845832248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792233005) (lf 1153056756886061112) (lf 68726792233005) (lf 68726792233005)) (lf 89619861585936))) (node (node (node (lf 10000375941) (lf 810742501865848876) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1135012667535654942) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9002984002601856041108) (lf 81373390077966) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 974903)) (node (node (lf 25840603766799) (lf 1135023662652096579) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015777091751) (lf 8265060178308352278580) (lf 105015777091751) (lf 105015777091751)) (node (lf 794717) (lf 1153055654958497812) (lf 794717) (lf 794717)) (lf 3277079)) (node (node (lf 12282159239) (lf 8855301925681393827856) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 1130511268542185492) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 12348489776) (lf 16443547845) (lf 16443547845)) (lf 3473755)) (node (node (lf 12282355879) (lf 7527136356769936703512) (lf 12282355879) (lf 12282355879)) (node (lf 13490512069) (lf 1130538759554515012) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368015970476) (lf 134153707094086) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1008913528579162128))) (node (node (node (lf 1630343) (lf 864786796906020910) (lf 1630343) (lf 1630343)) (node (lf 11216124835161333661712) (lf 1080980466318344222) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568621060246) (lf 8560117990604973473806) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 1693418338862694456)) (node (node (lf 1140973581) (lf 8855121781696298680336) (lf 1140973581) (lf 1140973581)) (node (lf 3825655833) (lf 7527172407557188288576) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 134150485868566) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 14564139161) (lf 9298167898639304491024) (lf 14564139161) (lf 14564139161)) (node (lf 4362543153) (lf 16845668388) (lf 4362543153) (lf 4362543153)) (node (lf 15638257863) (lf 16375513136) (lf 15638257863) (lf 15638257863)) (lf 3244397)) (node (node (lf 127555698213028) (lf 9298077831044803428376) (lf 127555698213028) (lf 127555698213028)) (node (lf 12249052438445024641036) (lf 16846258284) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131957436268718) (lf 135255768875116) (lf 131957436268718) (lf 131957436268718)) (lf 918817891968114712))) (node (node (node (lf 13490135185) (lf 1008906383028650038) (lf 13490135185) (lf 13490135185)) (node (lf 64324987297813) (lf 8265042159511796252716) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 9003056021156922195982) (lf 15101272265) (lf 15101272265)) (lf 9445872513899808129212)) (node (node (lf 3556974613) (lf 6715389541134645952528) (lf 3556974613) (lf 3556974613)) (node (lf 499755) (lf 9298167929425630068808) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (lf 3178809)) (node (node (lf 4362330129) (lf 7084324427007554584600) (lf 4362330129) (lf 4362330129)) (node (lf 1663171) (lf 1130538757541249062) (lf 1663171) (lf 1663171)) (node (lf 16175145189) (lf 118759604551736) (lf 16175145189) (lf 16175145189)) (lf 3375485)) (node (node (lf 59926403915789) (lf 954857684640038942) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197523471) (lf 1130538762775740532) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731837160) (lf 1153056760912593012) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 155659) (lf 95662008287262) (lf 155659) (lf 155659)) (node (lf 90673421238059478307602444) (lf 819750793317302302) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1728595) (lf 90169349013516) (lf 1728595) (lf 1728595)) (lf 1990771)) (node (node (lf 1006739467) (lf 105558351306816) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740197) (lf 8264952088618760306734) (lf 101716973740197) (lf 101716973740197)) (node (lf 1008925627771322520) (lf 82473304375316) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 210014103650366)) (node (node (lf 83418980840614172431630340) (lf 7822194185559232315408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 1080987063388209230) (lf 1564861) (lf 1564861)) (node (lf 1925351) (lf 17181212708) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 532497) (lf 8264916047727113371672) (lf 532497) (lf 532497)) (node (lf 97926681079912863791333380) (lf 2056240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 135252279214136) (lf 7449976939) (lf 7449976939)) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 116553870237726) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 100060793061406) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311307530437) (lf 127552744914956) (lf 119311307530437) (lf 119311307530437)) (lf 139104664461525)) (node (node (lf 112711552835723) (lf 1135019264605519939) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339772796967) (lf 9298167915131978907694) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826971) (lf 127553281785876) (lf 1826971) (lf 1826971)) (lf 3326211)) (node (node (lf 30238650327047) (lf 7527091316375616405520) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575917) (lf 10403037198) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605)) (lf 3490125)) (node (node (lf 15369347237) (lf 7822230218754297856024) (lf 15369347237) (lf 15369347237)) (node (lf 98531217785703672605851654) (lf 1130538758749208632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507057823949) (lf 130855037943876) (lf 132507057823949) (lf 132507057823949)) (lf 783715955024183312))) (node (node (node (lf 13221798021) (lf 918828892922937388) (lf 13221798021) (lf 13221798021)) (node (lf 26941189365777) (lf 1080973869248479262) (lf 26941189365777) (lf 26941189365777)) (node (lf 14564352151) (lf 747675606690611214) (lf 14564352151) (lf 14564352151)) (lf 7986913369)) (node (node (lf 43433863667727) (lf 684626310210977808) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968320663) (lf 9298167918430513791028) (lf 135801968320663) (lf 135801968320663)) (node (lf 761933) (lf 10066722838) (lf 761933) (lf 761933)) (lf 3359007)) (node (node (lf 48929945346069) (lf 9298059812248247402512) (lf 48929945346069) (lf 48929945346069)) (node (lf 532543) (lf 738675561106538518) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 891820483057057840) (lf 7986815079) (lf 7986815079)) (lf 3490145)) (node (node (lf 8486322024707295297670) (lf 9298023787849274884120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 1130522267014070342) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 130856380121176) (lf 7584210991) (lf 7584210991)) (lf 89620398456856))) (node (node (node (lf 13356032135) (lf 1080959579020197934) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 7084333445201925619756) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332425) (lf 9002902898769591320590) (lf 53332287332425) (lf 53332287332425)) (lf 2056427)) (node (node (lf 9731948684) (lf 819734300642754576) (lf 9731948684) (lf 9731948684)) (node (lf 106115288719541) (lf 7822338327135587500096) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 11006246948) (lf 1843297) (lf 1843297)) (lf 3522863)) (node (node (lf 761877) (lf 819738698689265688) (lf 761877) (lf 761877)) (node (lf 1153027620231151800) (lf 91269867372582) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781959) (lf 1071975465952673840) (lf 16577781959) (lf 16577781959)) (lf 3375473)) (node (node (lf 3154468875) (lf 8265096191712208519192) (lf 3154468875) (lf 3154468875)) (node (lf 130305886871693) (lf 16846340214) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946225) (lf 8781695132953935151192) (lf 62129856946225) (lf 62129856946225)) (lf 954852741401444376)))) (node (node (node (node (lf 1204357) (lf 100066497314846) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 954858784151683102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1990867) (lf 828739301008605196) (lf 1990867) (lf 1990867)) (lf 16577880243)) (node (node (lf 11476787339) (lf 1135012667535679552) (lf 11476787339) (lf 11476787339)) (node (lf 103916265447573) (lf 7527136368864564609070) (lf 103916265447573) (lf 103916265447573)) (node (lf 778323) (lf 91269397528596) (lf 778323) (lf 778323)) (lf 141304224555201)) (node (node (lf 99516071190661) (lf 7084333429808762830864) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056381) (lf 698136016963354636) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 1153055656032239652) (lf 1990891) (lf 1990891)) (lf 3195205)) (node (node (lf 303139) (lf 7084333434206809341976) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 134150821412912) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040943819) (lf 9076770962947600744504) (lf 16040943819) (lf 16040943819)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 131952334995486) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943850287122169870) (lf 1135007169977434142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 17181016076) (lf 134704738771141) (lf 134704738771141)) (lf 1135041812513980628)) (node (node (lf 774698310208405636) (lf 131948912164931) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 7379562419573154644020) (lf 30239992635415) (lf 30239992635415)) (node (lf 2056395) (lf 17181081620) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 10256632915856606773254) (lf 8855256889685120040976) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499765) (lf 1098963530759962638) (lf 499765) (lf 499765)) (node (lf 15906709733) (lf 17181229094) (lf 15906709733) (lf 15906709733)) (lf 3539279)) (node (node (lf 1368103) (lf 7084369463003828371480) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 13154607172) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127590605) (lf 8707836088069808390212) (lf 139104127590605) (lf 139104127590605)) (lf 819744752043212816))) (node (node (node (lf 4764852231) (lf 1008900885470511148) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 1080976068271767582) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564253847) (lf 972855590743572494) (lf 14564253847) (lf 14564253847)) (lf 7986683961)) (node (node (lf 783705509597364358) (lf 6715299469142098378768) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 8560117995003019984918) (lf 16980386013) (lf 16980386013)) (lf 3227941)) (node (node (lf 5973155865) (lf 9298077826646756917264) (lf 5973155865) (lf 5973155865)) (node (lf 4228243487) (lf 1130512368188047382) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 13288128560) (lf 7449927751) (lf 7449927751)) (lf 3342691)) (node (node (lf 1515687) (lf 8265042148516679974936) (lf 1515687) (lf 1515687)) (node (lf 5302231115) (lf 1130537660177088582) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 129757942218856) (lf 7449731119) (lf 7449731119)) (lf 878296495538143256))) (node (node (node (lf 1253511) (lf 98966985883700) (lf 1253511) (lf 1253511)) (node (lf 8929043885775664726162) (lf 8264952087519248678956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973385241) (lf 130851414065166) (lf 5973385241) (lf 5973385241)) (lf 1711436585662906428)) (node (node (lf 12013707411) (lf 79170071937040) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 9298113881832055013440) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564942040) (lf 8707691955289546227748) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3375413)) (node (node (lf 253977) (lf 83568118448152) (lf 253977) (lf 253977)) (node (lf 140750441906360) (lf 1130512369261789222) (lf 140750441906360) (lf 140750441906360)) (node (lf 7584161893) (lf 1099009158747635760) (lf 7584161893) (lf 7584161893)) (lf 3252619)) (node (node (lf 8633859947400709554314) (lf 9298167903037351002136) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629901) (lf 1130538760896692312) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657386792662171696) (lf 9076897081329353392216) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 1008889885857701912)))) (node (node (node (node (lf 1204359) (lf 105557613084702) (lf 1204359) (lf 1204359)) (node (lf 8707709974640019669132) (lf 819754091852234782) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 1107962482066325516) (lf 64327403610181) (lf 64327403610181)) (lf 7852679221)) (node (node (lf 5167489035) (lf 1080973874818842696) (lf 5167489035) (lf 5167489035)) (node (lf 134702322458773) (lf 8855301942174068244526) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 8707691946493453205524) (lf 1827037) (lf 1827037)) (lf 141304157438144)) (node (node (lf 954846693886673028) (lf 8855220860888101011472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056383) (lf 85221546786828) (lf 2056383) (lf 2056383)) (node (lf 1990819) (lf 1107976775717486630) (lf 1990819) (lf 1990819)) (lf 3227975)) (node (node (lf 1400995) (lf 8264925054926368129048) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1130511270958104632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68727060930637) (lf 9003083065844430651448) (lf 68727060930637) (lf 68727060930637)) (lf 3539327))) (node (node (node (lf 1220741) (lf 138551552344094) (lf 1220741) (lf 1220741)) (node (lf 131403384938639) (lf 954868679756480542) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002018649834406084) (lf 9003056020057410568204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041811574325428)) (node (node (lf 918828891447050372) (lf 1080980466318344259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104703966975552176150) (lf 7527172400960118521908) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510321749) (lf 9003074038853966594068) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 10268893319) (lf 864770298527350800) (lf 10268893319) (lf 10268893319)) (node (lf 1024061) (lf 85222083657748) (lf 1024061) (lf 1024061)) (node (lf 16443613413) (lf 9076897053841562697766) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 10847144907794593103878) (lf 8264961083723387158552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745223) (lf 1130531062973005892) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298240007368016167116) (lf 127556637229126) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 954870333050617872))) (node (node (node (lf 1171591) (lf 1135014320024813612) (lf 1171591) (lf 1171591)) (node (lf 11216124835161333678124) (lf 131948912164894) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16577519767) (lf 7231952417295469838350) (lf 16577519767) (lf 16577519767)) (lf 7047159865)) (node (node (lf 95667176464518) (lf 684626313432203280) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339772813337) (lf 1008906378532208694) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232471756) (lf 127553416003606) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3227943)) (node (node (lf 14563877015) (lf 8855391997673941401616) (lf 14563877015) (lf 14563877015)) (node (lf 12953575599) (lf 1130537656955863062) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 15570108464) (lf 6912794663) (lf 6912794663)) (lf 3309929)) (node (node (lf 15637880997) (lf 7822338305145354944536) (lf 15637880997) (lf 15637880997)) (node (lf 1679437) (lf 15570526312) (lf 1679437) (lf 1679437)) (node (lf 131957436268774) (lf 17181769832) (lf 131957436268774) (lf 131957436268774)) (lf 864780748853870616))) (node (node (node (lf 13490069637) (lf 1135006073083625524) (lf 13490069637) (lf 13490069637)) (node (lf 31339638464533) (lf 7527136367765052981292) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101272277) (lf 8781623034677966864398) (lf 15101272277) (lf 15101272277)) (lf 141304224653501)) (node (node (lf 7748434236364146507923) (lf 1134986279256309776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 8855392028460266979400) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668568) (lf 108862657576996) (lf 140752589668568) (lf 140752589668568)) (lf 3359031)) (node (node (lf 2080579601) (lf 1134990677302820888) (lf 2080579601) (lf 2080579601)) (node (lf 680003) (lf 1071947981182058534) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 140753863868464) (lf 132506789404873) (lf 132506789404873)) (lf 3539321)) (node (node (lf 26941055082509) (lf 864785690750451742) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464460) (lf 1130538761970434152) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 141303419363561) (lf 1153056760107286632) (lf 141303419363561) (lf 141303419363561)) (lf 1080971123154092056)))) (node (node (node (node (lf 1335435) (lf 109955995164702) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 1080962874132037662) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762089264516544363790356) (lf 107761535320076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7852433461)) (node (node (lf 5167751181) (lf 954875276826345539) (lf 5167751181) (lf 5167751181)) (node (lf 9002839869819446395028) (lf 1080959575597367342) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810587) (lf 107762072190996) (lf 1810587) (lf 1810587)) (lf 3187075)) (node (node (lf 954862087250813060) (lf 7822230214356251344912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056363) (lf 1130537656284774412) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 9076626837863919976486) (lf 7852597349) (lf 7852597349)) (lf 3408201)) (node (node (lf 10773348923200854310916) (lf 7084360455804573614104) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412670172895966150788) (lf 1130522266074546232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 110016382146554406048989228) (lf 108864805060676) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 79169333739536))) (node (node (node (lf 11074117765) (lf 878300894926897196) (lf 11074117765) (lf 11074117765)) (node (lf 1071952929991475342) (lf 918844280247222302) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 6124994650483552600078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880247)) (node (node (lf 43432789811215) (lf 1135030262339436640) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107859607) (lf 1008905279020580916) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 90170020102166) (lf 6241820749) (lf 6241820749)) (lf 3375389)) (node (node (lf 819738705199775878) (lf 9298023783451228373008) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058221) (lf 1130512368053829652) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1062950674377408560) (lf 16443547813) (lf 16443547813)) (lf 3490139)) (node (node (lf 15503581351) (lf 864774696573861912) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 140754334285892) (lf 14564270279) (lf 14564270279)) (node (lf 9298226494919463764140) (lf 135253218738246) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1080953530431176720))) (node (node (node (lf 10134610055) (lf 878307492130979886) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 1135023662652096542) (lf 1466419) (lf 1466419)) (node (lf 1108004269683425430) (lf 9076626824669780443150) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1693418338057388088)) (node (node (lf 26939175854093) (lf 9297843639466133225488) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362543157) (lf 900825483825446976) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 17181098006) (lf 778319) (lf 778319)) (lf 3391789)) (node (node (lf 972878684850667668) (lf 9298239956233342550032) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806208975238779568176) (lf 1044925283906158628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638257831) (lf 16509747248) (lf 15638257831) (lf 15638257831)) (lf 3309933)) (node (node (lf 1400875) (lf 954846689524039704) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 15973179502) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957436235950) (lf 17181802604) (lf 131957436235950) (lf 131957436235950)) (lf 918841536568459288))) (node (node (node (lf 1646737) (lf 1080963977066709046) (lf 1646737) (lf 1646737)) (node (lf 93089501971846011145191444) (lf 8855337969871575646252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101272217) (lf 9076842997451894620174) (lf 15101272217) (lf 15101272217)) (lf 9335178535360133824700)) (node (node (lf 5704458261) (lf 7084324422609508073488) (lf 5704458261) (lf 5704458261)) (node (lf 516147) (lf 9298239987019668127816) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 129753378816036) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 6509813777) (lf 7379472332187444281368) (lf 6509813777) (lf 6509813777)) (node (lf 1728707) (lf 138001057775664) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 127555697705016) (lf 15638241481) (lf 15638241481)) (lf 3391869)) (node (node (lf 90673421238059478307651620) (lf 1008900880973791262) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12322920488879339946054) (lf 140753998405750) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 132507124990184) (lf 94568939094046))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107214061027358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 864786790262095902) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 7969732107153134878732) (lf 1745107) (lf 1745107)) (lf 16577896691)) (node (node (lf 9597722763) (lf 954868679756505152) (lf 9597722763) (lf 9597722763)) (node (lf 101716973740181) (lf 7379517380278345973806) (lf 101716973740181) (lf 101716973740181)) (node (lf 778333) (lf 90169885884436) (lf 778333) (lf 778333)) (lf 1720439936224313406)) (node (node (lf 99516071190675) (lf 8264916043329066860560) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 9298167936022699835476) (lf 1548467) (lf 1548467)) (node (lf 1990887) (lf 8707836070477622345764) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 794641) (lf 8855211858086892765208) (lf 794641) (lf 794641)) (node (lf 97926681115941660810297348) (lf 138003205521456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 17181376568) (lf 16040960235) (lf 16040960235)) (lf 3539325))) (node (node (node (lf 1409392645) (lf 123156241842206) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 954863182198259742) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530389) (lf 129751768203276) (lf 119311307530389) (lf 119311307530389)) (lf 139104664461493)) (node (node (lf 95117487743109) (lf 1135019269370642508) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772698647) (lf 7084369478396991160372) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 129752305074196) (lf 1728715) (lf 1728715)) (lf 3416479)) (node (node (lf 84022336846697872777953286) (lf 819734302253563920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 532541) (lf 16845488142) (lf 532541) (lf 532541)) (node (lf 7852564549) (lf 129753513033766) (lf 7852564549) (lf 7852564549)) (lf 3359055)) (node (node (lf 12148056197) (lf 8264952076524132401176) (lf 12148056197) (lf 12148056197)) (node (lf 12027736542807803314182) (lf 140749837656120) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104396091597) (lf 134153572876356) (lf 139104396091597) (lf 139104396091597)) (lf 878297594512916496))) (node (node (node (lf 1105927) (lf 918841537910636588) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 1135017065582231582) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967054535) (lf 91268994875406) (lf 14967054535) (lf 14967054535)) (lf 7986913337)) (node (node (lf 81604190059559036492267526) (lf 6346364587667236257808) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7010591510958326464662) (lf 9298239976024551850036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1024093) (lf 1071939182068629526) (lf 1024093) (lf 1024093)) (lf 3490079)) (node (node (lf 3825410071) (lf 7822338300747308433424) (lf 3825410071) (lf 3825410071)) (node (lf 4228309039) (lf 85222217875478) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 13153894448) (lf 7047274567) (lf 7047274567)) (lf 3514795)) (node (node (lf 12416508069) (lf 7527172385566955733016) (lf 12416508069) (lf 12416508069)) (node (lf 15638143177) (lf 1044943975603830854) (lf 15638143177) (lf 15638143177)) (node (lf 62129856700463) (lf 134154915053656) (lf 62129856700463) (lf 62129856700463)) (lf 83567380250648))) (node (node (node (lf 10268844167) (lf 1135002774548742190) (lf 10268844167) (lf 10268844167)) (node (lf 16308936883) (lf 783720898397323308) (lf 16308936883) (lf 16308936883)) (node (lf 6510288981) (lf 118756785979406) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 1204243) (lf 864770297587548176) (lf 1204243) (lf 1204243)) (node (lf 12416639157) (lf 8855355995265201438784) (lf 12416639157) (lf 12416639157)) (node (lf 1585320401457348696) (lf 972867685371478052) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178801)) (node (node (lf 1279072875734794252) (lf 864774695634059288) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1153027620231151800) (lf 137999849750566) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577781927) (lf 1099005860212703280) (lf 16577781927) (lf 16577781927)) (lf 3408241)) (node (node (lf 11745468587) (lf 8855392002071987912728) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 2097403) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913457) (lf 9003056061838852423768) (lf 62129856913457) (lf 62129856913457)) (lf 954846689523949592)))) (node (node (node (node (lf 1335429) (lf 100060054863902) (lf 1335429) (lf 1335429)) (node (lf 1062952877763674276) (lf 1008901980485435422) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728659) (lf 9395634188) (lf 1728659) (lf 1728659)) (lf 16309182643)) (node (node (lf 13624270987) (lf 918844288233209928) (lf 13624270987) (lf 13624270987)) (node (lf 101716973625493) (lf 864786791201767470) (lf 101716973625493) (lf 101716973625493)) (node (lf 778315) (lf 9932505108) (lf 778315) (lf 778315)) (lf 141303419248833)) (node (node (lf 117108257235077) (lf 7379481334988652527632) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564851) (lf 1130484879725854732) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 828753594659766310) (lf 1925315) (lf 1925315)) (lf 3293509)) (node (node (lf 319523) (lf 7379481339386699038744) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 138005084799024) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943787) (lf 9003056044246666379320) (lf 16040943787) (lf 16040943787)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 131948912074782) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122137102) (lf 900825483422728222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119311307415701) (lf 8707836057283482812428) (lf 119311307415701) (lf 119311307415701)) (lf 1135041812513980596)) (node (node (lf 918813498284261508) (lf 131954482479182) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633159703) (lf 7822284277342989189172) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 8707836061681529323540) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 100615582834835) (lf 9297978747454954586128) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 8781623047872106397734) (lf 16443580645) (lf 16443580645)) (lf 3375445)) (node (node (lf 30239724199943) (lf 7379517368183718068248) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 16845930564) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 9002983993249698086980) (lf 139104127590573) (lf 139104127590573)) (lf 864780748316999696))) (node (node (node (lf 2617434119) (lf 1080958479508570156) (lf 2617434119) (lf 2617434119)) (node (lf 62125695672337) (lf 1135019264605519902) (lf 62125695672337) (lf 62125695672337)) (node (lf 16577667223) (lf 1071934784022118414) (lf 16577667223) (lf 16577667223)) (lf 7852597337)) (node (node (lf 79174434898054) (lf 7084234350616960499728) (lf 79174434898054) (lf 79174434898054)) (node (lf 9076653869361651826838) (lf 8855337975369133785142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804045) (lf 107762206408726) (lf 14832804045) (lf 14832804045)) (lf 3309861)) (node (node (lf 10268893333) (lf 1080943082922950672) (lf 10268893333) (lf 10268893333)) (node (lf 516143) (lf 10403102742) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 972886377069330480) (lf 7449927719) (lf 7449927719)) (lf 3178857)) (node (node (lf 15637880999) (lf 8855337958876459368472) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 1130538759688732742) (lf 15772262603) (lf 15772262603)) (node (lf 110620845065368920025317422) (lf 130857453863016) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 783715955561054232))) (node (node (node (lf 1646727) (lf 954862087988478004) (lf 1646727) (lf 1646727)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 6510288969) (lf 134149948997646) (lf 6510288969) (lf 6510288969)) (lf 1711436585126035516)) (node (node (lf 14161191059) (lf 954842291477135376) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 8855446067257749012544) (lf 12416639129) (lf 12416639129)) (node (lf 123709958095064) (lf 9002839860469435924516) (lf 123709958095064) (lf 123709958095064)) (lf 3391797)) (node (node (lf 253969) (lf 954846689523646488) (lf 253969) (lf 253969)) (node (lf 565315) (lf 11141341222) (lf 565315) (lf 565315)) (node (lf 7047258185) (lf 1108016358136594480) (lf 7047258185) (lf 7047258185)) (lf 3375481)) (node (node (lf 1417261) (lf 9298239960631389061144) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464516) (lf 1130533264412213352) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662138928) (lf 9003074085033454960744) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1008913529116033048)))) (node (node (node (node (lf 1335431) (lf 107215269134366) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 900818886352863262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 101164465455116) (lf 48933972254741) (lf 48933972254741)) (lf 8389566549)) (node (node (lf 3020038157) (lf 1135017070347386952) (lf 3020038157) (lf 3020038157)) (node (lf 6936804533563976614036) (lf 900815588220796974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 8781478922788425629716) (lf 1810643) (lf 1810643)) (lf 1157563658807279808)) (node (node (lf 954862087250813074) (lf 9297942718657935556624) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1466539) (lf 10403020812) (lf 1466539) (lf 1466539)) (node (lf 8929278100447367282850) (lf 101166210285606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 1466531) (lf 8855220865286147522584) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1130512370469748792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 68727060930605) (lf 1153052358839484472) (lf 68727060930605) (lf 68727060930605)) (lf 734170311808974864))) (node (node (node (lf 1351813) (lf 783720904101576748) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 1008911876090232862) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117540287063797563540) (lf 1153052355886694412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 918828891648401540) (lf 1080980471888609364) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407757334) (lf 8265042163909842763828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321741) (lf 9003083046053221351444) (lf 6510321741) (lf 6510321741)) (lf 3195157)) (node (node (lf 12282175639) (lf 7822284257551779889168) (lf 12282175639) (lf 12282175639)) (node (lf 12953559221) (lf 137998641790996) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 1153055656166457382) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 10847144912192639614982) (lf 8855256894083166552088) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745221) (lf 1130533261996294212) (lf 57730333745221) (lf 57730333745221)) (node (lf 9298240007368016167084) (lf 129755660517446) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1008895936393117712))) (node (node (node (lf 1237127) (lf 810743601377476654) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 138546787237918) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1108007568621060294) (lf 101164599672846) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1693418338862825560)) (node (node (lf 95667109314694) (lf 7822104113566684741648) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655861) (lf 8265096208204882935862) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 129752439291926) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 12416393365) (lf 9298113855443775946768) (lf 12416393365) (lf 12416393365)) (node (lf 12819292335) (lf 1130504672546062372) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 15838576688) (lf 16040927463) (lf 16040927463)) (lf 3342697)) (node (node (lf 1908901) (lf 8265060162915189489688) (lf 1908901) (lf 1908901)) (node (lf 59928551661581) (lf 16846225512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 130857722298476) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 864774695835664408))) (node (node (node (lf 1253509) (lf 918841538581725238) (lf 1253509) (lf 1253509)) (node (lf 64325255864357) (lf 7822284272944942678060) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368585) (lf 9076770939857856561166) (lf 14564368585) (lf 14564368585)) (lf 9445872513900345131196)) (node (node (lf 1220629) (lf 6420241635954756255760) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 9298113886230101524552) (lf 12953526425) (lf 12953526425)) (node (lf 140752589652184) (lf 8560181053094384680996) (lf 140752589652184) (lf 140752589652184)) (lf 3408183)) (node (node (lf 4362330137) (lf 6420241640352802766872) (lf 4362330137) (lf 4362330137)) (node (lf 1614019) (lf 1098969578946330662) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 107764488110136) (lf 16175145191) (lf 16175145191)) (lf 3187075)) (node (node (lf 59926672416805) (lf 900814488306286622) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854107422429315212) (lf 1130537662727225452) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419347177) (lf 9076897093423981297774) (lf 141303419347177) (lf 141303419347177)) (lf 1134996726496591896)))) (node (node (node (node (lf 1597579) (lf 112155286855710) (lf 1597579) (lf 1597579)) (node (lf 61026184060967) (lf 1135006070465789982) (lf 61026184060967) (lf 61026184060967)) (node (lf 102762974726248130400632852) (lf 9002893890470824935436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727329169461)) (node (node (lf 81000834017446539126980612) (lf 1080976068271767619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 1135002771931119662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827027) (lf 9002893894868871446548) (lf 1827027) (lf 1827027)) (lf 3195139)) (node (node (lf 1237015) (lf 8264952072126085890064) (lf 1237015) (lf 1237015)) (node (lf 2056347) (lf 747682759824424974) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 107763280150566) (lf 7047258181) (lf 7047258181)) (lf 3375437)) (node (node (lf 10773348927598900822020) (lf 7379508360984463310872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630279) (lf 1130531062167699512) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 118760409858116) (lf 132507057873101) (lf 132507057873101)) (lf 107212047630352))) (node (node (node (lf 13221601413) (lf 819749701120606252) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260750) (lf 109956397858846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9003002018649834291348) (lf 675618012652552206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781943)) (node (node (lf 43433863553039) (lf 1135039058432458864) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 8265096207105371308084) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 747680004737122326) (lf 8389369941) (lf 8389369941)) (lf 3391773)) (node (node (lf 1253401) (lf 900799095546380304) (lf 1253401) (lf 1253401)) (node (lf 16980091061) (lf 10403086356) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1071957873766367280) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 12282290311) (lf 7822284261949826400280) (lf 12282290311) (lf 12282290311)) (node (lf 15638012103) (lf 13288824902) (lf 15638012103) (lf 15638012103)) (node (lf 9298240007367613317292) (lf 17181491270) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1080971122617221136))) (node (node (node (lf 11208351879) (lf 107214061289518) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 1080987063388209182) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568620961942) (lf 107761669537806) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 1693417238545760312)) (node (node (lf 3288473615) (lf 774698303697960976) (lf 3288473615) (lf 3288473615)) (node (lf 3825639449) (lf 7822320312737077985344) (lf 3825639449) (lf 3825639449)) (node (lf 6375989279) (lf 1153052356557783062) (lf 6375989279) (lf 6375989279)) (lf 3457325)) (node (node (lf 1269907) (lf 774702701744472088) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 1130533259848810532) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 2097200) (lf 16577847527) (lf 16577847527)) (lf 3162479)) (node (node (lf 3154485291) (lf 1008889885857792024) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 16846274670) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 134156391448686) (lf 131407344877742) (lf 131407344877742)) (lf 89620398850072))) (node (node (node (lf 1646745) (lf 1135007172595253302) (lf 1646745) (lf 1646745)) (node (lf 93091568025198314593337380) (lf 8265060173910305767468) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622493385) (lf 9076870019049658892302) (lf 123709622493385) (lf 123709622493385)) (lf 210014640652382)) (node (node (lf 46730922074117) (lf 7379472327789397770256) (lf 46730922074117) (lf 46730922074117)) (node (lf 516139) (lf 8855392030659290234956) (lf 516139) (lf 516139)) (node (lf 1990885) (lf 130852890460196) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 204817) (lf 7527046284777389129752) (lf 204817) (lf 204817)) (node (lf 1613893) (lf 138001863180336) (lf 1613893) (lf 1613893)) (node (lf 16175145161) (lf 129754720993336) (lf 16175145161) (lf 16175145161)) (lf 3416479)) (node (node (lf 90673421184014633310388236) (lf 1080958476085461022) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12322848423038629232654) (lf 78074720927756) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 140753663541484) (lf 94562496643102))))) (node (node (node (node (node (lf 1106053) (lf 98966985670686) (lf 1106053) (lf 1106053)) (node (lf 130304812884133) (lf 900815587817930782) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 9002749775282748817420) (lf 16309199059) (lf 16309199059)) (lf 16443662515)) (node (node (lf 11476770955) (lf 1008911880586788928) (lf 11476770955) (lf 11476770955)) (node (lf 99517816152213) (lf 8264961095818015064110) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 8707601874500905631764) (lf 761939) (lf 761939)) (lf 141304224686305)) (node (node (lf 117108257235091) (lf 8855211853688846254096) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 9298239993616737894484) (lf 1548459) (lf 1548459)) (node (lf 1892547) (lf 9003056033251550101540) (lf 1892547) (lf 1892547)) (lf 3547567)) (node (node (lf 794689) (lf 9297933715856727310360) (lf 794689) (lf 794689)) (node (lf 97926681115943859833552900) (lf 138004279394352) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 8560262128882793775160) (lf 15906726091) (lf 15906726091)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 123151745310750) (lf 2483134469) (lf 2483134469)) (node (lf 91277957943850287122169894) (lf 1008906378532012062) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134704470319301) (lf 130851279847436) (lf 134704470319301) (lf 134704470319301)) (lf 139104664330421)) (node (node (lf 112709673787525) (lf 116553870327875) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508519) (lf 8264961099116549947444) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 130851816718356) (lf 2056403) (lf 2056403)) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 7822239221555506102288) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8389140541) (lf 1071941932995690510) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 130853024677926) (lf 7852564517) (lf 7852564517)) (lf 3408207)) (node (node (lf 15369412773) (lf 8855247886883911794712) (lf 15369412773) (lf 15369412773)) (node (lf 12027736546106338197510) (lf 891820488761327684) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091565) (lf 135253084520516) (lf 139104396091565) (lf 139104396091565)) (lf 810737552788455440))) (node (node (node (lf 1543626759) (lf 107213927071788) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 954875276826345502) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054487) (lf 7969741115451901263886) (lf 14967054487) (lf 14967054487)) (lf 7986815065)) (node (node (lf 96216999387275) (lf 6420151563962208682000) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 1107967979624464406) (lf 15101305045) (lf 15101305045)) (lf 3178789)) (node (node (lf 3825410069) (lf 8265060158517142978576) (lf 3825410069) (lf 3825410069)) (node (lf 4228309023) (lf 137998776008726) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 972885277557686320) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 1368229) (lf 900803493592891416) (lf 1368229) (lf 1368229)) (node (lf 1044953874296258756) (lf 1130531063107223622) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 61030076637231) (lf 135254426697816) (lf 61030076637231) (lf 61030076637231)) (lf 107212584501272))) (node (node (node (lf 1187975) (lf 819754099167117364) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 8855220876281263800364) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 127552879132686) (lf 5973385289) (lf 5973385289)) (lf 1711436585663037532)) (node (node (lf 1543675923) (lf 900799095143383056) (lf 1543675923) (lf 1543675923)) (node (lf 101717107974297) (lf 9298077853035035983936) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345490649) (lf 1098968476816900132) (lf 141302345490649) (lf 141302345490649)) (lf 3211569)) (node (node (lf 2080563215) (lf 900803493189894168) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922748) (lf 1130504672680280102) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 140753058463792) (lf 15503777959) (lf 15503777959)) (lf 3457393)) (node (node (lf 11611234443) (lf 9298113859841822457880) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1044953871208480856) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695729) (lf 9076843038133824847960) (lf 62129722695729) (lf 62129722695729)) (lf 1008889885857439768)))) (node (node (node (node (lf 1597573) (lf 107214597963806) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 1080959575597105182) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 972854491231944716) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 7453250302387237781643) (lf 954873077803057219) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 7822284274044454305838) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 1098959680723877908) (lf 680011) (lf 680011)) (lf 141304157569248)) (node (node (lf 117110136316053) (lf 783705505234534416) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564843) (lf 1130493675819008012) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 11140464678) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 1351843) (lf 783709903281045528) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 135250333057072) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 9076843020541638803512) (lf 1941613) (lf 1941613)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 138549404860446) (lf 4630814725) (lf 4630814725)) (node (lf 91277957943849737030778894) (lf 918839882200645662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 134704738771093) (lf 9002983962463372509196) (lf 134704738771093) (lf 134704738771093)) (lf 1135041812513849524)) (node (node (lf 7527046280383705464964) (lf 138546787237955) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104730989123407855654) (lf 8855301945472603127860) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956932425629850) (lf 9003056024455457079316) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3383707)) (node (node (lf 10268893331) (lf 7379562399781945344016) (lf 10268893331) (lf 10268893331)) (node (lf 499757) (lf 1130493676355878932) (lf 499757) (lf 499757)) (node (lf 15638241477) (lf 9076770953051996094502) (lf 15638241477) (lf 15638241477)) (lf 3391829)) (node (node (lf 10846928735012479320070) (lf 7527091320773662916632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964805) (lf 972885282054144068) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497500845) (lf 1153055658179723332) (lf 130307497500845) (lf 130307497500845)) (lf 878307490117713936))) (node (node (node (lf 4764917767) (lf 1080971124496269356) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446929) (lf 116553870327838) (lf 62126769446929) (lf 62126769446929)) (node (lf 16577618071) (lf 1098956382188994574) (lf 16577618071) (lf 16577618071)) (lf 7852597305)) (node (node (lf 783705509597364358) (lf 7379382255796850196496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353237) (lf 108861718052886) (lf 16980353237) (lf 16980353237)) (lf 3162407)) (node (node (lf 119307280507029) (lf 1134986279256702992) (lf 119307280507029) (lf 119307280507029)) (node (lf 516127) (lf 16845553686) (lf 516127) (lf 516127)) (node (lf 7986798663) (lf 1044943972181000240) (lf 7986798663) (lf 7986798663)) (lf 3211625)) (node (node (lf 1908903) (lf 9298059816646293913624) (lf 1908903) (lf 1908903)) (node (lf 13758980235) (lf 14496784472) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 134155988795496) (lf 132507192090799) (lf 132507192090799)) (lf 810737553325326360))) (node (node (node (lf 10268844165) (lf 1008905283517022260) (lf 10268844165) (lf 10268844165)) (node (lf 29140480991253) (lf 8264961094718503436332) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288921) (lf 17181032462) (lf 6510288921) (lf 6510288921)) (lf 14020088509751603462204)) (node (node (lf 12013723795) (lf 1008885487810887696) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 9298167925027583557696) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564942040) (lf 9076626836764408348708) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424565)) (node (node (lf 532511) (lf 1008889885857398808) (lf 532511) (lf 532511)) (node (lf 581699) (lf 16845684774) (lf 581699) (lf 581699)) (node (lf 7584161865) (lf 140753461166128) (lf 7584161865) (lf 7584161865)) (lf 3424633)) (node (node (lf 26941055131685) (lf 783720896249823262) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 1130534363923857512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192107241) (lf 9076897090125446414440) (lf 132507192107241) (lf 132507192107241)) (lf 1080953530968047640)))) (node (node (node (node (lf 1597575) (lf 109955994902558) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 954862082686615582) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 7969822179145682452492) (lf 64327135043605) (lf 64327135043605)) (lf 8389566517)) (node (node (lf 5167521805) (lf 112155421147203) (lf 5167521805) (lf 5167521805)) (node (lf 9002857885867424759972) (lf 8265042160611307880494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810635) (lf 9002839851673342902292) (lf 1810635) (lf 1810635)) (lf 141303352131776)) (node (node (lf 7822230218758660702340) (lf 7379508356586416799760) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2056371) (lf 16845471756) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 7969822193439333613606) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 1351717) (lf 9297942723055982067736) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 12349300792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129722466349) (lf 9076897063737167347768) (lf 62129722466349) (lf 62129722466349)) (lf 878285499884830736))) (node (node (node (lf 1613957) (lf 878297596391964716) (lf 1613957) (lf 1613957)) (node (lf 855780147877691534) (lf 1080969471201902622) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834406036) (lf 1153055654421626892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986896951)) (node (node (lf 1171471) (lf 1135023665269669972) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 8855337974269622157364) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 1153052356423565332) (lf 8389402717) (lf 8389402717)) (lf 3162391)) (node (node (lf 12282159251) (lf 8265006115321614434320) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 1130504671472320532) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 882806686598234160) (lf 15906676901) (lf 15906676901)) (lf 3440987)) (node (node (lf 88859811120685952352403462) (lf 7379562404179991855128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477237858288345156) (lf 1130537660042870852) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 8855504637150434525356) (lf 130855172161606) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008885487811190800))) (node (node (node (lf 1368199) (lf 819750800632234030) (lf 1368199) (lf 1368199)) (node (lf 11216124835161333678096) (lf 1008922871206674462) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999917878626533526) (lf 7969822180245194080270) (lf 999917878626533526) (lf 999917878626533526)) (lf 1693418338862825528)) (node (node (lf 1187857) (lf 8264825971336519286800) (lf 1187857) (lf 1187857)) (node (lf 4362543159) (lf 8855446061760190873654) (lf 4362543159) (lf 4362543159)) (node (lf 6510338127) (lf 130851950936086) (lf 6510338127) (lf 6510338127)) (lf 3309863)) (node (node (lf 14563877013) (lf 8855446040869469945872) (lf 14563877013) (lf 14563877013)) (node (lf 1581121) (lf 11007123492) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 15972810800) (lf 16577798375) (lf 16577798375)) (lf 3195245)) (node (node (lf 1908921) (lf 8855355973274968883224) (lf 1908921) (lf 1908921)) (node (lf 12249124504285601153092) (lf 15838961772) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080995317913796782) (lf 134156257230956) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 878307490654584856))) (node (node (node (lf 1253521) (lf 954863187500105782) (lf 1253521) (lf 1253521)) (node (lf 64325255864341) (lf 9298023798844391161900) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564368537) (lf 8781695092272004923406) (lf 14564368537) (lf 14564368537)) (lf 9445872513900345000124)) (node (node (lf 3556941843) (lf 6641602564839673528336) (lf 3556941843) (lf 3556941843)) (node (lf 864792845495992472) (lf 8855446071655795523656) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 106994141370981130044981282) (lf 118758262374436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 6509813785) (lf 6641602569237720039448) (lf 6509813785) (lf 6509813785)) (node (lf 1630403) (lf 1130537658029604902) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 108863999754296) (lf 15638257865) (lf 15638257865)) (lf 3219847)) (node (node (lf 59926672416781) (lf 918828887084204062) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097415308) (lf 1130538762373087342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1153054011731837160) (lf 1153056760509939822) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1134990677303123992)))) (node (node (node (node (lf 1335443) (lf 5235040286) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 900819985864507422) (lf 61026184060943) (lf 61026184060943)) (node (lf 102762974708232082422267924) (lf 108861046964236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 139104664576181)) (node (node (lf 95117487743115) (lf 1080976073842098252) (lf 95117487743115) (lf 95117487743115)) (node (lf 9002857885867424645268) (lf 8855392014166615818286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1827019) (lf 108861583835156) (lf 1827019) (lf 1827019)) (lf 3219847)) (node (node (lf 30238650343447) (lf 9297969740255699828752) (lf 30238650343447) (lf 30238650343447)) (node (lf 9224227824150015983770) (lf 1130494775464869902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 108862791794726) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 12148121765) (lf 7527082313574408159256) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 1130534360702631992) (lf 56630151028807) (lf 56630151028807)) (node (lf 139104127639725) (lf 127556503011396) (lf 139104127639725) (lf 139104127639725)) (lf 774708755769425936))) (node (node (node (lf 11074183301) (lf 878301994438541356) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664227982) (lf 954873077803057182) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352199) (lf 8781325797102559870990) (lf 14564352199) (lf 14564352199)) (lf 135805928259766)) (node (node (lf 25840603750411) (lf 1135039055815114819) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669463) (lf 8855392017465150701620) (lf 135802102669463) (lf 135802102669463)) (node (lf 761941) (lf 8781397859094644441110) (lf 761941) (lf 761941)) (lf 3490077)) (node (node (lf 1677910037) (lf 8265042144118633463824) (lf 1677910037) (lf 1677910037)) (node (lf 16980091053) (lf 1098963531162615828) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1098979471933243440) (lf 1892455) (lf 1892455)) (lf 3375457)) (node (node (lf 100617059360903) (lf 8265006119719660945432) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 16845946950) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 127557845188696) (lf 1957999) (lf 1957999)) (lf 1134996725959720976))) (node (node (node (lf 13355835527) (lf 954858789453594670) (lf 13355835527) (lf 13355835527)) (node (lf 7717953587) (lf 1135030259721961502) (lf 7717953587) (lf 7717953587)) (node (lf 1108007568218308758) (lf 9002893891570336563214) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 2072827)) (node (node (lf 3288473613) (lf 783705503086919696) (lf 3288473613) (lf 3288473613)) (node (lf 4362543129) (lf 8265042170506912530496) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 91270471270436) (lf 778271) (lf 778271)) (lf 3359023)) (node (node (lf 1269899) (lf 783709901133430808) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 1098968479434702884) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911047) (lf 1044953867785797680) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 3020251147) (lf 1080947480969461784) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871749) (lf 16846323828) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 135255903092846) (lf 1974385) (lf 1974385)) (lf 83568118751256))) (node (node (node (lf 900803498022584452) (lf 1135014320695902262) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 93091568025198314593337364) (lf 8265096202707324796972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709622493337) (lf 1153052356020912142) (lf 123709622493337) (lf 123709622493337)) (lf 210014640652350)) (node (node (lf 3556941829) (lf 7527046280379342618640) (lf 3556941829) (lf 3556941829)) (node (lf 417835) (lf 8855446073854818779212) (lf 417835) (lf 417835)) (node (lf 1876163) (lf 134151425392676) (lf 1876163) (lf 1876163)) (lf 3440955)) (node (node (lf 532505) (lf 774702704026288152) (lf 532505) (lf 532505)) (node (lf 46734412161093) (lf 108862053597232) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110461640) (lf 130854232637496) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3441021)) (node (node (lf 90673421238059478307651596) (lf 1135001672419213342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879339945998) (lf 9002677717688710758412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 140753663541480) (lf 107213926793246))))))
set_option maxRecDepth 524288 in
private def p25095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340a7a6c21b03653d2e1b7855307493d262178291022d3d1e39e86d69e8b0ec41b685710bbe178467e8f311e8706340da8f2b03660a8468082171e831574723850b0ba93cfe28585dc888f111c22184ae9e7b3a9c3a64f3b83663cc679886d89e7308740d94f378b6a3cd6285862a9e670db4292841307093cc638187190749040e13b810288bb194467f445b88b6127422e4e1d80c6387220ac41507093cbe1b6804f07620b3414f81289e5b14e42158eb69c470dd47114f2b855a1daa38ac6530c9a33a41488cfe824f0dbc1d28127053f0a7c38a42cd8a9e0e92165c2cb061a0b32794c03101c23bda023c04702ce049a793c62b04ca16f23b5c18d1e491b4e0c6821b0366031436986b38ed61aca005c00b000e04ea792c547009a06d2791c18d01ce050415281b51e4304a436a829f8ebe1ae214dc29f060a0a6a78fc4c71d8118ce07481108c5f131c23e84ec8b7b18cc27e862e8b7316f427d85b89e3b132c34384f09e371e0436ec7690db93c6630b861b15d53c5e29e81a8891309342444f158b0a1752789c08501553c46302862c9e1f181429c862c9e1b17742fd4f0b89961a42784c35505893c1e27c84fb0ba936066c08c669e0b1c7c3be87269e0702f42e28c6a9e0336046e78dbf0ca235ea77fc5450a8e347a0cdc18b004e07e40cd4d819b0237143278d789b03194c3268d809dfb18147234edf81d2045a5fecedf17fa037c6244efb989231a42f38c669df302140654ef7810a02ba77ac65f0d253bce6aa8d570bc2354a778c191038715940e14eef82fa05b44b84eed86a639da775c30f04193b9e1ba84c709920e6a27ac1851dcd13ce27a849309e53ba63c9870186021c1c38046f78ee21bda773c17d02da25ba772c4f90ba90b0e31f82c308ad3b8e1a985d486d706141b54ee1830605f40b689649dbf037406c8c0c9dbb02140564edb82be02b276cc08501993b5e14281109dab064c0f380229da7380417a81109da30a9c0da4ecf86a60d826f5c0150a29362e6f5864f0c9a362a6f5cd970ca637aa766c55f0ba53b2e32286431b0d3b2602081129d5f06442b085148d371a6c7574ec780a6038a48fcec7123e185448d4ec78c2e186c4aa46e98ed61ba2762c571036617643a64ec38eea1b92760c4e109d93afe009801901993af60f282369d772e841398b409d7310643bf87318ee21cc275bc375078200dc1cc4eb592723ace0b788f08c1314543308609095d3ac61b78eaf8e1e0e92756c95702da2972564c2df05b22b223b7c77f0cb21a9e353876e9d5712dc3334ea986da0e0a753c7750e1d3a960c5819a9d47060c0be89c09d43015403f4e9f918605bc4664e9d846e175a74dc5550afd3a6631386769d2f03a408940b5879612d41ec40b18162002405a4e95899a0e241f746798662166433644638966118c272436b82fa060c4df411b89a219e208ac1150016046a1b4c36b06060da2749c04107291a7e002869f0d393a462c583d09d1f381439f4e8d8a5e0e4a6c1c51f033534be164845904c2101408c4d1b84d20c7a68bcd170c8e346a63dc6530c9234ba638c261058d316e62d8d791af6191c6c14c5b98b636fc3258dd098b7194c3248dc698b3316463d8c750ca6316a62ccc5918e2192462b4c598c96191c62c4e8b86ea063c02180229d1310142574b2983ca082a3aec7750eb92c9e5948b27095d3a1e29e8043072d1c3639e870c8d931ddc3644e858ab239fa741c0e9007e0a4c08b408f82be023a73fc377075538761bb8e7e8e5338743944e818b0a174a73fc567075539f60c881c281df03bc09d4e7b81d204ea086c107021a008a73cc50b0c5939de0f2823c9ceb133421a46b18ed61ac2739c33906cd1c963c487248eb31dac3ac4e718c0a18aa378c4c907dd1ab635686f09cdf197c33c4e6d8eee1c2a354c6a90e511b6e3be86da9cd738243a04e698e1a1cf43664e67866e38da732c70b0eee1d3a731c15f0199398630b832d0cd5397e2c285b49cbb390c2f54e5b8dde1dc43bf47878f0e1e243754e5983ca08e272bc5570afd3956296862d0a0a15fa729c4f90c7d3946282850b0ba5393e27c84fb0ba5393626d8e129c971aac3c14e498122163c71b4e478aba18fa722c5ed1c871e1c3c487628ecf1aa43b346a5865e1a9249ec93d02da28f2720ce050ef138fe26d85c10cf938f619b83609c630cac7184e3b866e0bd41b04dff85e237fa71cc193032a0c7a71bc1e5042138d61e784ae9c67197c19f85b10cf538c626286170cd51af63be86bc9c5f067c19d820a8ddb1df43764e2d86f20dec257477b84ba09fa357c59503fd1a9626285950cd9122619885950bd61d8c3b286af0d4a1c943bd866d090a1222715c93d0186239a714c18302de239a713c4c50cd53896296857e9c4714e41cc45db8d8e17663ba86ce81a7176428185da81a3034400880d28e0b1ab438246e38d5a1b8a710c5c30c7219fa70fc5c109b618e433e47478d361d1c27b4e1d8ed21e3a70dc6831c3308ac3c786e18ed21b8270bc5c31c2b137c3414e138b821a0a708c3530d211b7e3c486de9c1f03a40114e0d880a10da705c5eb0cda1d94704c77d0ef51b0e3c486c29c0f1e44362c7450d8938163c487869c070c14163448989120ffa700c2ef1bff0cd41b046bf86760832355c6ab0d7d37f66128c0d0bc6309a6fdc3cd07d9) (q (ReplayFast.packedGroup 6 0xb84678806700d63cb41df8cff190a0a6c13b814101ba2322170c00300ae337c02a8cbb19d233cc2a98053188201141b78cf91f221b64381871905c234041d383f919fa3e3421e83ad19f23d3c2bf42e18006011467980551976015c66f8f910db21c0c3b080531882086c2a98cf9131214ac2bc8cfb05c20fe42c185e30b992626001804519e6015465d805719be3e4436c87030ec21b443bb874900a6310410d8553031a005400b836f087a0eb467c857f1312180c3028cff0a4a13dc68185f30bea3e524c4c5df0a2a16047b28f50800733e40eb80028e27075c67c445d83ee14841ea8f7682573b0c12a400399e6000c67c843d19ee0ebc678852f075a0dd401b839919d211746748cf719f23d846748f6919be33dc21e83af19e233e429783ad19c6154c028818d0afe04ac620821b03661b3c3ba86e51f3504ae21e83ad19ee0ebc6788c85006e04ac21e83ad19f233dc1d78cf10a5e15fc2ef8ce91ed2337c01b8ce30aa6014403b83590e26037c6018f51010a154c028818d043a06cc36787750dca094c0f680aa8e2733a467183590bbe3d4c37cc18d1f0d18ce2a980511e46321422ec43108b9000e0018cf2877f14bc1df42e19c9e33f2001ccf905c214b467f800319d211347c242e19ed2000c0a98cdf19d2338c2a98051031a0dbc21e83ad19f20b84620821b03661b6436787030eea1c6437286331f3215fc369c55519fa1ad61fc83a68c67035c06d807f0062300a170cf690006054c66f8ce919c610f41d68cf916b22d5c17080e900663e3c31986cf0eea1b94389857f0a0e1424011808d088e10a468184e9090518ce028863285c33da4001815319be33a46718051087a0eb467c8c85089a340415385510d9e1dd437286f90d6a035c389857f06b2051c282855505c233f4322826d043a340c67f862d04ae19c42f18cfa8d6b01fc0188ed0825701fc081c0e11da1000e7b48cdf19d2338c2a9805106de10f41d68cf919760a947c886d10d9e1b543bb87750ebe1c2c35a86f90d72262428b852f0a5a14ac6788cff19f6040c6428f8f01ae3d9c62081670da6000c0954f6781c2300c0a2835900520f54170861b070d040e2968cff0a5e33c40a08f67005a040a4c4cf6919be01446748ce319763e4436a875f0d721b3c3ba86e50db21c0c38c855306de10f41d68cf91f2e0b2c79183a7190a055c0198f8f01ae2624620821b07f23e6474d8cfc93130a9421e83ad19f21c4c2bf85070a1215540a28cfd025208740728f8913113e5e7b48cdf00a233a46718cbb1f221b3c3ba86e5087a0eb467c85570afe3e5c620821b1f3703747ccc5df06b2095a7cbccbb19d23da421e83ad19f2337c67180511f221b3c3ba86e50aae15fc3898f8f1f2d1c4e2ef80d701c2300c1ac825704b208740fb871319f93e5e7b48cdf00a233a465d85531e4632127c6c52d1f190efe21683be8df71e2437d83009ed3073c67c410381ce040a21ec43d00b210f467c81d71ed10a2e1458eb719e13e5667e858319f53d360c68f4c9ecf14bc2968f6719e13da6679805719be154c674805519760dbc0228f689f27059c4734f91854a3d627c7c1570aef00cc03f443d8aee10f27c5c6050c7d15de06b8ce301be03746018ed9188110f667c8577077b0ddc2ac83bd075510e621c849508793e2606380229f030cdc1054f7d990a33a467f829b04ee26722bbccf903ae15da73dc13f190938467688c848d670dd41cc457799e61acc2bb47138bde33ea359c1cf19be33a402881451976052c67b8f5f0c6715442268d008aef33cc2bb8e7a8b131acc38945778a2e33a40e78cdf19c618cc2bb857d078a0f0c03e807b19ee33c43cb87950a4214943258cfb19fe340c68086710c0a14542c2858919fa08744638e11047118ce7c48cbb039e3e043194e7b99e63df47c58e7b19753e363228cfe9cf7300c674836f039e337c0288633078a0f0c2bd8cf719e219443258cff1a06340473d87090eea1c3c7a54e7b80520e0c1c283d5081e3d6c67d4633980618cc467814d1f1918ce6718ce900e201dc1ac89b70c660c341818351135a39ec16a8295133918ce6748ce306b226dc70086331f1b05846424f8b9f1233ca7b0c5571ec13e260278ce906de073c66f818d0aa60a9479881b49efb3df46794f858c8a34027bec1cf1efa3e1465d4f878366095c761cec30d9d3e1666f855300a206346748ce31f020f1467b864b0ca2340467f86051ebe3d640d982a1043a3e0e7238cfc9ebf154c0288f5e9f0333a47c0815319ee192c3288d0119fe155c30281350c7d3e066748ce306b2337c46789b701c2310410d898d06a60d847bfc307046d3df666f855300a233a41b78f69854a3da27bdc351058a0c141b04f79854a06d27b7c375007a3dba7b2c3f90b990a2e216842f1eca33c2142c28b050a0c7a2a8c18d0aa13dde2c1859a9eeb0a4408a4f7381ae033a7b8c5070a12008a166c36f055a0b347ac8f479e8e1c5a7b7c3e9072d3db61f383e1095d3dae2a9836f05423da67988f589ecf105c67f4f658a4a33fa7b1ce8119f93b460b08c028aa315447684f618c9634022ebc5ef0aaa175a1dfc375077d3d7e1b78f309ebb3cd42d94f5b8c0a19c431543bf80820efa7acc18d0aa606d27abc125000a020406080d518813d561b783a4877f0efc1cc4f53843a3d4667e8f4f8be6) (ReplayFast.packedGroup 6 0xab468085631ecd0b860268047025233dc02c8e7f0006158c7b24129809a011c001844902b23404094864119fe04fc3018c848253013402384491a020ab40ac80030ed61b543af86b9025203940738c8500663d247a942cd800633a47088cbb19be33a4001804d008e112467c40bf817e1c4a145c02d082902fe0238003051611246808543059a33f405f8cdf036e338a166c3bb057f01640e1c55f1cfd02fe1dd8e1c808f000c6798047017e0ecc1d88cf719e23cb479140bf808e33cc00181c319d20b3467b86470c9a340467f81cb057e181405f8cde859b338c02381c319d21a74642828b000633cc2a2836f059a34043208d0319fe3cb4678802d05c2337c0db8eb119fa1dd4384874d070610f42b883d319f6177c3b043a38b0a16ca170c1c305c10b3622680468387011c081c0030ca6070c67b4047808e32ec73d8ce3006632ec023813d19e6000c5ac8b5702060eb41d983b10ada15bc67b8cf106ea3cb42168cff1d6e0e54241864f0c8213e427d853507a613842648ce91a0233ec0e5844119be12bc1f0859b1805040e65d8cf30006171c66f82cd1a020e8c28b851b0a3a040c67f8cf119ee10c430287150c610e8e6798003059a34042a2836f074a1c5c39e87530745171e2e382e08c0710bc7ba45c7800633cc2a2865319ee171c79e828b0006193c324843d19fe34046818cfb085e3da22e3ced119e50a7e29a8f6e8517000c28d851d19fe3cb4678404799e6000c0238cf70766194c323864d19d2340467f81cb0c0a337c7b580be808f011c679800316b22d5c0ab8103053e0eb41d8856f19e20dd4796842d1d6e3a4c67f848309f213ec29a83d305161324327864109c233ec65d8ce91a02110425783e11806072c66f8ce30b37000c2a2836f03ee037c30186d10db21b3c3bb87030eea1d5c38c86e50b360e9c12a85c7042e177467e460380061dac150869a853f011c0818cf3053e337c3018ce90d3a32ec1668d010d6a1dd43a68ce30747000c2a281b70ae233f42ef855d1e860e8c38186d88d6b000c2a28eb08d3b055c019800301d23d247914603800615141b786491a02113465d8f311ef10a7e14f82e1839633a214fc0470206000c67985450c9e192467f8d011a0610bc76887170e7a1d4c7b48cfb087a338a145c0331d2d049e1e783f2824b0adc18f41038006145c28e828a808f000c6798c85024e3cbc66f80470766191c3268d0119fe181405f8003076615141b782a1057e32ec170829f074902fe0018e4719fa338c0c6854506de087479d40479e5e337c0938cf3000633dc05f83ad076233c42b78ce300063cb467f8d030c823404642844d1976039c02382a10249011e00185450d361b6436786d50e061dd43af87190dca1ae43018c8501ce05640018545008e035c12b835705ee1a7467e86b50206310235ac36f0d691a767968e4709fa182c75b829d08e60cf43494047806e056403f8053008e310234dc18d0366180e10b821d19fa16062ae8f3f1c8d0496790876a817f33dc7978cdf190a33cc0928cbb000615141b782cd19c6340405f8cff0a3606dc67e855d07461c0c36c8f430bbe1a6a1d1c0030a8a0e163aa8988817f0b3468080e700061514796860519e2147401680bf05423e0c0dbc18d036d02fe001851d059a34042a2836f0ed602fc3688f450eee33ec38585331a060e142078f5a824b321467b8003024a3c8a0dbc21d0bca3b12092cce319ee0634001854506de3cb4678851d005a0e9438887170eee1cf43a4870b0ea60e142b8840f0bce340c67d85810a6619c4301862a817f0634001854506de1d3c3a687770eea1a7435b86cf0e1e001409281b7074602fc10b8f5700a63102797c1cb024f049c3894e118ca633da093cce9000633cc09383b119e23cb47b04127824e32ec67480030387113467c412799d232146798f2f19be015c64280e7000633cc2a28f63038631040b38126838732146748f2f19be338c0c880e7000615141b78e11078201ec0e14e119efa03847084f2f800615141b782cd1ef2193c68086d10db233fc3bb87031e5a1c2c3aa8cf10a3a00b47a2838519f6103c7b48d02838733c428e8f871e5e34040e1823319fa179434dc5710d361d32797c2a91e5d3e1e0dc80d0931326242b84f7d800615a40ec8ce900fe3df40048f87135a0aa468085651f153e1e0dc80ca9ec701f403b8ce31c223b6462080dd1f251cbe3be872e882b0db428e84148e273d8c67b4591831a08940d9458180060db428e838309ee15c41e985810bbe164467d85330e253e161b68384836b06340da4f79831a151c7bc4f698a663d6a7b3c0030c9a3e2c67f4f639ec6000a7b2c6471a013d8e3298ce89e73063479c4f618c9e33fa7a9c64119fd3d462a38f4c9e9f14742a085e50ae13c8e67f844d0c823402768c0030a8a3d5267cc6491a01262600185df0bce17947b18cfa8ec314cc2c287138ce216ca21ec5e70ae10b8607381430251000e67c80030ab20ddc21e83ad05c11b4e1d68e7e884b10942574633809a3c8a1dfc4cd086d0eae2ac839986ee0b8602c83aa80071c4c679800300ae337c2a980531882015465d804506de33e46748f910db21c0c38c839919ee1b4c17043998006015c66f80551976001c00b8cf3087a0eb467c83af19e214bc319839885c3000c02a8cbb19d2338c0298c4119f2))) (q (q (ReplayFast.packedGroup 6 0x3a843c58e0902e238c455a4af382e22b2a578caf105c2043c3088298922f1dac48b8e86959b138423d84ee956f118427949178ed60bd4346868b09be0cdc48b8afb06c20c341a88acd1d421e2c70482e11c62184430a8ab70532043c5794917882a137c1a78917119e1a0a7cdcdff1f33043c1868298922f1a2c48b816d00ee250a7c6c3cb07fd245e3c58e09122e0ccc262866d0b1e1d2a559c08307e5245e048878b1c121af419b8361061a3e5c55980a9066605b41708e31098a05943088f8d122d3e5e26085931f2b0ccc3364f93821e0a62559ce090d7a0b847188333098a05943088ab31f1b03d414c4f8780ba008a54ac5c31cb9233e2e185c115291dae0b589cb02d63e1c4e68337069e137c0b688cf1f1a1dac1b383691da20d444c689ad01a61a0c6b7878d0dee1e2c16882ef0c72267412e832b0cee271610c82ae8ed73e3434589cf06661314341878b1c1238c4170866d133a18542c785931392271426380a907e6038c3b583cf1f23014c06a4f8d8b82271a7c3c33702d6272c34684f31f0e273c2658f898b4e39ba7c3c3370d1a0d9c1a889ad08c21c4426f8f8713921cae263872a9f0f0b447c1c6151e45272e0b889ca9efb1e0c36984e49e4718e47918ea09d573a8430a878b1c123aaa7bcc2d90c723a8430a846b1e453dd605482109edf12f47304f6b8c720ac27b3c2910b79397672e86829ecb1a8c1ed4f619ec23d8e0bf816f12cd3d864db816b14592b7e0b8816f15bd3d6e521859314753d6637082269eaf0d341a78a069ea70ce476847298e520fea7a8c4db1e970f2c79b4f498b961a0a7a2c617020232e27a1c5030afd3cf612e832d0c2e398407c8e5b9cb609fa79dc78b1e7338247304f378d061ca41ff4eeb9dd60d82798c09102c93cbe25e86150cd5360e2cc8d829e4b18541704f238cb23c86353878c8d9f1b3c3c84f178d321e4276bc73108313b461a983669d970d4c11e4ec59c0a3a82758c4db1d430d2474cc6390d010a060f882808e5713843954e93865212ec04d8e9182020592746c4c709dd3a1e17a83688e5711cc27746e38dc61caa73dc6a70efd39962b183989c7b1b3c3c14e33873612ba711c7810d6e0f6a708c34f02d21a0408e86350591383e0dc82369b07026c1ed4d1786a20bac1b24d038a521df2680c8d3118e030c4614cff80b6383a67ec553036533ee18f80eb04d510a602e84288a4b017c0e14417882e149267cc5df01a51a76354869c99bf14f466f4cf7807a0e52679c51f0ef933c629e8043072d33a61a88dfe8acf02242b3458d8b1a07aa285c50b09f618c2671c51f0a8217943aa877c99bf010c3594445888a10fc2574cbb885a1102391c0410e4532161ed86b70d3931ee2a68f3898830b3c17b4c0384ea149c0ce4b5984c20b225abc1531d4126261a88e008f133aa473285708efb009c0f98ea48eef013415281b48eeb09841aa82c88ee3124c22c476b867638da3b4c0a907e11d860878e0c8ebf04bc079475786a638023aac6c90e9e15c224ec49d09d91d4e024821b0a8e1be234fc5550d3d1d2e19b8361061e08421fbcee90cfd0ef602c83bc87e30fc424b83f68e93154c0288ea71ea910a611985611cf9109621484248e8b0bac1b0436386a20d8a3a1c0f3004510c621883968e7b140c2d9473b8866045a39cc04d1ef11cde1a983648e6b13241f64109821203ca292c5251f09127e24f84f08e6705c455a469f8be615fa073c4c907de020e24f84ec804b039c01280830d3d1c8e2188e228e430f3c04746758cea1b5a38fc0491ea11c6628e85708e2f14d416647159c9e3a6a389c21b0df11c4634683688e1f1e2c70486a48e1715547404707937e05bc4b7470380a23d2a161c565058506de2a381b6887b146421e46ff98f6345a357c3310d5d11762f1845c8dfb01447c846f381d63b5a377c6411d951b660c58d828dab197c74c4199831606620cec18b03390e1e1b68386835f06340d741b3831a06ca0d8c18d03610e9e1b783a685170ed414546c18e0e1b0234cc7450d311b4e3a287428d9f1d14391460f8e06183a33ac73d0ce91ae639e87168d6f1da439046b58ee21bba33dc77d0cf519de3be86768d471df438f469b8f121a6a350c7890de500163ba800489ef1d2c27b44918e6e124234ec73909211a6e39984908d331cec248467b8e6a1242180c6ff060119de37e8300800b1a6400246758d420012307c6a30009180e33885331e6d171e2398f1e8b3701447ac456d831e3c5a0cdc5230335159e1bc8e908237197c08d444186ea3a4a20ac3531c790f461ba8e8c81e7057407943a58cc2183a0f5c19303d50e6e1bc83d08353063c0d4439586ea0e521cbc37507350e4e32f8676870b197c33a426b832a09aa1c1c65f0cf50b861998e26859b0dd41cb421586ea0e4a081c3751d0d013e2688e32808f0c5418782c68007000c679804700a2337c02781cb020504a620284548207040c6744003809e000c2258cf6817f177c2e94003809e000c32384531a01013e0948057197602fc0278cf30ace39fc00182cd19d232ec05f804f19e60eec70840bf859a04a402b8047017e159c369420f841e0c1c10a42cd839604a665d8cdf059a013402380030a8e063417083ad077233c428e812919c606dc7928cfd0db2157c3818384825332ec66f82cd009a011c0948cf70542) (ReplayFast.packedGroup 6 0x5bc23f8f2515b9271e31a82c6808f06e40238238931b165c72e48fd89963ea2399c6170c362bd236fc00502921b7c47e87329283132c4c649178b7e06ac1a982388e670bd43998a7b0e22271a399c2f5122e250451e8745148a0cd43994a4585ea15ac1b0830d06821ccc1978af302e2137c31c8af90d021e2c7048f2f15e128f64a08afa922f245c4a0ce870d1a05b403b8940922f05c448b4a3b881a03ca48bc26d05ea2bdc3a28af9069e137c48b830506062ad47188af30ef238145038680922f0ca450f856b152e2b2c0ee88ce91fb052451d88fd122d24f619c868b1a2d23f647e85c1147624f247ec005029228ec51e88fc92870ce473748fd91fa27d43c58e0902da24341a986a51286290e19c8a418d160d9a51ec149000a1b7c51d88fd03ba0914270847b147a02e4279868b13ea250c3c58595066238243368a3f896213b251ec34f04561b843c789f491fb05b447e4a3b80ee1b7a516c68b1d0d287e17a8ece93eb0d3c70a49cf88fe13ca4e6c68f06d127261a58e16938f05c453c46e384561b8c1ff46c186a637fa30ec32f1d26187436087851fbd26363458e6e92f7130433648cf8c72097477486808ef707bc13d470f848a2a5236fc6df029200143bd816b12f61c3c4e786a50ef2381470989c68e1f0d3c19c868b1da2271c467898d1c9a077412280c31c311b7e0a486df02d6273236fc14909be1dec34684f30e22118416889f50996131c36f82e30e1e05ac4e78f8313911b7e36f81150b7a05ac4e78f45139127d60a4877b0d1a3cf24e5c76f05c126b632c8f210d01267670381688ef705ac4e5470f82d626b236fc16b13390c0637b8300829338a451686df14860524168870f0ef6259a387c14905a21b7c5218e29145a28ec38741498dbe290c7148a2d0292259c4fa8a3b1481281e31a8135059127d67ea896682931b7c5218e29145a05243bdc1810e1f1c4452046ad9fbe392c0b241499c5228b47e98e29145a1b7c521870f000a27d40a48a45066218e47ec80f90c2e0974356470f88de11ac5208a3f0d1a1caa36fc00513ea05245228e29145a1b7c3878fd88ed71e343bf8ea1090a19b2387c2d10b2a0cc430b86690efe1ad417a82e912ce287c07c877a8dbf0524522800513ea38a451686df06c20d4c1a88a1f0e1e18e450346df800a27d40a48a450d4a1de436f8e0506060c143b58a1f1fc20b1c31a8e3f1479281e5038f570b8619fa7f0c1ab0372281c7ab81dd048a3f827ebc1b904711dae00289f50292291435287791c0a0d243b54f638d5605920a4c00513ea0cbc0a447458d120da20a4ce29145a052434587449477061403b88e6896712cc23284e4942b0bc41b44149947638a4516833909a20e4c3088f63140e3f8c7ab8e29145a0da47148a2d05a20bd417782e912ce285450f863904ba19fc3c5878d0dda1a9c13f81490cb13d8e7a98a2c947738a451d8f630f163f5c5208a2d0d160ce40f18a1f069218e41b38353140e19fc7f1c5cb14793f862e182269faf3d8c3c58e29145a06044b383390ad63f3c50f4f63800a27d404d8e29145a1a8c7b1868b0d12290452184b50b2e3f5a7b1ce29145a0da417a89671ec6132c0c08a409ec700144fa8e29145a3d8c5208e29145a0da417a818112cd3d8e35e83390d16026c261816506d20bd44b380f901f6285436a8a3e9c533d8c7144fdf8b3213043374fdd9c0a393233cc4c10cf13f6e17f81ef04f93f5e1ed83cb14793e261e583da9ec701dc7b14f3d89c213c272ec3430917170426d8e5c800b00141ab8f3d1ec11076245841c8ee7131c7d446ad84fe196435687729eb706fc7844f3d800a01dc714481b8c220b8240bc3430d011dae7268a3c800b1dac0028745948206040c288e700ee259a2b5c3510e8900163b58a2d066e3cf4522868b1f12132c52183930c22001450f81e386a20d9a002cf9f140e170c7ab881b102e07b431c867f0f161e3437b86a7000a28540d6c2ef06d10016376832b04ba0b5433b827d04fe0abc32b81e3005603dc0d6856b000a1b1c7524f3d8ed628b47eb84c506660cdc79e841506c21c445038f5706a2290c2e18a1f0c7219fc3c58e090cda163c7ad80a90e953cf63b58a2d1e7a3f4e1748a1e9e7b1dac1688a2d1fa6259c79e8fd985de285279ec4c51e793f5e3b58a2d11ce05f44b38fd39fa6290c7eac2f50e213f4e19b82f5082a0d845038f57061a0d442e18a1f0c7219fc3c58e091e4a0b847188a3f0c223e4c50a4f659cba17ac2468f650ec93f4617483609f9f13647504fcd8c7219627e5c33f1f113f2626484ec813f029404f4e1389ba0d3c7094fc78ab615fa7e2c5c30d05027e04f80229f87098414c4ab3815216c45594fad8c6a3eb27e0c5350d651dae0b7876a9f7f1de47028fbd89be3a8273dc4bd0cb239ec3354fbb8b8239727dcc4a507e53ede71e83d6936f0f2c1eb492f925e184430a8add021e127421b492f898e132c56e861515c11dae3b5816b136e05b403b892e9f6b06ac1574fb388f613ca7c4c4cb1f113ec629c82cc9f5f18e43408f210cad3eb609a84589f5710240794fa988f63b027c4c6871f113e9e34384f29f4b1de4730493f89ba030c0b4491782e205b449f476b82da245c3b5807702e224fa7d1c19f1f4219c41064fa1833e0a5a7cfc3371da13e76202845695f705c457b4ab589be)) (q (ReplayFast.packedGroup 6 0x2eac1d78bce80db1ffc022c06d01b639e45eb8209008a0eb476d83e902be02ac0f683d317561684001406d80da011601284a3095201141dd80da808b39e401284a30952011456f83bb80b2015422b404597ae39e40af829f041200940ae84a3093616bc022807f07ea0ddc714802303b20bd427683ba87eb3b6c5eb815f015607b41e98209004a0fd457b8b5b176216862948836808b39e476d8bd702be02ac2d081ed1fa6011402b80531d3a216a2d7cbd71cf23f4c76d815f015616bc2bf43bb9e863c82012c02500b20eec73c8e18878302a42d940d980fe05640ec40258d720f045eb802501b60a7c0028bbd07622eaa012cbbd00a62c8c1e086b917020c4402b831900a608dc02a80451cf22f5c0af80250dae019c06c829f015602b41048bab03da0f4c555402586de2f5c1d88bab16da2d3429a8eb7053e063438f842d162a1b440128b3c8daf019c715890c8d731ae45e943c18d720f0473c8bd3163a01ec36b420982be082236bcbd702be1b5c104c20901552c7636b83ad00f62bde0af80ad07a602ac0f68bab155714740018837805e39a236bc06d01b51ae61e28bd70a5620dc7e3883717ae14ac74d883717ae14ac18c831104721ae436b805315562c7457b806701b20c6418488f503aa082a57bc0d906120c440f6806703ae2bda58ec6d7000e057c58e81ed00ce02aa58ecbd70dae001c022829f00ce216e5eb815f015608240018bab10b22f043634859805e14a475246d781b600c45eb88370a561b5a35ccb7f16c62dcc35c80db00621b5e56f857e8d732dfc0288b8900a62c847b083f90dae1ae41d3483797ae17bc2fa8bdb039e2e0441b8319062208e406d815d0612057c555803106ce075c58e885910b6008a5edcbd7000e2f6c0338fd382be02ac763c5a901592f6e5eb85ef06220c6406c805300ae08dc5c08aab1d8e2f6c068890f16460fe45de4e9d86320c4474e4ea98b6202aa6f5c0171bd52dce2a5855316e539a67548e691d492f062ec8bc09f2b040407d88c89cc7001c7314f838a3a3aa27b8c5850be217527b0c54d18f606cc1128b209eaf39ac3364f45826a056a7a1c18514e13c863da8eaf82da209274fc0e101b53a2e0b588ea9cf3001c01880da9cdf3b8474f4e4b86320c240af80ad016200ec1064e2982ba057c0c880630045386656f8e7e9463385c518816b1375385e0bf816f12d5385606b80d09c0f001c06a4be780ba03525e2c16b11dd2f065c08bdb18f62db25d7c4c51f291f4e3e9816b102129c6538818702de23ba589ccf316172b6412a40d981b62c2c58980d900a62c82585c0df01ba014c585480582e220125d3c5e511252bde1b08af6972f05ac4624a7194e224da1facb9707ea0ec41da8bc0972f2e9c5d883b3175d0fd61fa8bc490bb0fe442e4adb82d605fc0c08a3487eb0ebc5f340db81b60fd40e78bd287eb036c0c88ba51756147458a83f5172e1614256849b07de2e0418c815d0612057c0e3820b00061df4364874f15b6008c1bb84ff177a16dc1d885450bbe1c625cbc0db03222e945c08e070396071c5cb4be1806604625cbcb1517562f6c5e98b970006338c1da83b1179e2ef4224864917c1381e0e780da8baf16142eb4ba582ba057c1ba8037004520de18c8311106d1ffe03d80048f4b1fb40b5882881b705740af8ba5177a0ddc06d818f006a008a06dc7ff162a2e047318b2301b61e925d2cb151702037c5d2815d02be1ffc7458e0717551ffe58a8b8106320574184815f0416000c0f98adb0ffd2b2e56587fa9c0f075403d8bd31a2f0ec40024ba59cc61e965b68b1517020c640ae83090622057c11b8b2304361e943d18023006a082c00181f311e92c9e10585b8906f08e441b4b1d86b22e9257dc30906220d8257bcaf715f623ec122893895f70904123890695ef23d457b891295f339e42da4af78496242a57ac52b1e8616da11fc03f047d06de02881b695e7157c7404af18b0a3aba15ec2bd0c7d221e412816f110d2b7e0ae815f1ee12b7628185ba87eb0fd458a8adb8066058459e475b8eb61c347544ad98d921b9a555caab043e086c5b94aab895a128c24d84a9163a0874593483782be03521facb8117ae0fd40fb8b1487eb2f5c1848319042212b424d8aab07ea20dc0ae815f108621140114837906e2c523ffcad900461ffc03b816b0f952b663fd8077159705ac3e44aab86120c6410884ad02ba126c0af837500462aac1f9884300f61e7c04b8b149557057c0ae837500461404256849b15552ad60b8884a95570fcc16647558eaa1b6241bc3d517551b560ae815f106e20d401145a3899e0cf436a459d8b3a168c28a4a978cc6162c2574a7b8326064411b4a7989b212e433d423f852608fa312c37506f20fb230fc4b51f1115ce30f86250a290be60ee80bd05f10ea628284f90c610be6121834d0b96386a101c57307520f1a0fec20305f207f2538c185148b05c447246df837208ea002c6df000a3d8251ec587073526762608e231fbd05261a7899c800b1b7c0a4800515bd24be793829488230c8c1208a3c847f14ec0d4423b847e0c3c11d40058dbe0524002816f14e23ea425884c915b2132c57084c715ba166404d832f125e1de43c087830d6e1aac0b2841115b528f60ee81fe882313741e583dd8d3610441ee492f898a0cbc0b7866b147a39844978aaa947b) (ReplayFast.packedGroup 6 0xe5a01ec03d0729413e827843a867b0cf41c1506d8c8a3562835c30d06060a5a834c0ed0225418e0c7906294ef0ccc53b50679946058461141098812042282bc21d20ad41961bd85110a0e18fc22f50638326083277bccdf07e100ee01d8ef6a0c3163c012475f881a1d7a821d0431aa93c2609a8f08a0bf07d40f98c24a07b40f446e505d82060854220853905353cd62998f350b75416e28e81b6a0b3047422b50578a9a1be282ac52f0d65010e6788296807b010c01e505382e2138c27a8181118515ce19e85730705414626883ec969b16645a6504f82060a6a826c0a7004504261318108a097140428785ba8ebf098c3af4add89f22b72824c171102133f667e8d7ca08f05c40c3818112c9411629a8214925f0cec497474382aa05443a14289926a185449d428385120a0a109c4e3030e0dac0c088cc807b0cec01e80410425410e60683d51a8929160c28187148934b610f821b1a5941061128d62a07f141427c862a99cb11bc232896c981f303c0fc8ce4a07b19e4479503b85ae232a81cc2d9124126762cc8331133940de4fd816b130540d671e825d204e1bd2819cb3d1c821742818ce410cd909c63088270960b09748134ac38a7618b255ecabd160a2b0a55ec617157909ae17482ef04d53f660048fd8a05f002400380cca047076403e857e9f4b136c05e90229d230cac25f8e909cb7396c7d24fbf9f7e40b22c6c12d0b1940b60c1816d14693d2e26d85c11e953efe1b482f509e93dbe7df8f6ea05705b4506406180c203ba55ec6151579396e19682228cdf396c33746098ac61822814c2f50e89409e0ee83290ced40962608e609c7b09741698e3ca047172c7c6466f865a19ba79fc4f90a6e3e8a36dc5051e7d09c607a827e83f71b6c33b827103f53b9672f85851dc90e8e72783a285f70cfc17d5017880a405a810c33f063d3a7e2bc8e9ea03f006c00a80ca960b186c58246078c0e18b2306c60d081a09aa80ec25d04f9406e0dc83551cb140663478f9e9fa30d447e8422384ba088a80bc477086d40560c7819103b10fde1fb8aa12027170454c43f78b860fda808c0310159403e13382c8a00302440cb878b2002082a806c33706cd088e31c82228ceb0dbc33a500b86720d82309c6130c3213da804c1010c3609fa302c605075218fa33ac0510cea2c5257ccaf90861401e05b8236a00b08e41768af9862a1b5a2c6c2670dad08c6118858c8c1f34fc57c8d3a81ef03dc07f860e95f314cc57c4bb197621e02801c267063d08b63bc8e30845308b417e8228a003076c33b4ec59d8a38c27ffc63508b1196612e878b0f1a1bb437b86a704fe0ac40a186589ffb13e43164ffb898a3fe679d8fbc9fef14b43164ff5803600340564ff386a616ba7f8c3431c993fbe0038112807f0a6401f82969fdb0d242454ed9847a08e402e8ed89fd7007400780aa9fd30cf431384cf07053f9e19a8ece9fcb11d420283891ce93f8e29985b499c3064c0c88238981734ec67081f918153f8629b85b49fbf06ec11d4fdd880a11d4266838908653f6e28185b49d8b1de426d8ec4807700e401d829a9d1313347444fd9800e033a2c6c08b0b193f4e3028e530c553f1e202843b086e11d414f4fc5881a12ba7ddc11d03560b127d7c9890d251b8e1a680bd0b96136c1e586e283ff0cc40ff8f1b0cdd3e8e0ec80571cf907ae0f5831e8b4b00cc089410b82161692111c3451c0a1a8411186fa9f430d34115c5c304553e1e26683ec9ee3159431f4f6584920d342e18f649e6f136c79b4f5b80a6015c11b413182623d6a7b0c3451c413d761cb8cf1007a082a7a6c5070a1a174a7a4c00f0042044a2fcc6890b4e17e27a1c1d90bea0da2790c3491fb93c2613082c49de31e143374ec79d8e082a0f3c1e704153aae02a813a9d3f15d428a42218546088274ec03100fd3a6e702867e9cf703d414a4e798ade17b21fbc5cb160508861a282a704420fda739c1d900ae3bc2734c033053538f608f82b09c570474167429d862a0a72714c3270cd5088e111867e9c3316a41074e0f867a3e8a2d2c1a50535046e2d2811a9b1716a41064d8989b63d225c0c195170133f61ea8d7497b70c3414a422385fe088c1574bcf8c2a11ac73d4bc18cf238f45b64bbd832e0a525d8c0970d6e3e225b9c4cd16e52eae1c483f096db13042cc8b6c850f0cec18a828704152e2618a8307052d2e061318022879b3ed411c41eb879a0f3c0f54b7f86ea0ddc1e3421384260a720f3c1e7019d2dce1c483ec85070a0c18f428d851a083a5b6c0991f11104636e841092f712941f645d18b2625ea109c3150425173e2e785d10a291c3e1a6870e96c70d247d74b5b86523f6a5a6c4d91d552ace2658ab2967b0d347e242f989b60be2591c33b1f412c860248f4c906f137c41b4b1d8aba3dc258ac05119f9105e016841695ef0cc47ef45cd87f2178c2a5821f0b061732555cd8b0c8219243238d88877714e41dd4941867225022b6c0430ad9243626c8fba90b7040c14f820a906f0d3c34046d783723c2235cc30f060608322d7c6891ce510c61aa8e0e87eb0c54182819f04190f9611c823d010a3e1a1efc3271e5d0bee2d8811a856b0f7c1f284ae85670ad417d82b28777010421842098a663d72036c26d0b7901160298e9e804b2f5c012804500da019c1d68e7901b62b7c14f8e7f177a)))) (q (q (ReplayFast.packedGroup 6 0x10da37fc5231d4919d633a816718ce31941d98c608ceb334c66783b319a1193e26384ec8c9b0da41b083390d1d19260178f848c67132c83b46098942126458e45718c8219345f1844917a11596331831b0626174c0698561046d15762b085dc857b19842b282bc86d713d48298bc511ad084e1b5821311ae05fc49b453f863a2f520c6c18d0ce9146e10f8a6688eb11d421942c58cc61772145cbdd177e1494592414989be0522016c30b0626197c1b086908003071c0e88001075a15c4016828b1cca0b1220bc41717a10b1616284a1094e115a162c3ad08920b1466f8449058a10b47968bb51732193c5bb8b410c662d4a162cbb5062e0c4c162851b07622d245b48b930cc2197c327863f176e13e43158633085e2ce228dcbb5062e0c4c16286610cbe2e545b58b4b0c662cec327863f179613e421ec42f0c55105e1da8bac851715c40e8828a8827291481688ef02de24da1dcd0470e0e069e0b5817f146900b6016844b03a200b42298571034e00b40e88453174215c2016c571000207441dc802d177d0ee6226828a863b2efc1d88bac85172f8c3248b98834f2fe45cd402d87662f42000c1d1038e075401685d900022e745b88b87034e2d4418e8bc708960a2a18ec00103aa00b40e3874916e10a2e0ea81c703a200045c383b906ee00b42ec8b9d16e2069c5a88663063612ac18e84a1062612640c78b3504722fbc2a6821d03620a2c153860917e50a2e5f78bb317d22e1c24c84a70a6e14ec5f68bf10866104c2f185fb153d069e331804d0eee0a9463d853f035e146c5f74001805a17640e881c70cc61c24000828b0a8e2d3c02687771e5606cc63d8b9f1746085c5424001838e07440168709087a1d3c73680010a7e151c0d38bb48003071c0e8802d0e120004145841708a63a9c2ec8c7b0366085c3318f550e99105e01685d918f63a9c0e88417173e2cd43818b94882f00b42ec8c7b1d4e15445fb8b350e062f32145c1c716dd069e0e38377006a198c3308499094e063c38c851516d214ec0d38b77082e2cc40a680e908961cea000c6ff08a61bfc00081c703a200b4384843d0e9e39b4331875100a20a2c2ae821d0e9b2a145e4455d80a21d34185831306c20d64544814b089a2f0a145c31b062608e42ae87191752113428e8f851786103c1458f3316762f2c0a68e828ea3071c0e8874d0dfe00040168709087a1d44374874f1cda198c18d831316d6012c58f8b47042e08e42ae871916d23e0c1e98359017e095c12980df03da3ca45884b4796d600140258b1f00f60342544ca8900fa262a37fc1c703a21bfc3a6909500a219245e6474d972a01445b346ff838e074437f874c8e7318442c786668dff112c39c86fe966b0c4c0e8844b06ee075433186610616128424c818f0abe174c28a85370c020d8458ec4ed1de91ce62258b1d0e722e8a58ec44b054e194c5f5474d838e00b42ec874d03622dba3a6c1c703a200b43848663042e1d345bc821d17ee157c2ee474d83a2112c39cc6490c8e2e6a384c5d916ca2dec39c8b470c922e44329844d170900b60e881d50cbe1c243a68b8716f6193c5c6853b0c922e443298b851e5a2df4738851d081e3e14217802d16691d360e381d10e9a10f42b84a858aba177238cc6630cc2063c1ba853d0a2915c60ea8bd48a37085c2ee43b986ee2dc45ce8663063612ac330831d09420c4c24c8317031e14f41dc86090a2a2fcc163855f054e08e45f7821d150910f633184ab063a128424c818f0a360ddc21e853d0c1215c221ec663087a2d9c5c985471e9e1c645cf85df1d9910f61bb86630956198418e84a10932063c21e86090a2a157c58e864917712c767a7864917ed10f629b853b087a151c3278b76887b10f43278bf48a37198c28d9097176a2c7410b8b9917762da484a87190aba02fa5ddcbbf1ebe2c5258ecbb5163a2e4c67c8718976b15142a38b6a963b198c21e90990aba17542ef8719176a2c745dd50998c922f8a84bc6630cc2063c1ba853d0a2a15742b850958c922de22b8c5711743194c3238ba28ae315c45cd8ba31e5a19045d045718c9e15c45fcc64917d515c6796864917f1146e28d8b9517923d3c327865317522f2c7968bc28a372f742a285e51e9e15c428d8bad1732194c5e88f2d17bd424e2a98b210bb7176c42c5077867241da752c1f51d49424606e8752980b07d4602508f83ea2164846cad904b1422e29c8e0c9293422c4ad85991291422e2cb8595129542168428dbc9d87014410e8c7b1d86094a842cdc9073a4212844c05300fd1d6e1ea80290eb61172843cd77075e35d2842cda9075e36f23a3c54b0e8d420e13a8da4a1031e2c7048baea0ff17044f0507d81ea10e283dc4cd08653fbe0098feea0f302a410750778d160e4a706c4c708e6383283ac4c509ca39ac1704f9384c20b9c7c9476f8ede38a2839c3370ad5188e125835a82370ce4344811a8b5716ac3118382a0931a5c17d4ee983ba3ba459e5041869e05a253bc32514ed1636176858c82170bcc0854d89869a3622708c319004a163c184821099c3137c70843e599c20f92467c349119d34b60b881810f8d344682480b298e706044b14723852e1c8c14a4c4b9a22311c639821d1895344669690411a2141c6198866aa093006408942c986060b2253bc32f14ed1d7e0c39048820b04143af506f8a72) (q (ReplayFast.packedGroup 6 0x30346a58f29115a31223e5c75b0a1a13fc3a885b71b961e5c6ea83ad001e00746aa80b319c630923adc75100421ee41e281d50006143427f85b7075a1e5c007801d00fa01ec05787cb126e37f43ad889583f207cc6aa470f8b2e1c3a3e5c79706ea36746e08d511b861894610475b88de1f2a3a8c57d06f51896290875a86f71e5c28684ff0bfe17ec34485ba819f1d441bd80cf03660c2c189849906f20dd41f6800516fe17d41b3437b8932197c28684ff0b6a18941bd454b911a21042cc8894819f118424c865f00421ee43cb837706f20dd43a883ed0b1e2f745df80cf164a0fe4458884709b212dc1988f5709c9033e24c837506f21d441f780e106ee2efc3cb8bdd0a960dd45d680010006197c28684ff09320de41f685b50bbe0f4c18585070a2200740678ed10bea2f5429f851c8ea3197c28684ff0b761d445ec800f003a02bc000837500062eb456c8b168ea3143432f84ff0b762f643a88899108a2ce6000800303ea2e0a44cc79706ee0dd45ee8bad177e0fe41ea8b2501c22c5a3a8c8b111321664423437b8a1a197c27f85bb0fae2f62010c50d09fe1e841bd868d0d1613a427380210b6a2ce43eb8bd717b238b2010c021066e1e841bd84e709d21a343a8858f004a38b401687a1002e003c5c284790f411d465be8b391c9623047164021866e1e841bd84e709d21a2c346850d09fe2df405485b311821d44188802106c1230618d8b6880430ddc3d0837b09ce008400b815905d22dc21bdc7a10a0e0ddc01080170a220dec79e849311820cdc1b3836906a218fc0ac813b08bd230679e84cb09fe1e5c264850d0b7617f44604b8582b201fa3d7ce410cf11e5e3ce87b90f2e3d3459c85f109923cf23cbcf4d0f3a1ee43cb868d0a1a141c5c287af0f2e143427f85bb1e9a1e743dc868d06d22e1e0eb8600970b3e7c2ee4b71827641923d7cf4d0f3a1ee43cb868d0a1a141c19c8b708f2f1e743dc8797170a1ebc23d87a08f2f1e5c5c2c0770f612df600b80db1c5a0c2c18d800104151e5e3ce87b903061e840bf847b0f2d1e763ce80771a592dee0b88820887b10f414a4b7986ee0dd46a98d450762352a1b1c33506c52dc676885dc8f130dfc6d7451d8a3a00bc3c44b6d86622d2681889f49647024407148c18a1a13fc2da84c91bb61f5e5a488c110a6165c452428785de0a1c59147af8f5e05f43eb4b6b849a17aa5b4c00104192d9e19d81cb08292d9628684ff06f20dd47f583ef07e213442da479d82e21e725a9c3270ba11e760c2879c96a3139479c8740969f12dc25a88a496770f2c7114b358c7237621c2c33f0b4e0e12146c28d0e95250e26786890b4e250a414c1f302c9205672089f48fe701dc3d245a38d12168a3dcc7b90f490d8e17183628f8f0cd43e347e18d2e3efa3dcc0770f7205b441443f587ea2c8a3e3c26105c60a623d8c7b1102a05fc3e347db9d1e13923d8c16f02d61f5a3d0c7a1169e15f459a47a18f422cd428384ff0f5301ec2bf47a18f42132c007837906ea00743d48b391d520fba3d4c7a10996197c1bc837b0f52138425747a9802e003c76d80da8f4306cc3d088930f5201ec3de47a98f4206cc449817d00fa1fca3d0c50d09fe0de41ba87a10f52132459c83ef0b6a02a4419816d0f811ea63d088b10b820dd45a8850d0a0e174c27f800f003a16cc4528dd51b460f54613807b01591e867608b5109e62cd403d850d09fe13242d984c70a22007480886910c5601f40eb81d51e921d2c14d8b3b175e1e043c186b70d561f6c3d887b30f423a4c3d447db82fa1f843ed8b6d0f952d4658f8b34969f06cc0024b499676227c2cc884e9677164c2ca8844966b06cc1bb8375078e0012598c4e108ad1fb632f869084a307cc1288d0286770d4c75e425387a60e1a0d9c1b306ee094c59d83af076a36ca129cb4903660ddc007801d16620ebc0ea80031a961fb412988591a0607b40558c1e84a70eb40d98b4916620ebc0ea800306ee352c1ba81cf1a3e141c27f86cb0dd215fc842833b0bbe17d46db8db5043a07d412947ed83ae01dc1ba8377210e052c3eb8369166a1a3423687ec96630ddc1ba8d9b06ee0dd48428375166217d46d085f31b46177c6a28b4903aa073c0018d1d03ea3b0a5a4c1b316922cec1ba837703ae421c1ac8d44969306cc1d7837716920d646a54b4983660ed41d783771b66075c6bb4b3b86ee0dd46cd83b31b3d06ce1ba8d9d06ea2d2459d83ad0a0e13fc2bf8b49036637041ba8b3b06ee17d484241b396920dd459d81cf1a42154c02881d71af207540018d51075a005c00e81f516962d0436386cb18ca176437481b3042e0d6458f85df1ee609625a5c1f510b12d060fa909295b307e45a048ad87f222b23d2cd2d0f49094656c825096930ddc6d84b4783e630b25a0c3d510892cee6ce83b11b7d2ce62648624966b0ddc1ba8d9b076a36cc598c3ad163f141c27f857e86770ddc1ba8d9b076a36cc2309085075a13fc34f429d8676067c14e8e2e963b0b9c7844b119c0a3622544c4c51f6e2eba542c7670bd128d62e08dd4926f11bc3f947778c2a41d23a8c4e909ce38b2067cdeb019d1d3652582b982de2b92092c2b902491d2627c85030b6d06c6153821d03611cee1ac90908e3326241dc47098662165425b866c8e0f14cc3388f108a4f149c13a8359211a0662381c4351f62) (ReplayFast.packedGroup 6 0x418d830b041a0ec441c42c586260c2c1b086610cbe09b47fb831d0fda003c13682c502ae00cc33186610aea15e428a801f02210c76189830b06c21822162c001058a2d545b08277165d0b1675d827504f22cda15ec52b04a717d42da417582d6236206cc4ff206d02fe5c181d717ca198c32f8253057a02fc29a829f0b6a177c2f881cb162e00045ee800317aa18945b740bf84a60af418d8313017e015c0298b6f046e019c592821b0762299447a80bb13dd02fe0eb8bd517ca075c12982bd0d5a072c20b8037000203645b783ef01ae056418d83130a3e02fc11b85650bbe2c9410d8753076227bc0ba8974817f035c79680370cc612ac24c80e107e60c74166839509f210b422486cb0dd20b1410b80bf04a911263be8199163609e458643ef86360c4c2fd823917aa146c22480e107dd105e20b86610942126432f84a709da1824174868f0bf6391c22a441797aa072c5b781cb057a0c6c1898417046e070c28dc5fb08920ec45ee851b1649105e18d83130a4a17ec11c841707de11262f38bd8882f038477c43ef863a299c10e8bdc87632ce45ec431d80020c743a88b5c863b07d40f98b18857b000418d830b04160a7c460425383ae094c5ea428b8be23b92129c28b17ca0004331865f00062eb40178529057a2f742a085e50762094c7a7851d0e9e0f4c73686c90b7619240ce8533081e1ccc5ef42538002000c15e8bdd076217945d68529005e0c4c18b831d082e112402c815904a633cc0ce8b1704da00c403f80d701c2072c5928b6f0ea6112c1ab8c4084a700040018529005e198c330865f0d9a1c342b88bdf0a6618ac2dd840f04a50ec62f2800100062eb4017831b061607b410586d90d961b24374874f1e9e0c7420b803100b205640e5807f16de035c10e8254857b2eb400080030be20ec433183130cbe034c15e850114f6397c2d9852503da0f4c18e85a08763000418d84ab0616126432f83ef164d0af615e8565001e00c418b84a701c202143a1807e857b014c2b2428b975a2f641d8828b0a86151c5f182bd16dd0ec60eb8bd48517148424c84ab07da000418d830b041a179c3aa83b100062ce401786d90d8e1b2c2ec875905160f5458b8f29164a2c840e58b6e85172ce47bb81cb05162c845b747558002000c2f38521005e07d43aa475183ee2c3a356c0010005189610e80df0b6d10f600086610616197c18b852d087a3fda161ce1d0cc2128425382c308a917de0198055029a01fa2f0c33301361ab22dbc1f31625152e2dc853507dd146600780a120991446007853715e114363228dd68a0f370461083d51b3913fe0b8818112b913561738774801f1e743dc87a108f6003a241c499094213c2007c00f0f61118e199816486f709241a68a94836f0d440db437989b22cf21bbc3531cb102be00e8c50804337d4699821d1ae1007668982251ad9005e19b8a1e801f02bc0078337143e00843dc800f015e0cdc2b58377002e007406a8b7b0a0e144431f8797100a05c440785cb0c7231f21bbc0170a0e39f4288863f0f2e20140b8880f104218e42e58d6d043634c21bac7db1f9d06de1718b5883673a3c25940cf869a3ba2007c00f00fa02be01087a4801f02bc0078b6500421fca007c00f000a06cc01080af06f20dd40678f8700ee120a067c58f004a00140d9846100421ee4057811b019e06dc1f58e2d09aa0ddc25b8f7d175d0dde0b88832836f003c00281b308c200843dc80af02360de41ba83ef0962136427287411c122ebc0c080770ff1003e00280210f7202bc08d800f06f20dd400e80ab07de0fc4266858f036e1f043d984d9175e39ac23141b7802e0074066c0cd17f902be0db81cf015e0dec1ba8da109fe000c29487971baa0ddc6da8d2500a2355410e8c7b0da21b243be8c251e5231a411d885c89ff07540db437b8a1a13fc2dd85b70e8a075c0dbc50d09fe06dc1bd85b6836f02bc0db879706ee0dd46da8dd51b42372c1d8837b174e3552057c54b0a32163c3cb80af0bce3bca057c54b036e1e5c2c786250bee178428c835709fe0ddc0078375003a227c4278b79115a07dc00181a9038e3fa477f88b506fe368c6cd8d1d1836014410e80af01ae1be22fbc6890bed18962a5837b0fad152e2c781b700421ee43cb86250bfa1a245a7854b036611843a8885309b2139439f87411c0a38247508e61107e262441d475180421ee4312858f0f2e17f434481b70a9606cc2308b4f0ea2229426c84e50e7e1d047028e091d42398443a898910d11d4627f81b70c4a163c3cb85fd0b321a2401087b90a9606cc2308b4f09b2139439f8e051f9e21fc007801d131206a40598003013607d46064625836e2c7a28cc1b706f61e5c6e683751b3e14646a945e1908222342cb88928a331f5c2c784ff001e178c44f8893109e0dfc0fa88b500063fa40d441b78a1a13fc0078375003a0eb43a885b70eb61f2c00181c700f602bc4238519036e367c61186251aa514663cb8c271aae07dc42241b78a32003c00e80af06ee178444f884f0f7a026460f8c0d036e3022423c79706ee0dd46da8dd51b42372c692905b1aa91f2e3ad87510f2e1f2c44c8dcd1162213c2e08846916307d46a948998f961d443cb8899115a355a422c79706ea368c007801d108a0f5403d80af184d22b60fa85e7109d22663e583770ea2178442781f903ea))) (q (q (ReplayFast.packedGroup 6 0x142434685dd0bf911d630b880687630ca415e435f9bb2185c31c8866868b21cc417887d10ca0c2e19484df057b077446740cd819a0d141d88e01019a197c28085130c5a0d14185836706be1a3c2ef82bd02c600b42558499094e412c74a904b07d211d215ec02d075a197c2878191031e2d845bb8b8d03e607d458d8bf520960af41e983e917e22edc2a3851c86bf03341858367068a1404066865f0a1e1a342da83b0868b38042808513019a197c31685bb17bd094e1779014819b033419c825305de0d8213bc50900f63892129c0cd001a006c00a8193032a0ce418f80db0166046c24d80250b1e0e0c25685090a02144c31882531c4a0e248284253819a003400d80150326065419c831f01b602cc012858f12821d7c1298ab50ff5094e012833906c2126c2c783830a02144c318801501b612b428480e10ae641441c48f2d000a39fc17a818f004a005400f82e9027615d433a87c2819b140428980cd04ee0d14129833506be167431685730b66075c2c786010b0e32e407c85ce8b67163c2d9866f0b2a2e1c3aa466f82d620ba2cec2f504ed0fb60c28fbe84a70d1413b80cd0b1e14040068193002a144c0ca801b063e12a424d84ad01b61d7c05983ed05de15cc316825302b201e41df86b284a7063c28085130c5a15cc00a801f04a60ba409d85b30aeb15d40fa8b2d027e2d0a2bacb33027e2d121a2c277068a0bc4565434584ee03342808191001a064c00a8513032a0d1418f80db0ebe18b407082370daa16ec5c58b7504362caa1a2c58f06be2e1c1a24573801a007c0aa8110868b0d7c42685010a2618b42dd8d730bce075c6f84277819a163c2848501001a006c1b0827710a240542b9884d0b260d144214573866a20e442890150322064c0ca83690e2217cc4258e3104721de426c88351c0a0d347e78681138e20f213bc361019a0c8419a83690ae6165428990151fee15d42848501001a063c00d87550afe09dc03d80aa8aeb144c80a8ff70322064c38885f3047215d4437814b830a1e9c03b814a8aeb00340c7801b0aea01dc05582770e9e06143a84575801a007c08885750ea21fa416e80f9192d15d60c084d9032206542d987cd05c207741a68779119e38143e889c70d0115ce80a85730e2222ec0c281810f7e01dc3fa45738b1e1424280800d003622f42cb88a1068b15fc03d83c301560fc213bc27703f207dc6734277980e07d4608426f9ae607d46854253803e0034088818f17162cfc5af81f50b39058e2ba86170ae5052e0c087ce819b009471c8335019a0c840a5835f04a60b44006801f00ee0ba476987610a02144c31680251c720c8413b816304de063c685427790a2167441e84c504ba185c337416382c609be2d9816b0c2e20ba0b1c5010a2618b40128e390642356428085130c5a06440c981ef03e630dc0708237197209bc07c87f50fa21f340b183450e023bc2129c501001a007c289818f003602ac3d3879f05ea3b4c3ca862d0e9e03e45ff8c8903e6323a0a5c00d00360da40a580ab0f7e2ebc3c186ab098a1e7c3d3850f0a02144c0c7901504a63fdc13c874f04ed09e66758d3b03e630620a5c3690a1e1404006801f0a26063c0a5901500ee094c7fb81111b2233ac64982790ec31f3c0b588068297052c80a42779ad23424139882882970da428785010a26094c7fb80770a121404006801f031e044413b876102961f3c1e281810afe1c444374277831e051c3e7827304ee34220a5c18f195a1d840a587ce8ec3324c6598275190d0336006801b01ae02ac06b8015003603323afc00d002a006c05580da8eb7064c0ca833720c6418418f475590e2185c45e475190de185c45d474f8f7e185c3d347478b620cfc83147438ebe221a399c1010f9d1b6619b800d0326063c00d8ec720c51ab606b860903062042324c84d11520be44314625801a006c05582fb1fe918260b7816d0f59173e439859510e116ee41c861710a116ce3e786170fe9167641c80f90f91161e3f785950fe915d6439861b116d15ce30a886c8ae3189c3b04565837231c22aec639125115264a488ff120e164c484454388ca1dda2a0c34912c5148616185210aaa0f1a18dc0010636230410585f107c9001e0088007015914fe0878e0c891f0f64247841a8a2314b4738420783ca39dc11b8e370a22082a102c205040e0c7a154c2a9054a344a293ccc7054e32f204ec1f7013914862c2855f058504a627081288a37132427841b18a9206c228ac58701120e6a007c00f19fd128600785728893003c5c043e5801e0f9221ec00f0b9d0436007810c863b003c2ce409f801e027a162c00f1da90b0e00785148047003c01140bf86de1d1a016c31d000a10f45f280bf058a0b0c2b48e1d0a7e3cb45c1802d0bbe0c2c18983611dea112406880d701c22c5c0008b9900062f7c0f98526889300dc02b84490bf63f0414f847f01c601fa224c6630ab910f65f280bf05860b14002800f0ad2387429f802d0322198c330843d046617ec29a81bb0a2910f670e83130ad214fc7968b83005a177c000831b047a2c942f880dd1732000c5ef83b10a4d105e01b839487df2c443bc42c385860c7605f8001058a15a40ec43179cca115a162cbd5017e2f94000830b06260c5c1b082c5052e10f430442c5801e2f9405f8bd5058a0c4c18583610cc619843f685f51d3e) (ReplayFast.packedGroup 6 0x411401e431b8a563cfa141c00105050c2e0c2902c85230d1c71e426f86a216ba134c2690749033619f85b11ee902b614880cc8037003400f801b1da20d4c18d826e8037006c3e6816b1001006e8318193031e082c006801b0b5201dc0564291867e0a4215ec0a91c3108ae304822b10210ab61f78e30855301ec01642978cbe40820fdc50f0a02064c0c7820b0782418a066c0cd032b1d0c47e814e82f70384105414f83f61f4a066c0cd029e1424280817b06ba1ea480a417b8cbe05663ad801c819b0ce41b38f5306a2143c28485d502b20d042898e87035a0da431f82d1019a06040b588251002202c40386331c4218e419586110cb103363e680cd0b8637da0acc82b1d0e05ac3f7414f82b2053c0bd87ac829f05643cc814f02e21ed20a7c68b0c4a05643cc83390cbe14240c98513032a0a5c3ca893d0f5618fc31c8bfb063e0d4c80f814f0f450a5e0ac816b0f31053e10b87bb0a1e14242e185d5186a31fc0b0816b02ce32dc2798795029e3372148c5a720c509de0c28eae84df0d4c3ad425385220bda0acc6ad02b2064c0c78339041600720acc0d7001a006c0558747015905460a8815908b108ae0fd807702f507ee0bf816f0f8505ee0b781830f31052e1728564819b18e43e840cb88f213ca057c225043e343a00ac00d002a01fa010c0210e661f8a010c0fb01f221b200ec01d05de144c06683510a1218fc010801d060606440ca818f052a02bc065813b8276052c2938cc082970ab41548d0c827735041548cc68197005400f814d027502be0c780cd060600740ca8295052e184401083410a02144c1298569019618ac08780af0afa052c41787c3103218e416c84711395052e26f86390d021e2c3c68e090d4e195c16c87f50f920cc471340af819a0074280825306a614242bf807b015d032e00e8253019a0c0c0ca818f052e0d4c3a28277015f02bc0658835049a1e8a065c24504921e7a057c6490f75008600e80cd06a60d441818195031e20f4405885705de094c14b82950042189c11580af048a1d1443d40af90ee1f44235874510ae143c28485010baa21ec2bf85c3078a358a010c5010a2618ac087830a803b03341a883530042215c433883d029602bc332801d0a1214040c88513031e18b40fd835d202a05ec811857f00f6032a0bdd01503f6063c34688790bea09bc16e817b0fa201dc3d5426f99da34fc0fa8d9083f70cc40c8818f1ae634d4137821d102a19a2010c0af0cca0074066835306a2142428085130c7e18b4010885505aa18e46cb835d1bf100862808513015e19940fd862d003a033428983510a1218fc0c886391bf200841ae85f3202907ee0578665003a03341a983510a1e142428085130baa18fc316850f0a0219942da81fb106a218c2ca8b3483f7064431c8020829702bc332801d019a0d4c1a883410ff6201c40588010296202c28485010a2618fc31686391ae1052e12e81dd0662090c3cc80770f860b4c37d8331029502be00e80cd06a60d441a080af0ff620bc403880b1002077412e832904561f0c0bbc2d30df6052e3758176815f00740668353015e052c0fd8834829702bc0a580cb803e03341a8801502760d4c00d80cb06821424289863f057a1eac0b987d0857b064415e80b9068a090c0b987c8868b310c62882ad18790af63d3879f0f2a18e481a40af829603341a880af02da1eaa057c513019a0d44284863f09be052c15e8353002a006c065834106ae06441a287a70f3e18e416a825d204e1e2c37a8f610d0a0ac415785bf0246415c05743458a2603341a885090c7e052c15e8353002a006c065801d01720d141af8249048640a4426435f8c7231421a2c5010a2621443168639048635c215ec0cd06a62194115c5090a0206440c782f50e8a408a0a5c01d019a0d4c0a5883500ee07ee1a8835310ae215412e83410f9a047c16981fb0dea3daa0fdc35106a6215c169825d06521bb40bbc0f904fd052e0fd80cd06a20d040a582bd02ee144c280822a857b14042898873045718cc345872b0c61052e0a5817110dd052e0668351068201dc0a5417790a22c1443e414b82962c140bb41fb89be03341a883410f1607ec43386390d0a172c43541fb819a0d441a081fb04560af4185c16b0fa10af637a878b09be18e43428e3d0b961f72115c0cd06a208ac3c584df019a0d0474c422b8a02144c43e86330d16273c31841fb89be05c442583b110f105de42581770f91052e43c81770fa1007630880cd06a20d0418185090a0206440c783450c66007441c87fb107a212c30d86391f9e21243c684cf0dee0e4c71e868906ba408c3e4401d8c220d1431980cd06a60d44181801d0706133c0a5830a803b0d1428980cd06a2142431f858f0c2218cc1a9835106060c2c00e8393099e052e26c814b0652186c42f82bd10ed00761a883530c2218cc18583410a1e1424344835d1dc6136400e887b10ce215c1228b3d065207740fd878a803b13640c786391f9e1e3c370835f0322215443881dd048a0074115435f8c720ca416a88cf1a8207bc677430b904a21e4430830b10dd0d16066835306a216ec1a2835f0b1e0d4423a857309be4204750435f8a260d44284863f06a614743aa85870b2a0d7a2c3c873105e21f443284df065215d612e80ce8a3b0d441a9834508ea14740b887508ae7185c433451d8a1e)) (q (ReplayFast.packedGroup 6 0x20da243c5cb1ea1106e79783739c823f3a1b8c6150f11032e0658181030e05c425c837306e2204c3e284d914f21a643c587831f9e203420d8831066638c41708f2f1012184441183351f25106e065817103021f140c3881306e60dc453c878b1f9e2034175835106720d94767868910060de441640cb8196106c24380770fd50b8e1718fe6890f032c0b588268837032c3db80cb02da209a20cc0750b1a01ac011438f8d521e3c6c4436f85221bdc3c6883686db15bc32a40cb819611ec230836d06de106407d848686df032c23d847306dd0db6065847b08e60db41b7c7e502d6208a1b6c36f0986032c230836d06e6106c3968419071e17b441844878bda1fda20cc41909c2132c278438f86de130c1b9838e88431a2c17d436f819611ec239846109c20db41b9837106de146c44d87d9097e03ec20d872d090e225a1c7c3710ba90dbe1c780cb08e61a3420c88b310460dbc4534419819611cc1c7868b0b5611841b983710bda1064396869b09b622ba20cc4bf071e032c23d846106da0dcc20d841901f6184431987f6871f0e3c40980cb08f60e3c0b587d486df137c1b783710a31032e27084210a1e0e3c1b983710922032c441888909b6145434d888b0b8e1de42d940cb8922032c27985c70d161a3445988bf0c4a17b2248c4e108420e3c28088830bbe1084270849109df132c34584ee8a031404287c4b10a1e13ba280c5c109b60dbc1b885010e4e0fea287c38f0a1e1a2c26188808a1f131426188a2884313847e4438f871e132427084ed09c2144c230847b0842188a243c4db0d350e3e28986090a1e2274270838f0a2a228c24385c71135144e28985bb099605fc7d487de8b77182431f84870b7518fe2ef83570d221cac28988a6890f119c243438f8a1e11ec1c7462382fe171c3f24609819600121c7c17f0fb104360868023071e10d22ddc8af0a27136c1b783710a25143e2e3850e8a2b132c311450f8c1218fc411850f116616ec065888f08e21f9426f8fa71f5222e425885148c7f032c313c4670009189623388908c13143c304816f10591826304816f1045182624385bb0c11188e34384ee8c133e9c0b788308b77118423d84730b7605fc3f245bb89c2143c210c5bb1e3a121c21045d589be1a6a2ddc17f0fe1143e0b784c30686207c1b9837109b6143a2d0c4790aca3c2c279442182fe1fda065c0cb103e1684065883109b61084065837306e2131434c878307be171c41145ab898a12fc45c44218196168441884210f36171c41185ed08d601e43e244218bc210842dd85d5019616ac34684f3090205f43fb45ed898a0db41b98f250c2a3ae22f0c4c90ac9175626280cb06e60dc42e388231e4a1de434d84db103d173e346900c8b77032c40945b39e4a2212210c0cb1026032c40f84211f96046c3fe881d063a3fcc40144218196207c065882d1282163c345836f06e2108426d85c1103a0fec17d87250ffa1d8c5b5442189b610822d5c37306de0dc424885ab1146227426d85c107f6131434e45ab86da0dbc1b88831105a13042c985c109b60f5c78283fa89230db41b888af112e124445540cb8196168626585648b3b37ec0ac45218b823cda289c5131fe1146670985138b821ca2210c37306e2130c04b8c848197108406584df06e60dc4262869b0cf61de43c5851305c114561b983710d3619ec3bc878b1c52144e321883688431084065c4e108f228fc0b7888b019622bc26e837306e21a3445f834f0a1f3c5c726442182de171c065837306e21084442868d0aca22cc25884c909be1a6444d87831f2d108626f84208923164c544448786da0dcc30a84bd1d720f7a210c4bd06da0dcc1b886151dae124220fc41f090e1082284c509017a02e45294509953602ec507450186e20dcc33d44a18bda390c4fa443d85ae0b6416a899a87df132c1c143eba0be0fba191c3230c450fa625b8f3b1f9d011e1aa82e9008d0c760ee82430dc50b0e0f4808e8553075414d4277950a1e02103ce451c9906be10d8049035d003600682068457003428a41fb801a14820cac00d0a31003e006800e832700342504191801a10f20c7c00d17490436006810c82c7003418e409f801a027a0acc00d0585008e0068022815b24c4010c16f11d1007e0b3896e803b12dc23684d716a1006e1a68e1a802b137c791400d801a02b400e8194801b14040068193003e144c0c7801b045600742ce833703da08347fa83eb07a60fa40ac82f505de0054088862d075a3f1c28085130c5a003400f8111031e00840b18c890b4232720acc01b0456007419b818f032608342ce8ff507d61b642848501032207640ac85650afd056613b87b502e21e620a7c47f0c9d006e0a781910326063c00e8337041a07ec7a1801d066e07ec154815906ba006c10b850f0a12075c2ee85fe8b3b064c0c78f810039161e2ca84b71c1515f60ee8fa0829f01dc0a7457389a20e0a2b8c5ff0b0a18022b2c4791d81149e01a81d8841319c4104426784ce28ea031c0630385147637f81f5161514560ae809f1c2111d607a8164840f0d540f28237037e197c19f8207013e05748014207867e197c1aa81e51c22346c10343ef912a3032102c00104090f1623b85708783130c2f0412988e604a21d8c3370e6d0e9626885aa86cf137c820435f87c614521a2c2d50cb108861128220807b) (ReplayFast.packedGroup 6 0x26c4ee8f890e3a3814379ce1312dd1b8e17487108c3f40bc844460ba08a0f4430045ad931226cc3d78fbc8b4f182c7b8455f8656233a2a1c68b1ea50dee1bd84851ec910de125824f11890e0e19f85ad0a5a0e0a219c9bd0202266a1f4c55f1c3a08ea1c5cb6313610df604b809b11890b8e2e186e2852f26ec7098e411f2d084683f89ec807300e468841c585ca3f0a0d9c19f1cf502d603485a6813303d41334069a08e06cc0b8818100d204ec461895d013202d44b88597042102d605a8ff312e502d65e0896a80d306040b881b300d202d40e28171030225c40c0817112ba165c04d821192d6136425a85c10c3e1c743518e050e821d9471f84e50c8e17a20e2c1e5067225c426c8353096a0844272846119ca11bc7a98415080a133c1688297041a0e0c0e2861105d20ddc4b18efd0c722d8c6ad85e71bb10a5e267858f0ce2009421b8433052e0e2c37942118e7e38147e78963001a02dc10885c112d502d60b8818100d202d44ae897312e21c243c086b70b26026c30f896a816b06cc271901880d306cc7f981b3030205c44b9806912ba19e43c086b70b3215f404d861e80d3136425a833712d60ccc2a1896d0e42118403489631f9e0fa43c589610d7a1a8c7048283016a0b84048837d0c2241f40b240698666105419b8353096a0b8c034812512c2027c0488e3104ce1e0c07a8f628e4313641ba907512c6185c17189608c6327f42cc8a608bf3031c0648022859f096c13d42118e7e1c94390857c80d312d40df8139019208dc11d83150b7e0b3c31a806908de19f2059c0e3006202ca092c1e5165238441088001024912fe2e28245097d169e0c085a68b57185c4ce41b3830206cc2d3c17112d106ce1b981b302e206044b88379096a13643c886d309ca414c2d1c07b08dd14ee4ef89e1066640ca0d9c1b306e505a6715816886e706040b8895e836706042d583730d120da42d7830f090e138c06c81dd0b5e0d4426c817112c60cbc46789610b4625b40d9896a890f1a2419c83850b4e250c106853b051e18c42fc437386e606043cb84e301b20dac243817112e6258c5a6896c8f3325cc4b0861d12d90dce0c087990f3605c44b6897312c60dcc792479b8f32060409d848782e225cc4b183331f9e1e2c70482e10c223f3c3c886d30f161a8c35e84d9096a1394230896b096a0f2c24380b701c602441ec816506fa41f23ccc1810f2f16ac4c484b502e225844b98e610ef238146c4896a89af135c3a8467d89b21f6c33e45378a6e18023cac18511e51e261a68b048f0f0c3c2d7453795ba14da2bec18112d511be236846f12cd02be2be80af18920874622477d930a19e44f647778b26165c4c347758b26165c4ff4771869a257a36dc5c1141115f66ab8d27043631aa243c34d090d07362fa81cc858309142be4061858201820a5c3550295161617785bc850710540f283531c220cdc14141fb8b0a07ea318c6db0c611d866378d2b04363572120c24113091d7e4cb8f9713291d6e07d8aac8b57061c2d54755813e038a3a8c34d0b961f6c34145ab830226e44c589bb0b5625923a7c63913551d1e4a685c3121d1d0e2e18ae88e7b156422a4737a07e17d47d147339556379215dc2bb08bd1cb601b83968e530cdc7e841038206216c106438d899a0e3421a47278bce376a2fcc3370b4e17e40e9820c8e43135c7c646ff858a082a1d3c553074d1bd630d8a5a85070a0c10546e38b82263a36cc4fd1ca51b5631e82ca8c5b18b42828fa288171014356840b00fd1abe2b18f8a8d5b00dc01984348817015402c8f9c84d3102c134469d9c3a399416546998bc6370a133c13704cd09a631d82688ae302e42b8467b806e41ba306c4f90e790f5e25483d68bff3bcc2ff8dcb0bca37522ffc5e30bce37322b8c0bb153914de2ff85710bb9129e05c80bd12d50846108853704150f5e253860d063d02d61e584b5016a39241eb43c5899e0f12314c49512f508560878fe4807b085429c803c8c1318a430446758ab2116a337c0370e2d19a60ae8fc48cb32f840ad45d58baa028c01146579f2a235407c891a8c9f38746904649a076233216fc2df2071162e2c5839b811a0e6a21ec64f087a1922327c43d0c9d195609c81370045193e16f82db133119264d582dd1549190e78c8ab10c2a2ab22f5c593049217aa31fc4950ee1189623288ec8c47098416745d58baa008a309c40b08bd18261c6907a8bab0b1439045bb9c3a149472c45b3803210347194219826616ca09dc17109c6104c1b58337143e138c1b5841305ea0614271841306d616ec479813b11c23804743830d061e383a09dc5d511e2237c1bc878d0dee170c1a684d9065641cc4718639119e097416a82b1055e04740d58219027617b67a08d3c8b77138c209836b066e16ea2eac3370b7640a447945bb8ad6238c7e7878b1c123c942dd82e111da0bc42e4cdff0c223e622ddc8e107d2238a2d9c12f004516ae1a580c3090d06ce0d98d888a27067c717820f0ce22e22092c1250a26064411c458d86aa3f5a1bac4d906e9161e2de8c368a9f0ccc26285931762174228cc37f07b114563528f1b0d5d144e3308d1a8a1f067c35f40cb8196184a07bc0cb01ed13de06584f6876311c42b7865a839b0ec40e683768913171405e84888a03172433e854f07f50e3e1c78fa4897f0cc42c344918f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec0b6854f12d507ee46188d3066607ea15bc2d51cb50a5e2e1824909410a0e253898f0176257a11ec34f0ee108460b6895f12d60c744ae41fb8b822d220dfc8db02da25ca0b4c8d102da25a2081c96d02da2352039ceef11b10186006801f00c21a342708f1d09e611e4395836905a21184002807312d227644e984df0c2a3c8c37189ae80e71a34270872b09e611e43058f1d00e6173c7cf8341020606b42de837113b608f44c84103835a05a2039c68d09c21cac27984790c163c741b480731da20cd42de810302d3279c1bf89e70b7a04544d4861b02023272081c16913b6260408189a282d318541bf8da48207026c1e585aa80e7075c29b4061801a007c03984e1059e27b44eb85c713ca12ec4b884df13be0f2c0818f250ef2381434d8d8913ea20dc7588403132a16fc31a89b506a610541bb8eed00c216ec15d410393da26143be87791c0a3ac44da89890c3a269a039c00d003e01cc4b4832713b22744709878b0d7a3824081897d175e163c17086110666131430a8e6113a6267c70683ff0519040e19389d91c261e2c7048595066219b425e829680e7007c0068073064e05a40f283370b8e01840028103037e163c2c98e3713c225cc4f380911c261b3c1f241bf805a00140b4841505a207947cf8353066e0094108831f037e16fc2e0837712d6276c15b84df0ade18541c541bf842213040028283037e393c4b6869f1e4e15bc30a8dce80c3171c0f2841506a60cdc27084790aca125424c849b063e018419d83771c9e39447ae81fb01c238da030c2b700c2169c22c4073864e1ddc2e38211098201cc26083330ba21de43c087831c0a1adc35584371c2620dc4bf86391d2626c44c489a080e725b44ed80731301084610889e112e6279c1e58e13069e12ec3c58f370d4602dc2d6432789c20b3e265868b09e10a0e2608da306fe25b40dfc333169105a60b4897312d6257c19984db206505a617184df069e27d43c58e090ebe0a0c29d40738b822db2006ce6f02d226e4006801f09860c9c4e1833309c2171c4de82cf1e5e25e43bc86c31c0a26ec1e584db1d62362434d89ab1316100c1aa896513ea20dc2df86351cb239dc0df80b7018e0d9c039811d08f2387422f42cf8b32026c2e389bd0986185433c83c10ef21e0435b89bb0796136c1ee416982d20b3a14bc5c713a505a600f800d02d2171c1ad851906863f2c155829707be1de47028e1709b63ac4341848b0b7e406a039c4e109da18fc24a813708aa008c0398e1c86b7171c7e582ab052e0f7c3bc8e051b12385a14bc16f12d905a60068169003d08f61e585cb1b523cdc1bf80c312d905a618a8e17064e0aac33c87790d8638142e38343047a136c75885190d06205c24585bf0c6a0d540dc86df029608e405b8169052d0c9e2708f1c862b05bc4ae4169862a05a214bc79912b908f60b7895d0b3219e404d84110f01003600f800d0479091e0388022801b39bc0ff800d048e26e414b8964848f003416783270ba21de47028ff11461003612389b9138626ec4b2834f0b820f2c79b80b70186262c00684df1c9a1e3c35483fb0f1a1a9c261878b0d460cfc3a785ad0b1e38dc1f780910c220f641ad85a100090d6e1d7836c848f0aac16782470a320cfc261832514620f2c7f884db0b820d0c79b8793016e1c14006848b05ae0d6c2d7858f0bce0fbc3088b628b5f3fc43c586a30b5b0f2c59183da848f085c12380d30b86355a28cc16f12bd122e0b78962886f257404d8f8912d508f611e89b9059f05bc4b4423d859e08f475188d8847b08f44bc8965119a09342cb834f091626ea11ec437047a10dc0bc88c50b2e397446942cf859e07fe0ff897087cb12ec1e58518859f0b3c4bc8597137617044b2834f1c9a1e3c3b385e90ade1ffa167c16f12ba092c11e42ab82de25ca120c2ab04822702155c247048a25e2141c3cb0e7d08f64b8896512ba26344b541ff82de270200fc01f06d502661558366803f25bc1dc801f059e07fc4ea84c1013226cc7de878b1c1239844d28125833e0bbc70086b90e7241aa04cc33712de0d444c48361134a0cb473087790f06381435589f50b7e27742e5899303ca049404880a507ca02640b241ff93aa0ee44c183310b3213042d689a50c2e07fc57b87790efe1e143618e050d6a08f44d9834705aa09745ad8700847b0cc41a88fd105d20c141838ce1169202dc10f85bf047a264a0ffc61715ee1de470282830c2e2bdc3bc8e050662166426081ff03ba264c5a488370b7e18d402341ff8b32130404d81fe859f0ee400f89eb1fe61a242d78369061e121c4f583b9003e260c3448369059e0bbc4d242cf8772007c2d78351136618e47f9899312de137c1a087890f160b3c34243ff81ea3cc2167c5cb13b90a0e7de89b2840b233c12e877a803f27541dc8709003e27741e588d713d20e3c2e08993040a26cc1a48f37016e2d9a102c3b90e521c2200fc3b90e120cdc4f489d50e420d4c0f2841505a2130c4ee83cb003e27ac2c983331f2e00943bf87810d6a1adc7c4809102c2399c141820b134a065c1678204803f105416889e909b61704379878d0f1e1bdc35483ff016e0cec00681ab136618e400f82b28e4327544ee83cb0e411cfe0618f368e4327a44c989dd069a171479b80c312dd1c7631c82d50abe09744e2470993d227544c185970986) (q (ReplayFast.packedGroup 6 0xace79087788507170433e4069850601a4823428380ee01a452240c99c823c92037c18511b901a6136875700d101960478065019201bc01141eb895a07aa110c58f004a0ad210ac423056907a6309862a83830704311408f83d2031c1e780a1011d080e0ca83f0840337ec2e941a586a619320c7c4951f7104ce0d28e68820f0b9457c40cd85063402034c2b3030e03340c7817104020f4c03482f1096a0cd40c3813b020e1e541a681850666237481e81dd013604cc3c1418f82e2063a099c6ab08ea04ca0c7c18f04030f4c03b8068831f04ec1ad818509b21c3c46e41338cf20cc42cc8200820f0f4c0838068819b05c4066406581c601940ca40cd8566061c06680770266061447441338406046c3ca82f1066a088420284cd08ee043c10a8e7502b600b435681330432063c1e78e011d120c34228829503aa316a110c18511d6189411042038276080c1e284b9030a23ac31284d686b7061447842038f2a061446e88f1097e23aa066c2b3030e033410184b906b5080e05a846119ca080c237435b89b206043a8896a867706044b9422189b212dc3a840cda0a60334271868f0359033605a84e3068a0cec27f80cd061e08821a2c18112e10cee1a684d9048a0de43c886d3030225ac48684b30b1e3fa44b6425b8b96170c52942018ef21e0437d86dd04b62ef4100401f9b121e2c3c787910dc21b1400f432b818602e44a743019f22038a159c2b314890b4e03e8004856701dc8234187830e05c4500418786e60acc0c3817105e20cd42b58a031bfe0c34199841b1f9e282c3c5810f1c12206c14c42bd899a405a159c3730566061a15dc18511bd0ace0b882b3057633a450142bb89720dd20c3c171030e2812159ca1108ca0f145054291849625d2101c4cd071210147ee82030c1218840b1859c851f14147fe427d83a20af213dcfd9211109be2e58742844f0b647e64221809e16c41109078842313345b98389175612941ff843a83d712ac0f54205815216a477b82bc83e300c478941ef869624fa086c4cd021906fe23b8f44825b04b480741a78722008a090c041059901860048e068037006c030820503dd018603081ef035a07bc030801b05de069c1318120834f0bbc707830f1c010486289809980ce027a030c061027a0dc41ad81ef0132006c7f98061037e048415d825d069218e40d3836f14a239347a5878d016e1bdc7da833a813307bc030813d06b607c41b8868900360e144a18061027a181408a81bf00c2006c07c81210c72026464c41f180c20d141ad801b00c20cfc0df836d069a03e41958121057605ac12e82230986297435d86eb1ec20594800827a83df2b6c030c1f103de01820f8c1f104220182110c28f0c99084600d82058b6202a410781d10e9507ee16a871d024507c600d904900c102663c38486803f0d3c0ee85cb018619dc04c822e8037006c00f81ef8236077e03b83b882ef04f406c41078d12285200fc01b020e007c34481ac820f0ee409e806081ff041c7d540f78c72124413f401f80ee007a065c6690329007e06c80cb00360ee408d83390d12007c26783930c220dc4006832904ba0d24768836d03ba05da00fc11b06721a241b88349001a0ca4169825d1da218e41b681dd0df603fc375801f14ad032e00d83b902360034090801b04de0ee200dc077003627a40ef801b01ee2bb417780cb15ae1d5c55082d90c72297441b811f0f1a1e4437b86c505660d9c112821b0245077e07b801b15da07bc5408ac106520ce450f8fd11542077c56b41ef80362b044f480f715da0ce47e88ad70c72069a0efc1dd1606136c46741a786de297207fc25d06020a42065c0f7003607ec576401b80ee032c0d3875701b2069c0658e0106820bbc07f81df12de264c4d984df139209140ee85c3065e18e400d878f0dc2078611382210245077e09082d90c720db412285c3024717b46a0412182d6289a07fc1a71312032e06c81a704223d4c19c8ecf05a20d4c13e865f06e20ca47e880cb02d6294451380ff01f2136c70f86391ca2233c3c58e4703b61bb41028b8f19f6324207fca51144e136c70f825d069218e4467878d03b61bdc1e640cb8652085c268896f0fce26cc1a784df04ba157c31c81db03c2077c41b83d70f161e3437686f7003e0abc15889e30356048c09083a5047208dc7288e4703de407413d86110c3203d407f85731fba032c21d818d15e61a7c2a3856d19e907be0f781f101c2304a108c21101b106fe16981be84230dc41ad837d02d628345288a2703ba08421bec32912de264c4d984df0ae90dc61a289a486db05ac506427d8e1209f4535835b14de18e41b789fa84fb1c241ad82bb0b2e05ac5288a271c3e130c04d827c86b707ec0d3434582d6286215dc16b149109f63678f8884bf0d1434041a780ee03dc0d389be8423136c2af41fb86723f420dfc2dd154d05a62e1901282073d643c740f780ee0d5c1dc40cb81ee13dc065825f04f901ce1ac8d9480c301dc006401f86564022006c01f001a01840b48073057608440df868d0e56040c30a835b1da23e7c19a81fa86b701cc15d8211037e1a3439581030c2a03441418c810b0a1c42108cff31f96084215dc0730d1a1cac27088d3059e06fc46181030c2a3c943bc8e051b123ef446388cb1f3e26240fdc0b106fa161a039c16900e60c9c0df85930982) (ReplayFast.packedGroup 6 0x1aca027cf2d009d13be0bf816b146d127e2c98b3b1f2d125e24b849e8107125c04144e38c7e3ea20dfc10f037d0ae652582b907cb05ac006432782fa003215cc74d05720e9427183268573292c1f2835705710f961f28ae5145a2c04525847b09c23ea424a8e311ff60d3c26f877915a2381409a8fff0d010c9e1f28ad10a7e2bf42778327160114fe2e383e489df3c943bc8e051f7a292a271c9890e99137600d84dc82eb23c40b588d909c63ad40ba84e1145a11ec4ad8ffb1c6224ac3bc835105d604d47a28e050ae220da0baceb3127213bc0ba878b1c12138c319895b074a05ac79288d90a7e254a0bac175074913be49c83a509de05d641b86350c7224ac0db813502e913be27184e10c221e2c704816b11b211ec27782e112b5161e2798f0b09d90ace15986a48afb136c7bc4575868614822b9c615097a1dba2b8c635006604b469740ff825e03fa2b6c4e10d1a146a2aec16d096515260b684aa894705b421d430982da0f62100c4f91fb505066698d7b0282328a0aece810401017e3ba89f70b2a293202ec6311495016e2a4894109b211442cb84e2808b15740228e6302ba057c011805d00be016c18c830906a608e47e88309094612a41b5855f1ca2391c22f455d85ea15722afc68d1da115761a9830906c1153e19b8d8a8407058c1014547894e05bc24c446f81520fc466f907887ef02a42d483f087870f0c01b86b283830d5431e81c0874b286c0b78aaf02d6269c23783a51f65007600e83f682d300740b4401b803a006a006c01d001914ee00e855c8a6f007455e4513803a25ba282c01d1251140600e891089ff007450644f7803a264a272c01d1545138e00e895689bb007458444d9803a251a26bc01d150d134600e8aa6899f007456744bf803a254225cc01d14ad12de00e8ad4896b007452444b3803a289a255c01d1431129e00e8a5c894b007447744a1803a26fa24cc01d15d9124600e8a6a891f007455c4487803a247223ac01d134911be00e8ac088db00744d94465803a27a222cc01d13d5114600e890488830074537443b803a27ea21bc01d14f910d600e8a7e88670074581441b803a2b4a208c01d11ad101e00e8958880700745504401803a2a621ffc01d15210f9600e8afe87bf007456b43dd803a27721ecc01d14a10f3e00e8aba878b007452f43a5803a2b0426f868b158a13840b589a7074a11ec7d48abf092a3c943bc8e051d4220dc7d68aa8823304b408c43a5803a171c560438f8db2395a1b7d03f1c49031e0638654868b247c32b8cb8863704541334085810a03848084219803a05fc00641a182fe056600e8aef02b211ec4e1816b1471056600e81a115c22bbc2708fc915ce0864575837f08ce056210cc01d1e3e2bba0d0ca3900f206820d1c7910d8a1e3c35484dd0186172c0f7836f080105666ce81590882058465041a182d6270a0accd9d19ee308205cc6610cc60562051c33705ea38ec8398e87002e0c3418780a3033e383c83582950d7e043c39b868e8147035c051835b002e06041248e3b061e0cdc05c807d00d6001477c856f1aa607540e7820d0bae02ba05cc0171c2a2ff2051c01701ae068471d801705ea1d140c081a300ea01ac051830d00fa3c0400e80d71df206040ab8b5708ee28ec55e85d5017602e463641a39c760c3c00b8e8705ea0cdc06b85f30bea1d2c10681c900d63be405740a3802e035c05181a181a22ff20c0c01d2055028e17a87450b7a0cdc8398e87002e38ec187831b1586101c28281a31e22068406b847700fa06040ad821901460b3421a84b102da00745068a2714320adc52f418188ee17dc0c0431b841a0c6c2fa862c84f309e40fa81f7180105e6321891f02f20cee19d8a170c2a287219dc6170de90c8e1918733155636343258dee864718443778aab1bce19446c742838b2e28ba111ce4d0f261c1419141818732116a05dc01d141a02ec524417185aa26b209dc1b9200902ee1c78a50816b0b54111406f803a1f82034c01d017602e454c401d80de05c409d857d00d206044b080b5003a1ffa09dc06f20a502d60379053016a04ec27183b902360cea09dc06f20a605c425c84e307720cec1a283391fa20e9431c857d0b460a0a037c077027601ba137c26f07890f3652c8ff1149d09c67f282711fb90f1654985c115190f0674285fa865723cc1e08a10822f15c419540ed81da045a1e0c0bd01722952165c55b05950cae1958914874b05c4639433b82e20cea164c30505910e4e21980f90eb50e460b185fc871316c43b4427d815216a413e874a816b01dc05a43799c121af41998baf02ca163c048874a84b7096c1c88a0e86e713e427d8f0c86df0e7482c410d86de04321a2c17106890d6e1ad8eac839b17bc0e64187830e2a0a1b8c15d0b65081e26d8500830b1704103406f830a05c403742bb87d6000a0c2c17100fa01dc0c2806900ee0e2423682bb09721e5473087830da60dc20c2c18511cd0aee1b9902906e601dc27182f506f2069415d437986b60de42e1878f0ece0914169ce7905a501be03b806e8723096c36d435b82e20d6a1c5c38b181e07dc602438b9a0a2d1c6b04389830a23821c2c6a30e5e123a1becdcb1b3e0f546114375869e14821b9c07714890dbe0af836e86e31364272436f899a12bc1e7810c86db35f40fa8d38856b1d1c2e585c11225))) (q (q (ReplayFast.packedGroup 6 0x1adc6c144718972138419f446b86ae05fc12f846980ee25b2233ca47099211960bf8fa912d90f3652c8a5b06ae12e42708571148e2d4c3bc8e05079906166da83af1b4100161bf8005030a1c6a21bc45102e90f0e566826f892a18fc7328b3084bf097c13788ec84bf05b41e140ad815a060c12f4395806e10041ca428982da05bc144441b9b7236941d78dc48803131c38143ed9a2e369218bc4e1093a0c5c1a142c38bf20b0a1e1c18314650ede6a48d4f075e357a1dacd470762350a1d6c3ad1ea900161db800487670ed40024381870200121d8c3b300090ebe1d7800487430e84002439f873e00121c2c41b1af50296052902e808703a4021434388f6138a02dc58f00b5088e1a1822287070cd42d4422d845a0c2a1a6c13d022507c607081f0809301242a6433f9e3a006a0c9c36b03250cf60ac893a865714bc1e1431f8a86006a17ec36b06790b4e09f814719910abe2978120822f045c195427188d20012137c16f1269097e0b68a2e82930fb406740bb829227d205ac4ab0966076c051843b065202d405d41db8d2e1a4c2ef8400817702ec26d83d881771de425984ab05aa09741a48639119e1a040ed878d0dee0abc0d580bb0a2638c40ed8763054a0f142ef801b0d2e033c051843b049a077427f8353047216fc16940bb896618e41a482d504ba1a043c686f7055e06ac3b686eb04de097c15283c50c36177c1d8801b09721a5c00280cf04e212d41ec80bb1e960d4c803426f8c72199430b832d0d26097c242826f0cd50a5e19984c502d612cc2558e6104df02d43bc424983ca0cdc1a9831e831309bc0c482b4830b12ec1c2405f89661a3402f8a250b8e12ca02fca2900be06144f8405f89660a5c04b8a2109923c943bf86a70c2a1594002856f08ce197416884151406092402f429789663c943c186ab0f021d9c2708e9102fa284c4b1847b0d82280c2ce8fc91441061625e8615145241c43bc8e05012a093428a82fd1c9a288a02fc0050ade0d3414b81851445017602f805c858b34dc06e8c5285230904148422b9dce14fa089cee102fe027e0b588e4809f01dc00d85c70036013c2d88ec0809f013c00d8fcb0b62197c2708479058a044c069807100ce08ac04f8371081a2a5a04fc09f0bf2038a162c01b09c2013c7e585b1067e197c1c181d50afe01c4033850306e20e22089c5b1067e013c00d865f086e138400684650bfe167c1b8807100ce08ac089809f058a008c65180e30416023409f814703a2111c6654465886e006c23c84518ade001221bc04f00ee003400d8fcb09c20b3c2774389813e1bfa027c01b1566013c1c44433811a038a06ac01900260352052c0a51652018220dcd390bca35fa1b5c5b109960daa208c5351d6d0ab615684e4880f03e407d8a688783070c1e044018cca0a9216fc2df0c910dae200836a842710044c482128803033c209822d05e2100417c830886ff0dfc0024403880a11dc08783be88033f9c0c043ff88e200121aac48504bf0d2412f434799be1c8a197c46b12690b36166908b072904ee1aa813a855b0ab427b830f82d613fa156c2ad1c621de4702830f09ae0d44175856b060a100c27f430f9d621002156c3ff02de13fa151c1ed0b2a0934307422d81ae128c1b580a380ee028c06742299d2212e20fdc0b50459048e1ec8d8909fd040e26882ad083502d631c834905aa097470286a1016a1bec33f82af09fe076c48b40cf88260dac21984070672033c50f8500819f12942098433080e0dac20882291d0e14ec41b878d0dee137c2ef83390a0a0d1c10b85c305ea0d84186830f019e114470781fb090d033e2e182170bbe0cbc0ee8245019e040c151812288670ccc26284110a0a0dac20984a51ff23ef4243878b066a0bc47048f250cd6172425f441186d6104c25282eb06a226241b08487060a0ce4203835105d638c43bc8e050807281c41b43df85ea1932081c34d02061a121b3c5d507490d6e262849e854b00740398229054a0d6c006811b03061282034c06909fe02f41ec435b8452007415290290615069606b81a4854b0f140b68229845201cc22c8077080d08a6039801d0452006c81484108453006c53841a5812e136421b407382d60f140b5801b02fa129200ec5f700e605d403782f5003901ce26e801d08ca0f7c253854705e23fec1d2401d8a8e00740d28402803b007425380c30865007610b801d04520d6c10b80d300360a9424c869500e50a9600d89cc845317f4253821708ca0f7c4fa878f0f221b84362822906ce034c1528d3c8bfb085c00e446588ca151c1a8864c88cb17f4176846502fe12622fec2eb0bef11940b584a687d30fa41cc45ef83a208320bdc41503ca0cdc5b381d102f517b6047824780ce091a2f5cdd91bbe178c6ad44298852393c34f81a903b1175e08a84251d19031e1a982e906c20c1418386d7086201c406345d58c2e186c58345bb892219e424745b382d60f122d8c4cb003516be0b5833a84f309e4605459182d612aa26cc095013613622a6c54d0b2116b669c8147191916ae07c83a48b530bbc14a45a78b7a045432b891f192d168e0eb81cf1a2916861a1834d07fd16762e185ea8b2f34646c9821d1a7d09de13b8bae821313bc0b5817f1462171450240eb82d605fc5174043877603ac0848042893b125424e45718d22146a29fc5c70aca) (ReplayFast.packedGroup 6 0x7d46eb405d82d60172101c3ff019907fe171812883fb00bc1c341df80a20e9a0e2c4f9073107060fe8a72837b31ac0b38cd6834f05fc0b581a683770dfc6cf41a793e60a0c51b41658a4614a46d041638836050e2298322820b33f460a408f811e1324082800d02fe050c04784c9020a00344c4809f9dc2027a0a1c08f13121324082800d098e050c2748417026303ac0988da88287023c26384c9082e023c2648105001a0ffc04784c9020a00344c484c701d63674098c37f021705ac0a14105811e11ec09a826e811f084c0ef813505ce1a740ef8ce906d61a4c0478135037612c4249849508be115c31a863d0c7611dc269820502c60e4453b86010a2216fc0b18ce90b420414085905504060fc40de8091163a0c0c0e280f502ca3a6c35d408f83be04d408282e719d206ec1b582610926125426a813103821a4c31d8e7f08ae11dc2698391011e080c0d3819083bf07fc1b58fae837706ec1b181de83ff0d8c1dc41bb86d61a3a00dc01b019d06d66bd8d751a2e35da061c34b0186172c6c4878f0f221b84362822f1f7607ba0d2c16b07b9066e230847908a2196a097c8d302da25aa094c01d09c2007409485c713c904a60ff801d02520e944c489b5059e27b479287791c0a3ef44b84129825e2794080801d03fe0b3c4f6812f04da16f430b8129195104be2e3801c8253171c08a410d84820a444c540f1876e0ed468b83b31a99018e1818f7e80bf035c03180b500bd018e19380d7014602c40d28c0c80bf00340be80ce802f03c4755400180be000405a82f506d21a2c7ea80df002a035c03e81d5071e066c0318e55002e305c0868c2e802f05b400b410d8c8a30c2031cdff066a0c348358295021e0dba02fc001039e01f40b680b505ea0da47ea8001071e1a2c06e8015002e315c63a805f054e311a02fc05f1455005e31381b3075604a2000c0b50002005c7ea80d701a2034c06e806318ee05b412d40638002005400b80d701a20374632800100c602d417a807d002e035c068810d0b8e337a086c3b30ca60b1207bcc1b18460ecc610400185ea03dc03e8527016a0da47ea800106a61d5c50f8307047210a411b400185ea03dc03e806b0a4e018c00080b506d21a2c06e801501ae06d40ad8f0101a231642278fd309c204bc0868400836b0bd403180dd002a035c11f80d11b01062e36c832281ef071c031c0b505ea0da434580df002a035c0ec807500fa03dc3ab8a1f03760c1c0c586d91f161dcc359821f00c6066c6178c3307663072031c0dd1d96018c0da418b816a03dc17a81d9002a062c191421f82da0cea0dacc6318f2345c62f418b8eae0bd41b4807d0d1616f470e812881ef02d417a83690d1639cc7d180f7207e0a3c6ff8335021e2f6a07bc2f5002a0c8a05ac30b014606d4111818b043e03d418583531bfe177c15282f5143e0da419085490aba097416a861701ee02d2111c21f0616028c17581b5037205347bd421f843e0c2c00a816d09fe0bd43ab83691e8a02d210fc30b0146090c25141b58946090c0c0418b803a0934116401588c2062c23d81b50146128c2ae824d04860a940c0875705ea15241b4861705aa005405a41b5831611ec05182eb0ad6128c18282430302054c36b419b80a607c400b8ef88317035c23d8412830f0ab40c340bf8aa601440c585230336160c36385d9017e18dc0da41fd82de27da0f0c1e103fa087c10d8cbe83fb30ec10e8c3e83c332f46628225187906ce0f089f908d628cc25c81b314b63f2c13f8a58836711ac51981e113f212e419b8fd1144a18e433281b30abe1c447ea8a0b05de25b450b833b065a0d5415b41b388d628cc0f089f9066e3f445128a59051625b417a8a1f1c76282c18684c51ec20adc3c58a1703660de20f0c14311da07f40f08a5b044629642448a4e844707840a188ed03fa090c2358a3309721a3438882ef0b0a0cec6b941e188d628cc25c89410b1e1a2c19c814311da07f4121822303c629640f08a2483fb11ac51984b914160d4c0fe8a4314b507f62358a33028623b425c81fd14b205f47ea896c83fb16540a188ed049a177c198866508d628cc5058353098a1a9404a817d0f021e0c4b686dd0d5637fc17a81fd02ca285c19d827305450a2e0a1817d11d909fe0a188ed0972250434582fb0b1e3e7c5238a0b012e0dea111c14311da046c7f98a4714160c7452741e19fda293a0a1c1e1142e088c512825d0692119c52c82db14b60f344fc859506520cec3b582d50c721ad437b86a7056209fc7e6814308d1088e2338a5905b6296c1e689f90b2a088c51981e1018e282c2e1824505d20cec2de8d6b06d20a2c6b442db88ce29641e689f9044628cc18f8a0b048a034c12d84b90d1635ba111c1e1142e0b6c1e689f908ce088c52c43cd809e119c1e68a3302f6282c19b8a5b098a078450b8fd1056e28920f0c46714b2119452d847114660cd470082ef1fa21d5c1a08a25141618e47b0878b0f1e382437081e113f20b06262812483c3170c19881dd048a0784160447188ca119c1e64465897211c42328a3288e31a2c0d644658972132c23242238446293a233c4b908d628cc34681ad08ce27e425c846b1466173c1a88a2502f6282c7e58a5b098a0adc50b4467897212143468a3308e2119a242c4b908e2291c2648f3d097111c62388a5b098219e452787810796)) (q (ReplayFast.packedGroup 6 0x1e608d8989017a017c00d811b019e031c03c83c5016b02d47184079817a017c00d811b019e031c0c3807900be006c0d28d890f1605ac7048e3108b102f602f801b0236033c0638187017a12440ee84ab06a20ba47e8830501860f3a05ec123017a1c62091c0bd00be033c08d827d018e048c09384b5095602d4812412780be033c13e83e48247017c067827d001a006c2d9411b877202f602f8079019d02d6720812280f301e40474095877201be02f8077019d01a6038905480bf0c2c03484f5014605b402f811b045a0c241e28095098a01bc4c4856b05d6152418383690c2e41c43c182f90d56060411484cd086210642c681f10be2049a037c16d061608b404a806900be046c1e2830909ea028c05a84b3181a07c462480bd02923b142a4406982fa01a40b6851280d301bc05a83df00de007406b835301a201a40698169189905261788fe709fd04ee0b9825a826b14d4396412d9b9e36941d98dc482330e2c28381c081e3003c08c40c59c3a1b5473f408f818a01dc04780f108f611dc096815703b61f1c1a88135201614dc7bd81b9031504b617581da8233043c165857e81e304d418b8077019e02d41768119026a116c0478269025a03c40688069189103c609d81b90be606440ec853d01e104b6047810f1e01046609a82ed0d39043e0078e56811f043c270814f021e11ec270808f0b7a132c276408f811e043e03b8213023204d420982eb0ad63dec19c82c91c3a043a08cc0c50b7a142c1d4867108261a2400e8e250ba617fa062c0c500ee0522087c4770c76033c05a81bf1e1e3fdc07840c588f604d41e1408f811e3ea2049c0cf008205d43468fb3012601040ba80cf0d1a0ccc006816b11c618e416c8bcf0e5606ca049c04102ea1b8c06740418042010419985d10ef238142c985df0986033c04982b506a623ac41b8fbd02d618d4492800d09c20bac096847b026a3d140198d2e81272d244754041866617443c087670d6e1de43928e050b26130c1e58e130b82136c1ad82071b123e344db85e907f6024c68b804b018a16241d6402191d2137c0b7894b0346248c750878b1c120b847928611128a046448c8021126223a4067816b001a0bc4087847f008210e20d1c119123200844c4893082df008449880cf11d228b41f2411991d204640b7893082330464006816b11d1046606781190b8e251208cc0cf0346248c49e894b065a0bac79787791c0a0d44207826d11d211ec7a28837006618d408c41a391d2068c7b7894a834728b4067417182e223ec0b788dc82e3068c48481710672290406741a38346240c46e822711f20d3c26f84bd04821de470286810c6a090c0db816b026a2312121c0cf1206237411388f9069e137c25e82410ef23814340863502e205ac462847b026a0bac0968658848339844c488f6844f03247de41a38b8e033a0b8c0cf09c20c44189834106a60d4447a88dd11f2137c31c81710d161a04484878b1c123c9448184c708e6101425783c9034624020b8c0cf0e56240c55b835111f218e446e84df0682089c47b824102e1089e46e80cf044e1c441788b96844f23741a988f502ea27243c58e09044e3c94484422791ba0d4c47a89c90f1a1a9c1a888f9019e18cc5168611044e2312120c0cf0c22185c31989088257086c09541998a3e066211fcd450766354a112c6150365062e06780d1016a01a4627412182de11aa021c00f0d3d010619a80cf047e01040c5812104c6010c14a418b898e11f421684230856413a090c121066a3b2414a829b061a099429c83650d1618aa090c48108fe4172020c23f024208941dd8041072e14bc4c4818a844b19ec14d4121931208941dd824102420abc0c54241819e131c2b280ce844b033c11f829b084e08941ca423f819e171c67842398c2a23ca11bcff10b823912112c4e10c5d088e2648126843f03841f8858a830b06146e041f9801e15fa0a9c3e7019504ce2fd85ff003902766d08dcb1a2e36d2014cda5005230a2040cddd04ea35fa028c6991aa100a61ea81f90381003e0e7800e802b0bf48358e010d21003e2bd84f90732075c295800f1afa14b46eb8531000614bc6d0802f18061b1c2ec8d250af215ec6da8051162a005463d8224801f003c2bd84f9073200a201dcd1d1b46012462e40298a62000c0eb852f0a5614b401486d10d92087c6a2402983ae14bc2bd80159a7235146878d4b075e014437e8d510aa2330c2268d5a801f14c400181d70a5e14ac29685790af613e428b8399001e035c7278015042e0344057401583ea08bc36385d9002a345458a8d76802b035c0fa822f0d961d64363875d0bb2005458a8d9b1b7236dc13a80490bc611747bb8c61074a307c1e983f50075005606b8d1d1a52347c69383af04ea17342f18d21188a0e9400a81332111003e28b852d0a5614bc0eb8531000607d411786cb0dd21b1c2ec84f90af60e642bc800f02ea178c72782371b4636dc6938d7f042e02bc1d786fd04f6370c0a98cd6801f145c296852b0a5e075c298800303ea08bc36586e90d621b1c2ec84f90af60e642bc807700e2393c11b80af01c20fc4006800f0446168a007c35904b205140a385e31bfa335c6538da300520f5404e8081001d08de12a85e31b6e2c54693422f843e06648418d74844b085c7838dd4844708746bf421f805e21641b68c031ab2) (ReplayFast.packedGroup 6 0x38740ff815b04270ebc6d9404987a6084c1d9837d1b9a348c0248c6684270f4c6e185071a423194024c0b1009207b42ed41b79b3a367c0ad8e650c8e369a0b1c07d07a6105c0e385fb047602bc2ff8a9f06fe142462e415b83fe0ec41d98d9a829b0ef40328127021a064422a8157017a14440a682f30551053608681270322053422b4155816a057c71a4151824e07e4087873c828707e40878674826b043406c8157017a02d41138065026a043406c8155029a06dc7b4810d1e0104d609a853302c605440ab80b5017a01940a1892f1e69050e09a806502c6055c05a80bd033e3cd209ac151021a056c0ab80b500ca04d405e80d9044e050c1e3821282c704340a8815b02ae02d4032813501b202f42de822702c604ec30682250732084e10981ff0ca2106a113c5f50c1a01f40fc416382ae02f403285bd02a204340ad80b5026a01dc0b1822582860f1a0b1c0bd0b7a05e40b1415182ae02d40328135024e043403b80d9017a06440a882f300fa075c17a870702f204b2111c2890472097a10ac62704bd084e6bc8d75075e35da108cd4b075e3512103c079073107fe6ce8db11a2e36fa00dcfd50035066e0cd801a83f7108400d41f78bc2006a0f8c56d0035077618b801a83b71cd400d41bf859a006a0dcc5d7003506de1a1801a834b3cf400d40e781ce006a0d1c4970035064624e801a8107020c00d418d8b0e006a0c5c6e30035061e167801a83030fbc00d41779f92006a0b9c565003505be28d801a82d3120c00d415d8c66006a0abcfa90035053e4a0801a82931cac00d413b8e22006a099cf1d0035049e270801a824b139c00d412388e6006a08dc47f0035043623d801a820711e400d4101898e006a07fc687003503b6346801a81cb1a2c00d40d989e6006a067c4f10035031e276801a818713ac00d40c189d2006a05ec4cb003502d6264801a8147005409440798e92013c306406f9aba1c9c6e94061842a3f0200ac01b001a132427085651e7a00b403080e1002a0fa40378a3108a202042f6866907920f8403c835f012b31a46e58db507f2010c6ea40819892352c6a983f9014501e600d800d0992159403080e100de1144518801507d2085c05485c70bda0394040897903ea000c0ea80951b6601e46cf408184960c5203cc965137a25e4060838103ea063400181c71a4501be00d806101c200342648565002a0fa405480a709c2177c167806f0e2a393c1158e5f02ba027477d85610eae06a400184511b3e354c6d98b411a4501be1a98ecb04760c1c0e58360802b006c00680610152132479e84e10b8e15942ef806f059e01e40ff80d3047a39343c78767002a08042c7829f073217a46d180739a2e36da00acd570bbe37542ff81d503ae0dbc0018015010207d44bb406f80de28c403984510b8a354c051c0431aad018600680b500c2028a05ac01b0b8e13242b286f107e601c47e040618036003407180b70b8e13842ef82cf00f20184063817b016a0f2429083750a8102d600d84c90de20fcc2a580710455018600d80e30b8e13242b28061060202341118fc10de1028e1e480e3016e0256518857506ea259203cc01b059e276c4b589e11e4a1de47028fbd13ea26c406382e280e714644c5406f8bbe0034054810c80cb171c00d405f82760ad200fc4af084a03b200ecccd199e345c669401b812a017c032801d003e006c80c406580e602f403280b5095501960328094803b01e402f80cf012a031c037816b0876007c00e805f00360f1425982b307b101e603c830f00dd01e600f801d0146091402f80cf00f601e205ec16b00dd01e600f801d00f2017c00d84510d1e359a039c07300dd028e0bb806f803e007402f801b00de1164289809500ca11d471887791c0a384c1ee406585de019203cc05f019e01dc0eb801f00361a3c1b483b880cb007c02f801b1399007e02f80cf014605ac09380a300ca01e42ef82a500be033c03b805f019e05ac199809508da0f747de878b1c120b845d786110b1e1d5c27b801f01b202a4146829c814701e403280bd0bbe0a942628333096612d405182e1175e1844112858f01861e2c35e821109660b8411280c30f1a1a9c3c586bd175e163c3088639012a0cd426284030a260b641ff865b0eae04941778e010ad2036418681330532160407a8d4103ee118a051c0790966046c3bc40658bbe01e41528333012a019425981fb095501962ef8079054a025414b806501fe028c2208ffb092103fe02f80cf001a09f406c40658bbe01e41528095052e048c07a814900ca3fec23640658bbe01e41528095052e048c07a81491c621de47028101017a017c067801b1f7a133c25b80ff020601940c341498bbe01e41528095052e02f402f801b091e11d42688fbd0f1638241708611057a14da091c34f0bbe0a9402f80cf024601dc23a4123898a0ccc02f80cf0c2e38c43bf87830f0a1ad4355846302461c0412e807708d9048e17f828081ff102423b80ff077e0e3430340bd87a601e404a80bd0ef2381409180a3001a05ac06184b2824701e405e87810d6e1de47028122824f01dc006412387a6177c15284c500de003406c816b013616642598ea1091a0f6a05ec3d3012a177c1528e3105c23c9433c8611017a03642dd8435066a0bc47cd411b9c0a030e75883d8817b177c1528e31012a028c00682c10b21)))) (q (q (ReplayFast.packedGroup 6 0x75c08787150bd602c42f1906d1a7102c66bf86451bb9014e2ef8103029e013c086801500a6075c0e7810f0e2a07e41d48181060a0c0c08a82c70b5a10f42f180b11929014e08180670bfe037c2f381c300a5037e2ff8103029e043403880151b3e354c06381d103960bdc0018d2305422d2c36385d90b3606bc6d9852518cd031e6bd8087028a3b7c66940b1872616ac1258406813723340a788da8117024c4794083801a0514641405180a6354a024c4ef014500be017812700ca0122017c0d90116026c017808301c2039c0008507057202c40c2871500a102c61d5809a8107022c0418c648137022c04d8083005e35446328dbf01c2149406c80e71b8600042f285070571020e0458083035602dc0178d9d1aa2086c06380b10a0615642aa85571b6208ec6e18dc707f22a6c0288dc91b8207540eb80031af219148498dc503da19c47f140b18162031e041808b1b3a00bc04d8399035602dc0b186d10d9235442b18c5b03a2000c5a580c71b8202d403c408b805e01dc04540b1805e07e2041c083016234741d983af1a460ef468f40b1839e387404d40838c9e026c01780df1a4100be058808301b217d40ed8077001a0ffc01740b18162031e09380c68163036404d8059016a00041e0402f8106076c06c80ed0bbe17cc1de802f03aa02c2017c1d501c203dc0c280d7039e312c001851d005e367206fc55b03f10266202815081170ffc05140738342185408540098ab207e2003c0eb09de164c0d04001805a163c00080c1000e0024012815b088d0026004800716ae0002004c0070002030401680090b1e00940394075800601d46cf8c2304a2354a043cca3028e35ea03acd231aa608746e64073947a111a003c007026a0032003c073000e03fc2fa80ed0002049406080750246021c0bf815901162b8c30a80430a663da40f4408b80ea001c07680ff000203042fa807302fe0564043812308c2163c085861500360dfc3bf8731083e03d404240878b1e0094016815b0889021600e813f00ff06446514075800e03b41a64073800e03b4000904502f2046c05640638006014c03182590dce1b2467988591835018e02980750bca01ca029cd4b1a2e3512021cdcf07da36e2003c007010a19bc096808b008600040298f8f20ce01fc68b8d4b00c6307a03fcc1b1a8a018e06f843680af36ec6e88d171b4d010e0298af503f2075430680850ce62ca40f340078002001c086800c800f022c003804303f23f7c30680e50312335c0eb81451afd001e09e80010116026403f8057000e018a02fcd1f1a2e3472009cd9f1b66354c691909318cd001e00980071fde02b4088842f050d015e096808b027a026403f80570cde05040e8805f00c7021c2dc405f800e018c02f80d31b6e373468b8da2813304f4045812d0cde00cc0188141039602b45fe80e506ba05d41d185b91cb2114402f8dcc8117000409280c1005a056c3348123021a1694000810d001a048c0608125005a056c33481790116038c08480e5013216e2084c10b01d60dfc64d813f1999022e00080c1024a00b40ad8669048e055c096800102f20384086800d024608240608125005a056c334858f004a12bc03c80090586022c78a810901ca16e414e83370e520f5c1ae81408213003408580eb02120dfc6d1415b86be10cc51e40a5814a0e22096c20700b200040868e7f0c1a021e07280ac80eb368c2f28d44806b0d9c2d58ca88003000407680e50c1a0e6400080ed01ca18340fc803480030004043800100ca082401a8135033e19bc02c8e6500e900d6337809a8003067c33785f501fe17c4000809b00b2019403f8e9d0aee00d41cc8e1d15ba40fc0ad812d053a09ec5fe891e833f19bc03b800d00ca042c0a680ea80c7018c594414182820b4c0c8cc9f1a2e326a0bcc0710e2d058e6df8d5118ca1c7c690415b96520c0c72c407580fe04b403a800d07fe371c3208dbe82af17d403c81f8829b0dfc1388d9c823303b472b4113824e0404205409b813607fa07bc2111aa102b60898e6e8157078c1a88e02812f04340ee408783220542035c00100fa019420b80b502ad01260bb8416803712f43334001800201f4024801b021a049c06380bd00ca01dc0a685bd042a05e46d64049821a012417a8d751b3a194c6cf4049821a049c063807d017a020c09a81db00ca01d403b8215015a012428382232022021c055812d0a1e16f2000c097021a01f4041813503b60194047807700d60004056801b821a064400d81508003020c0ed80211b7e02b4000823e812f043403e8083026a076c032808f00ee15a40ad806b015a0bd404b40b1841e0462055c0ab016202240ed409b82b6084c6cf40979e021abc62d406b80ee012403e837f07a6105c09a810d00d602c448182bb0136075407b406b80ee01f40478927026a04340b181d103aa067c48d82d51af60ecc6bc404980fa0f4c20b8077026a01240ea806b06fe025c0b1c20f2022021c106833704bd025e03e813500ee0f4c20b804903aa075c035837f011e02c404b82bb020a3034536800105ae29d2035c3d300d6025c60d406b9a8a021406e8c5c809301f41e9841700d6043402481630386056a0b1c10d00fa0f4c20b804900d636fc6cf83af038636ca024c07d07a6105c09a810d0092021404b80f6809301f41e9841700ee058c00181b70092) (q (ReplayFast.packedGroup 6 0x5940ce86c70d9a176438681fd01c200ea00fc02d014202d4093858f07c60094257840d048d004e035800501460054017812300e2004c74b807f01f6042a00ec08901c5004e00a806b000a028c017801d028a06d404280710246049c08a906905de117c31a84ef03361db47028e3f1461001600a8127005e1184035800500a2048c03e806701fe03b400f80e1004e004c63080290c5200c4019845f003a18d40b3896512da25cc1ac8572806701f4076802f003e00a40358071014200c4009844d0caa36ec31c848b135500c60178005002a01f400f80e1005203b407f8067032a009c0608dfb0c5202742fd812300a2177c09380d700e6042c021903f0bba085c01880e900ee01fc0da80fd03a2147400140318b7a117c0838fd280530054002801f01c201f4016802f0182019c091812700d600340148669048e1d540af8039026900a6002801f00fa019c01380368027001400a807d00ce007c01380130139009e016802f0182049c00083e30195004e0138d17002a001400f80e1012e01442ef80d7002606d41ac80291a46071c84780028053012c2a9871280270054002801f01c201440e881cb000607d40094027802a001400f80e1012e01f402885df01ae367c2a2813d0006009c2f8809d03ea00a41ac81b5039634740958b20805300540028051003e038404b802f00fa177c09e8003013a07d428f80ff0246035c3a9825900be1b9c0e586c9033201b411740279b460fe406f401f800a005403e80510bbe035c00f85f101be009c0e881c7036a0d64014839f074200cc68b805f0062368a019c0d71b9a415c6914029805e001400a807d00a2009c0e881b506b2071c00f85f10bbe035c6db8d1f20ae08740268257003a1b9422685d90362015a013c003002a001403e801f000204b41fb80ed00a201ac01381f3062a25e2013c197002a001403e801f01be17c402880d7025a07cc0bf80631b3e37342e58250803f0054002806701b600bc03e80e3005a03040388123024e01ac2fd83f10b16003422384af20d20212002c07d01da03fc2fa802f0ad20054230806b0246073c0eb81d5003e009c07183f1041e00cc1f580b7001a07040a28147208601cc1ac802914ea27cc288837f000a02ec6d38da11a3a02fc6cd4027803e075c0e7802f024601f407685f50be615a42ef846101ae0244070823b014a02bc06f809501020d640fa851d151e298c0158005040a2a2a00fc1d50005005600a802f197601c40df4015805e0054093802d00e212a4030818f081a02841234015805e00b4796812702de01c407b80b500d201ac0aa8221020a337c00f846f09fa00542ef833f01da17ec08985bf042e01241f980e3095a02dc118811b0bf208d40ec808704ce391c22f811d004e01cc03580bb036618544b9402781ae009c6ac8035000501261f08f6d02a60c4418c8f5a806b16dc614402781ae35946838ded1866009c28e401580d200b409380f700e200bc7968221020a337c00f803500d6028c27d84f9009200540c9807308a2373a024c069005a049c07b8071005e3cb4110810519be007c01a806b009100d627d84f900d6049c0aa81870ba617fc01a845f0db2262418d8246806b01ac05180551d2e1954077838300690416091802e81ef00bc09181c5003d01a6017812300d100ce1f88032814b037c6bb80a51afd02f62d78cd9027e32a203ec0d900f601f40ab8da880fb01642258dbd1a2e374c0ac8dbd1a2e374c0ea80031aba035c03e8c2b01c231bc0e7835900961d8469581270aa6424c5a0816f0df207b46ed85df15e901f602c806b029205840a08caa80b301f407b80bd01b2055c66d813f028a36140eb810500b23e3c655410580fa02140a48104817b01ac0ab8149024e05bc006813100d60524093816f001a069405e8369035a16142d78de082b3075c6c24157824e05240b78416828301c474b412f816a024e049892c81d704bc2e080ea825f17040974007834e013c003413d83a2071c0da873b00bd04b60968c1e826b111c042412d9846345c60d41258b363d1c0ef411b84662f9a089c41106e63ada088ccc319a6179466b410986660c940ac41059fde15da04bcc6718ba345c630407d80fa025a075c17d1d15037e084810501be0444084810500d603ac168813b146103ae075811302d62952089c0fb0c2a36146f08f671955044607580bd034904260758148820b01ac07580f7801a02d40d240eb81da039e0358a3081bf05ac0d940c7882e02e609181128067083c13c803280530fc40148002814b0fe462a4087850a0452014c0291bad020e0068147010501de0a3807e808b0cdc03d81d503ae3bac00083688023004402280e101a10116022817b06a600440f28ed90aaa003c05c82491d7e40bc76e841503a609ac2a78e5080230cdc0088e6703ca073410581c90e160dda008c33701a20354180801103aa0292037c1e100a705ac50740378ace17ea019c105038100c610e86f8803f01c435940158bbe040c00a801f0062075c08781f91afa37641d4850c8063027415f85fe802b005400fc32b0bfe040c01b86b30bbe393a00ac10300a616f406f802d00ee040c07385e700de030409285ff002a021c00f80310066419a00fc10303a2000c0fa8bd3057e072c00980e1043e007c8334087810e00cc06340e78bfe0afc02840df8bbe) (ReplayFast.packedGroup 6 0x5c05c801f8082255200bc003000e0014000801300d600340108175081e005c02d8451029a007600283d1007a006200bc003000a00841bf806b001a09c40638daa8027000c0098005002e027c0064017800e049c00b40138026049c0038357002f04340c640138432001609381770006043400283570159002e0938176800b02d40b98003000a002c04780ac8017001c00181750016040c01684510026039400b801b800e040c17480f10246262400cc00300d6195c00c4017824e048c08181370272113422181550046000c072806b0e52006c32b80170031006e00382e906a20cd4130814b007e0d1c0f5860303b50066001806b123e16f408a8cae802f000c00380e500d61c541b78989008e247c08a82b51969004e00180070246040c035836300b2113408a8657196207e42ad80108017049c05a80c3000e000c0ba806b01ca002c46d88c3098a234c709878b1c1239844c488c88017001c00180e502ea07dc22883ff1312002c174800300d6361c00985a68017000c16e816b11c100160018005001624840038003121605d447289c90f221b1449981ef023e01ac466400b8006001c0ba806b03ee0ad4069800b08a200640038151002e050a00cc00301a2378c1018c768017001c093800300d607dc06880d3056a048c0c38c6b019a045c00581bd11d6238c2be81b28017000c0058b56800b00140358007000607940ba80ad01d610540fd833703ee114400a82770b1e17ba00ac00311e605ac46d4005800e000c0ba806b015a03ac0b881f7000a27d43c7876708a217a42c7859502d6026a002c007000605d446188eb11c60acc1ff84db06920b6431c88f3000a26b2009c0070131004617480aa801f003c08c4007800e01ac00a8013000e0044035801903e20c9a00cc17d135500560c58ee08027060c003c0030022004c003892100d605fc4654007824e000c0088013000e03b409780ce8027000c035818b015900460938003002203b409d8007019e04042c2806b02d2126c17781a303720d14093806b002203b406780b5064d004600981830021004e093800300220b5c003806b0026003446d817708c218e42b9812311a9004e0bf801180060a84003806b0022233416f833d00ca0cbc49a86150c72272a008c00700d605f44e18065137a032475880de800f049c09940058c220572001c07b00fa00b401780c100ce01c40018127073210fc56f84af000a091c046801c800b00bc03e80030732140c091802d0182049c00c8371000a013c1028691015205ec1804005805e01f4060802d0006049c1cc850306e2006427c843f0246019c0e18e1d08963a14038806b000a07640d4844901e603d4149800701da061c3ab80a31fc203542ff801100a6165c0b581b30c2a2982008c06b0146019c00181c31c3a00bc225814500dd001e0018067005e112c06281c31d0a01ac00380a300222b240a28110802301ac00380a30006019c74281c3070a13ba003c02f00fa000c1cc807100ce3a1401680c1024e2b7c21f84af0386035c2fd833f01be0f8c07180b7000e0cf40848028800f049c017833f0212019c001844b018a037c093833f0052019c00181c31d0a17ec2c780df005e01f40608127005a01c41cc8adf087e12bc1e48123073a11845d787790efe3814398801f00250016017807d018200b400181270732140c1b8801900ce01c456f843f095e112c035800505de112417280f304a603d4003858f07c6038c05b8011067e037c08480270052006c03e802d005e0304093806700e2000c1cc8adf087e12bc1e48123073a01ac4de84db0029006e03e802d005e0304093806700e2000c1cc8adf087e12bc1e48123073a1184039810b004a006a014c02700fa00b401780c1024e019c038800307322b7c21f84af0792048c1ce84db002a0482013c0d7067a01ac0d082aa804b1dfc398801f897a185420e80159e5e1de439283fc80273ac45634011805e01f4060802d0006049c1cc850306e2019c0388adf087e12bc00282ef00d6112c00c844901e60b94129800707c6074403580a30006019c0e18e1d1d0a005406b84ef08a205fc03a400780ce000c03e83c105fa1a42002c02f00fa000c09383990246112c035831b0752045417b80ed030e02f405140038026001400881f9000601e40a7871500d6028c51884ef000e28d2008c01303ae00bc002801303f2000c03c850300d6028c093802d00220da457d80c1008a007c071839b095e111c206805d1afa048c2d28082803f000c0098011008a00bc1b480c115f600b400281f900f201ac05180e100ba02cc6be8089028a111c66a4011800a1a4403e4003800a004c0fc8503001e0054093800307e2038c0b780110d220014009801500060fc401281270e2a075c00f816f021e19c42e080b11bbd009609380050026003c0fc8503002a000c1f880e301ce00460c380110b69007e00980050006049c0b780e3002a0fc40fc806b0146007c10080e509dd007e02780110d21000e0128003000a004c050801f004e00b405380b503f2156c00a812700ce03841238adf081a12bc1f1802901d2327c64d8c8b194a2d0461c4029800a004c087812708bd009e009800500d6028c0eb82471a7216b40a280e9198500960ea8012803f004c0ea83d3002600140fc855b0e2a01ac0518015000600ac07d80f9003e))) (q (q (ReplayFast.packedGroup 3 0x5400180070026001402081748003036408181270026061c0038003002e048c0028013004205d422880110002002400c800f03f20f4438a855b00360dfc00f401b8006001c0ba8da31b4e366c68e85c10c72049200cc00700060014009802102ea372c2c9805b12aa00740dd4009800e000c00b817508a20014009806b001a112c004801b19a6022c08f80928023005c0918059089a001c001817508a2004c002806b001a00640fc855b0022024c16c863903ae366200cc003002600146f980190c7226240494017824e000c003800500d600340ba801701860ffc24a815108a237a200bc0070006004c002806b02ea) (ReplayFast.packedGroup 2 0x3c6334005802a004c1a9806b0032355c73b801112b9000600a801312d60064002800112bd002e00a806b00160032003c0070e2900660038128802f001c093818c8007000c30f40019e06000200ac17d0001004e0b6800080230934000400f81ba0002004c24f0001001600380d28003004c00080e500d6)) (q (ReplayFast.packedGroup 1 0x54086801908a2000400a8013003225944b58009046d000603580010016040c001400180260054035896b00321704005810308a2000400280071aa6) (ReplayFast.packedGroup 0 0x1604340008015001900060fb8001002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25095 : (runProg 6 (evenMask 217) (s25095,get4 s25095 0) p25095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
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
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25095 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4198 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1120,(R Z5222 u79 79),Z1120,Z1120⟩,⟨Z2003,Z6948,Z2003,Z2003⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z194,Z4519,Z194,Z194⟩,⟨Z1332,Z5499,Z1332,Z1332⟩,⟨Z2286,(R Z7171 u64 64),Z2286,Z2286⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z478 14),(R Z4805 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5812,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2510 113),(R (R Z7544 u40 40) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3596⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4959,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1727,(R (R (R Z6462 u40 40) u88 88) u104 104),Z1727,Z1727⟩,⟨Z2681,(R (R Z7709 u40 40) u104 104),Z2681,Z2681⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4224 u79 79) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1160,(R Z5249 u79 79),Z1160,Z1160⟩,⟨Z2162,(R (R Z7009 u40 40) u104 104),Z2162,Z2162⟩,Z2982⟩,⟨⟨Z277,Z4614,Z277,Z277⟩,⟨Z1360,Z5577,Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R (R Z7265 u40 40) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3325⟩,⟨⟨Z524,Z4838,Z524,Z524⟩,⟨Z1500,(R Z6122 u88 88),Z1500,Z1500⟩,⟨(R u49 Z2528 49),(R (R Z7605 u40 40) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3675⟩,⟨⟨(R u84 Z921 84),(R Z4983 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1772,Z6524,Z1772,Z1772⟩,⟨Z2770,(R (R Z7743 u40 40) u104 104),Z2770,Z2770⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4332,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1203,(R Z5272 u79 79),Z1203,Z1203⟩,⟨(R u107 Z2218 107),(R (R Z7087 u40 40) u104 104),(R u107 Z2218 107),(R u107 Z2218 107)⟩,(R u60 Z3054 60)⟩,⟨⟨Z315,Z4716,Z315,Z315⟩,⟨Z1400,Z5643,Z1400,Z1400⟩,⟨(R u45 Z2337 45),(R Z7332 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3458⟩,⟨⟨Z568,Z4864,Z568,Z568⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u49 Z2576 49),(R Z7641 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3759⟩,⟨⟨Z980,Z5008,Z980,Z980⟩,⟨(R u68 Z1859 68),Z6574,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u63 Z2795 63),(R (R Z7798 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4402,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z5308 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R (R Z7137 u40 40) u104 104),Z2242,Z2242⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u68 Z380 68),(R Z4771 u79 79),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R Z1434 u20 20),Z5715,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7501 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3540⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4924 u79 79),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6392,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),(R Z7668 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3825⟩,⟨⟨(R u29 Z1051 29),(R Z5034 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1957,(R (R Z6622 u40 40) u104 104),Z1957,Z1957⟩,⟨Z2841,(R (R (R Z7816 u40 40) u64 64) u104 104),Z2841,Z2841⟩,(R Z4092 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4203 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1140,(R (R Z5227 u79 79) u103 103),Z1140,Z1140⟩,⟨(R u109 Z2116 109),(R (R Z6963 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z227 65),Z4539,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1344,Z5532,Z1344,Z1344⟩,⟨(R u45 Z2299 45),Z7212,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3305⟩,⟨⟨Z495,Z4811,Z495,Z495⟩,⟨(R u93 Z1487 93),Z5864,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),Z7558,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3632⟩,⟨⟨(R u16 Z794 16),Z4967,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1749,(R Z6478 u88 88),Z1749,Z1749⟩,⟨(R u113 Z2714 113),Z7715,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4236 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,(R Z5254 u79 79),Z1171,Z1171⟩,⟨Z2175,(R (R Z7013 u40 40) u104 104),Z2175,Z2175⟩,Z2992⟩,⟨⟨Z289,(R Z4634 u103 103),Z289,Z289⟩,⟨Z1370,Z5594,Z1370,Z1370⟩,⟨(R u109 Z2324 109),(R (R Z7269 u40 40) u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335⟩,⟨⟨(R Z536 u43 43),Z4844,(R Z536 u43 43),(R Z536 u43 43)⟩,⟨(R u29 Z1505 29),Z6156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),(R (R Z7609 u40 40) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3684⟩,⟨⟨Z934,Z4989,Z934,Z934⟩,⟨(R u107 Z1799 107),Z6536,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2776,(R (R (R Z7747 u40 40) u64 64) u104 104),Z2776,Z2776⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1211,(R Z5280 u79 79),Z1211,Z1211⟩,⟨(R u107 Z2223 107),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u60 Z3061 60)⟩,⟨⟨Z332,Z4738,Z332,Z332⟩,⟨Z1409,Z5659,Z1409,Z1409⟩,⟨(R u109 Z2357 109),(R (R Z7345 u40 40) u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3489⟩,⟨⟨(R u16 Z578 16),Z4872,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6256,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2586 49),(R Z7646 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩,⟨⟨(R u84 Z1019 84),Z5014,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1871,Z6588,Z1871,Z1871⟩,⟨(R u63 Z2804 63),(R (R (R Z7802 u40 40) u64 64) u104 104),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4062⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4436,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u93 Z1293 93),Z5436,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2257,(R (R Z7147 u40 40) u104 104),Z2257,Z2257⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4775 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1444 84),(R Z5728 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2473,(R (R Z7514 u40 40) u104 104),Z2473,Z2473⟩,Z3547⟩,⟨⟨(R Z750 u13 13),(R Z4928 u79 79),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6412,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2628,(R Z7679 u88 88),Z2628,Z2628⟩,Z3830⟩,⟨⟨(R u93 Z1082 93),Z5047,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,Z6632,Z1969,Z1969⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7822 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4210 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1145 u88 88),(R Z5233 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2145,(R Z6979 u88 88),Z2145,Z2145⟩,Z2946⟩,⟨⟨Z247,Z4575,Z247,Z247⟩,⟨Z1349,Z5537,Z1349,Z1349⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z7236 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,(R (R Z3312 u124 124) u127 127)⟩,⟨⟨(R Z506 u78 78),Z4821,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1491 93),Z6052,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2518 113),(R Z7571 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3644⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4972,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1757,(R Z6488 u88 88),Z1757,Z1757⟩,⟨Z2737,Z7724,Z2737,Z2737⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4247 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1190,(R (R Z5260 u79 79) u103 103),Z1190,Z1190⟩,⟨Z2182,Z7020,Z2182,Z2182⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z297 u78 78),(R Z4644 u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1383,Z5606,Z1383,Z1383⟩,⟨Z2329,(R Z7282 u64 64),Z2329,Z2329⟩,Z3375⟩,⟨⟨Z546,Z4850,Z546,Z546⟩,⟨(R u29 Z1509 29),Z6184,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),Z7628,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3710⟩,⟨⟨(R Z958 u20 20),(R Z4994 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1821,Z6546,Z1821,Z1821⟩,⟨Z2780,(R (R Z7769 u40 40) u104 104),Z2780,Z2780⟩,Z4016⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1222 u20 20),(R (R Z5287 u79 79) u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u107 Z2234 107),(R Z7116 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u60 Z3068 60)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4742,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1413,Z5676,Z1413,Z1413⟩,⟨(R u109 Z2363 109),(R (R Z7370 u40 40) u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3500⟩,⟨⟨(R u68 Z599 68),Z4884,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1580 93),Z6272,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7660 u40 40) u88 88) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3795⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R Z5021 u103 103),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R Z1920 u103 103),(R (R Z6604 u40 40) u104 104),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2820,(R (R Z7806 u40 40) u104 104),Z2820,Z2820⟩,Z4074⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4454,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1316,Z5454,Z1316,Z1316⟩,⟨(R u60 Z2262 60),Z7152,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3195⟩,⟨⟨(R u65 Z447 65),(R Z4780 u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1451,Z5769,Z1451,Z1451⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7523 u40 40) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3570⟩,⟨⟨(R u16 (R u14 Z781 14) 16),(R Z4933 u79 79),(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6428,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2651 u20 20),(R Z7685 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3861⟩,⟨⟨Z1101,(R Z5210 u79 79),Z1101,Z1101⟩,⟨(R Z1973 u104 104),Z6664,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2868,(R Z7841 u64 64),Z2868,Z2868⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4214 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,(R Z5242 u79 79),Z1149,Z1149⟩,⟨Z2157,Z6987,Z2157,Z2157⟩,(R u60 Z2961 60)⟩,⟨⟨Z263,(R Z4592 u103 103),Z263,Z263⟩,⟨Z1356,(R Z5561 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2316 109),Z7246,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3317⟩,⟨⟨(R Z510 u78 78),Z4829,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1496 93),Z6084,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z7585,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩,⟨⟨(R Z905 u20 20),Z4979,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1762,(R (R Z6504 u40 40) u104 104),Z1762,Z1762⟩,⟨Z2754,(R Z7732 u64 64),Z2754,Z2754⟩,(R Z3982 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z5266 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2186,(R (R Z7045 u40 40) u104 104),Z2186,Z2186⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z308,Z4667,Z308,Z308⟩,⟨Z1391,Z5620,Z1391,Z1391⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7291 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3427⟩,⟨⟨(R u107 Z558 107),Z4855,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1530 93),Z6196,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3738⟩,⟨⟨(R u84 Z967 84),Z5003,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u68 Z1848 68),Z6564,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2784,(R (R Z7773 u40 40) u104 104),Z2784,Z2784⟩,Z4032⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4378,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1227 u20 20),(R Z5294 u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u107 Z2238 107),Z7122,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u16 Z355 16),Z4747,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u60 Z1423 60),Z5708,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7374 u40 40) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3506⟩,⟨⟨(R u68 Z611 68),Z4896,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u16 Z1623 16),(R (R Z6372 u40 40) u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2604 113),(R (R (R Z7664 u40 40) u88 88) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3813⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5027,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z6612 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7810 u40 40) u104 104),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4087⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4494,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1327,Z5468,Z1327,Z1327⟩,⟨(R u107 Z2273 107),Z7160,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3208⟩,⟨⟨(R u14 Z471 14),Z4801,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u29 Z1470 29),Z5781,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R Z7540 u40 40) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩,⟨⟨(R u16 Z785 16),Z4955,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6444,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u84 Z2667 84),(R (R Z7705 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3873⟩,⟨⟨Z1114,(R Z5215 u79 79),Z1114,Z1114⟩,⟨Z1996,Z6704,Z1996,Z1996⟩,⟨(R Z2888 u88 88),(R Z7852 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4199 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1121,(R Z5223 u79 79),Z1121,Z1121⟩,⟨Z2083,(R (R Z6951 u40 40) u104 104),Z2083,Z2083⟩,Z2893⟩,⟨⟨(R u1 Z195 1),(R Z4523 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1335,Z5516,Z1335,Z1335⟩,⟨(R Z2294 u124 124),(R (R Z7180 u40 40) u104 104),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z483,Z4806,Z483,Z483⟩,⟨(R u93 Z1484 93),(R Z5828 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7545 u40 40) u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4961,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1735,(R (R (R Z6464 u40 40) u88 88) u104 104),Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R (R Z7710 u40 40) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4227 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1161,(R (R Z5250 u79 79) u103 103),Z1161,Z1161⟩,⟨Z2164,(R (R Z7010 u40 40) u104 104),Z2164,Z2164⟩,Z2989⟩,⟨⟨Z283,Z4615,Z283,Z283⟩,⟨Z1362,Z5579,Z1362,Z1362⟩,⟨(R u109 Z2321 109),(R (R Z7266 u40 40) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327⟩,⟨⟨Z529,Z4840,Z529,Z529⟩,⟨(R u29 Z1502 29),(R (R Z6138 u40 40) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),(R (R Z7606 u40 40) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3677⟩,⟨⟨(R u84 Z922 84),Z4984,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1788,Z6528,Z1788,Z1788⟩,⟨Z2772,(R (R Z7744 u40 40) u104 104),Z2772,Z2772⟩,Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4334,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1204,(R Z5273 u79 79),Z1204,Z1204⟩,⟨(R u107 Z2219 107),(R Z7095 u88 88),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u60 Z3055 60)⟩,⟨⟨Z320,(R Z4734 u79 79),Z320,Z320⟩,⟨Z1406,Z5645,Z1406,Z1406⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3460⟩,⟨⟨Z569,Z4866,Z569,Z569⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6238,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2577 49),(R Z7643 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3762⟩,⟨⟨Z988,Z5010,Z988,Z988⟩,⟨(R u68 Z1860 68),Z6576,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u63 Z2796 63),(R (R Z7799 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4406,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z5420,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2253,Z7142,Z2253,Z2253⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4772 u79 79),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1440,Z5718,Z1440,Z1440⟩,⟨Z2435,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2435,Z2435⟩,Z3543⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R Z4925 u79 79),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R Z1654 u88 88),(R Z6402 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2615 113),(R Z7669 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3826⟩,⟨⟨(R u29 Z1056 29),Z5037,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1960,(R (R Z6624 u40 40) u104 104),Z1960,Z1960⟩,⟨Z2844,Z7819,Z2844,Z2844⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4206 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1142 u88 88),(R Z5228 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2121 107) 109),(R Z6971 u88 88),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z232 65),Z4547,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1345,Z5533,Z1345,Z1345⟩,⟨(R u45 Z2302 45),(R (R Z7219 u40 40) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3306⟩,⟨⟨Z499,Z4815,Z499,Z499⟩,⟨(R u93 Z1488 93),Z6030,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R Z7565 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3633⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4968,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1753,(R Z6482 u88 88),Z1753,Z1753⟩,⟨(R u113 Z2719 113),Z7716,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4238 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1172,(R Z5256 u79 79),Z1172,Z1172⟩,⟨Z2176,(R (R (R Z7015 u40 40) u64 64) u104 104),Z2176,Z2176⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z294 u78 78),(R Z4635 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1374,Z5598,Z1374,Z1374⟩,⟨(R u109 Z2325 109),(R (R (R Z7271 u40 40) u64 64) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨(R Z538 u43 43),Z4845,(R Z538 u43 43),(R Z538 u43 43)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z6158,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7611 u40 40) u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3688⟩,⟨⟨Z936,Z4991,Z936,Z936⟩,⟨(R Z1814 u103 103),(R (R Z6538 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2777,Z7749,Z2777,Z2777⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,(R Z5281 u79 79),Z1216,Z1216⟩,⟨(R u107 Z2224 107),(R Z7111 u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z347 u79 79),Z4739,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1410,Z5667,Z1410,Z1410⟩,⟨(R u109 Z2358 109),Z7347,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3491⟩,⟨⟨(R u16 Z584 16),Z4874,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1567 29),Z6260,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7652 u40 40) u88 88) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3774⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z5016,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R u45 Z1873 45),Z6592,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2807 63),(R (R Z7803 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4064⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R Z4438 u103 103),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1304,Z5438,Z1304,Z1304⟩,⟨(R u60 Z2258 60),(R (R Z7148 u40 40) u104 104),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4776 u79 79) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1445,Z5736,Z1445,Z1445⟩,⟨(R Z2482 u104 104),Z7517,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3563⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R Z4929 u79 79) u103 103),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6416,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u60 Z2639 60),(R Z7682 u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3854⟩,⟨⟨Z1091,Z5049,Z1091,Z1091⟩,⟨Z1970,Z6648,Z1970,Z1970⟩,⟨(R (R Z2864 u40 40) u64 64),Z7830,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4211 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1146,(R Z5235 u79 79),Z1146,Z1146⟩,⟨Z2150,(R Z6980 u88 88),Z2150,Z2150⟩,(R u60 Z2950 60)⟩,⟨⟨(R u14 Z256 14),Z4576,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1353,Z5538,Z1353,Z1353⟩,⟨(R u109 Z2313 109),Z7243,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z507 u78 78),Z4822,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1492 93),(R Z6054 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2519 113),(R Z7576 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3645⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4974,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,Z6496,Z1759,Z1759⟩,⟨Z2748,Z7727,Z2748,Z2748⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4248 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1193,(R Z5261 u79 79),Z1193,Z1193⟩,⟨Z2183,Z7024,Z2183,Z2183⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z298 u78 78),Z4659,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1384,Z5608,Z1384,Z1384⟩,⟨(R u45 Z2330 45),Z7284,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3385⟩,⟨⟨(R u107 Z547 107),(R Z4851 u103 103),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z6186 u88 88),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2553 113),Z7630,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩,⟨⟨(R Z959 u20 20),Z4997,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1826,Z6548,Z1826,Z1826⟩,⟨Z2781,(R (R Z7770 u40 40) u104 104),Z2781,Z2781⟩,Z4024⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4364,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1223 u20 20),(R (R Z5288 u79 79) u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u107 Z2235 107),Z7118,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u60 Z3072 60)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4743 u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1416,(R Z5682 u103 103),Z1416,Z1416⟩,⟨(R Z2381 u78 78),(R (R Z7371 u40 40) u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3501⟩,⟨⟨(R u68 Z600 68),Z4885,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1581 93),Z6284,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R (R (R Z7661 u40 40) u88 88) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3799⟩,⟨⟨(R u84 Z1030 84),Z5022,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1924,(R (R Z6606 u40 40) u104 104),Z1924,Z1924⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R (R Z7807 u40 40) u64 64) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4078⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4462,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1321,Z5455,Z1321,Z1321⟩,⟨(R u107 Z2269 107),Z7154,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3199⟩,⟨⟨Z455,(R Z4782 u79 79),Z455,Z455⟩,⟨(R u84 Z1453 84),Z5770,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7531 u40 40) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3572⟩,⟨⟨(R u16 Z782 16),(R Z4935 u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6434,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2660,(R (R Z7686 u64 64) u88 88),Z2660,Z2660⟩,Z3864⟩,⟨⟨Z1107,(R Z5211 u79 79),Z1107,Z1107⟩,⟨(R Z1974 u104 104),Z6668,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,(R Z7842 u64 64),Z2871,Z2871⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4215 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1154,(R Z5243 u79 79),Z1154,Z1154⟩,⟨Z2158,(R (R Z6993 u40 40) u104 104),Z2158,Z2158⟩,(R u60 Z2962 60)⟩,⟨⟨(R u14 Z267 14),Z4595,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1357,(R Z5562 u103 103),Z1357,Z1357⟩,⟨(R u109 Z2317 109),(R (R Z7249 u40 40) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3318⟩,⟨⟨(R Z511 u78 78),Z4831,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1497 93),Z6092,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z7586,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3653⟩,⟨⟨(R Z906 u20 20),Z4980,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1763,Z6508,Z1763,Z1763⟩,⟨Z2757,(R (R Z7733 u40 40) u104 104),Z2757,Z2757⟩,(R Z3983 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R Z5268 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,Z7055,Z2187,Z2187⟩,(R u107 Z3041 107)⟩,⟨⟨Z309,Z4702,Z309,Z309⟩,⟨Z1394,(R Z5627 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R (R Z7312 u40 40) u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3451⟩,⟨⟨(R Z559 u79 79),Z4857,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1531 93),Z6200,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),(R Z7638 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3739⟩,⟨⟨(R u84 Z969 84),(R Z5004 u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u68 Z1853 68),(R Z6568 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2785,(R (R Z7774 u40 40) u104 104),Z2785,Z2785⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4380,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5296 u79 79),Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z7126,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z356,Z4749,Z356,Z356⟩,⟨(R u60 Z1426 60),(R Z5709 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R (R Z7376 u40 40) u64 64) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3528⟩,⟨⟨(R Z614 u80 80),Z4899,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1628 u64 64),Z6378,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2605 113),(R (R (R Z7665 u40 40) u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3816⟩,⟨⟨Z1042,(R Z5029 u103 103),Z1042,Z1042⟩,⟨(R Z1948 u40 40),(R (R Z6614 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R (R Z7811 u40 40) u64 64) u104 104),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,Z4088⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4498,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1328,Z5469,Z1328,Z1328⟩,⟨(R u107 Z2275 107),Z7161,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3209⟩,⟨⟨(R u14 Z472 14),Z4802,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u29 Z1473 29),Z5784,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),(R (R Z7541 u40 40) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨(R u16 Z786 16),Z4956,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6452 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u84 Z2670 84),(R (R Z7706 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3874⟩,⟨⟨Z1117,(R Z5217 u79 79),Z1117,Z1117⟩,⟨(R Z1998 u40 40),(R Z6710 u64 64),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R (R Z2889 u88 88) u104 104),(R Z4194 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4200 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1128,(R Z5224 u79 79),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2110 107) 109),Z6952,(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z221 65),Z4527,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1336,Z5522,Z1336,Z1336⟩,⟨(R u45 Z2297 45),(R (R Z7207 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z488,Z4808,Z488,Z488⟩,⟨(R u93 Z1485 93),Z5845,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2512 113),Z7547,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3619⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4962,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1736,(R Z6468 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R (R (R Z7711 u40 40) u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4234 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R Z5251 u79 79),Z1167,Z1167⟩,⟨Z2166,(R (R Z7011 u40 40) u104 104),Z2166,Z2166⟩,Z2990⟩,⟨⟨Z285,Z4616,Z285,Z285⟩,⟨Z1368,Z5587,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R (R Z7267 u40 40) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3331⟩,⟨⟨Z533,(R Z4841 u103 103),Z533,Z533⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z6140 u40 40) u104 104),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2530 49),(R (R Z7607 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3680⟩,⟨⟨(R u84 Z923 84),Z4986,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1789 u43 43),(R Z6530 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2774,(R (R Z7745 u40 40) u104 104),Z2774,Z2774⟩,Z3996⟩⟩,⟨⟨⟨Z88,Z4336,Z88,Z88⟩,⟨Z1205,(R Z5275 u79 79),Z1205,Z1205⟩,⟨(R u107 Z2220 107),(R (R Z7099 u40 40) u104 104),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u60 Z3056 60)⟩,⟨⟨Z321,Z4736,Z321,Z321⟩,⟨Z1407,Z5648,Z1407,Z1407⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7339 u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3465⟩,⟨⟨(R u16 Z571 16),Z4869,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1564 29),(R Z6246 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z7644 u40 40) u88 88) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763⟩,⟨⟨(R u84 Z1017 84),Z5012,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u68 Z1864 68),Z6578,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2797,(R (R Z7800 u40 40) u104 104),Z2797,Z2797⟩,(R Z4055 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4414,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u93 Z1287 93),(R Z5423 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u60 Z2254 60),(R (R Z7145 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3158⟩,⟨⟨Z406,(R Z4773 u79 79),Z406,Z406⟩,⟨(R u84 Z1441 84),Z5721,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7505 u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3545⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4926 u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1655 u80 80),(R Z6404 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2616 113),(R Z7675 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3827⟩,⟨⟨(R u93 Z1070 93),Z5038,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R (R (R Z6628 u40 40) u64 64) u104 104),Z1967,Z1967⟩,⟨Z2847,Z7820,Z2847,Z2847⟩,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4207 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1143 u88 88),(R Z5230 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z233 65),Z4556,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1347,(R Z5534 u103 103),Z1347,Z1347⟩,⟨(R u45 Z2303 45),(R (R (R Z7230 u40 40) u88 88) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3310⟩,⟨⟨Z500,Z4816,Z500,Z500⟩,⟨(R u93 Z1489 93),Z6036,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R Z7567 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4969,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R Z6484 u88 88),Z1755,Z1755⟩,⟨(R u113 Z2720 113),Z7720,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4239 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1173,(R Z5258 u79 79),Z1173,Z1173⟩,⟨Z2177,Z7017,Z2177,Z2177⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z295 u78 78),(R Z4636 u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1380,Z5601,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z7273,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339⟩,⟨⟨Z541,Z4847,Z541,Z541⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z7614,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3707⟩,⟨⟨Z953,Z4992,Z953,Z953⟩,⟨Z1818,(R (R Z6540 u40 40) u104 104),Z1818,Z1818⟩,⟨Z2778,Z7751,Z2778,Z2778⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4354,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1217,(R Z5283 u79 79),Z1217,Z1217⟩,⟨(R u107 Z2225 107),(R Z7114 u88 88),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4740,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1411,Z5668,Z1411,Z1411⟩,⟨(R u109 Z2360 109),(R (R Z7354 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3495⟩,⟨⟨(R u68 Z593 68),(R Z4879 u103 103),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6262 u40 40) u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2588 49),(R Z7653 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩,⟨⟨(R u84 Z1024 84),Z5017,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1905 109),Z6596,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2810,(R (R Z7804 u40 40) u104 104),Z2810,Z2810⟩,Z4066⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4442,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1307,Z5447,Z1307,Z1307⟩,⟨(R u60 Z2259 60),(R (R Z7149 u40 40) u104 104),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4777 u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1447 84),Z5743,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7519,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3564⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4930 u79 79),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6418 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u60 Z2642 60),(R Z7683 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3858⟩,⟨⟨Z1095,Z5052,Z1095,Z1095⟩,⟨(R Z1971 u104 104),Z6656,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7834,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4212 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u88 88),(R Z5237 u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2151,(R (R Z6984 u40 40) u104 104),Z2151,Z2151⟩,(R u60 Z2958 60)⟩,⟨⟨(R u14 Z261 14),Z4584,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1354,(R Z5543 u103 103),Z1354,Z1354⟩,⟨(R u109 Z2314 109),Z7244,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3314 u127 127)⟩,⟨⟨(R Z508 u78 78),Z4824,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1493 93),(R (R Z6070 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2521 113),(R (R Z7580 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4975,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,Z6500,Z1760,Z1760⟩,⟨Z2749,(R Z7729 u64 64),Z2749,Z2749⟩,Z3974⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4314,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1194,(R Z5263 u79 79),Z1194,Z1194⟩,⟨Z2184,(R Z7033 u64 64),Z2184,Z2184⟩,Z2999⟩,⟨⟨(R Z299 u78 78),Z4660,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1385,Z5612,Z1385,Z1385⟩,⟨(R u45 Z2331 45),Z7287,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3413⟩,⟨⟨(R u107 Z548 107),Z4852,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u93 Z1527 93),(R Z6188 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R Z7631 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩,⟨⟨(R Z960 u20 20),Z4998,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1832,Z6552,Z1832,Z1832⟩,⟨Z2782,(R (R Z7771 u40 40) u104 104),Z2782,Z2782⟩,Z4030⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4370,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1224 u20 20),(R (R Z5290 u79 79) u103 103),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u107 Z2236 107),(R (R Z7120 u40 40) u104 104),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4744,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1417 60),Z5688,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2382,(R (R Z7372 u40 40) u104 104),Z2382,Z2382⟩,Z3503⟩,⟨⟨(R u68 Z605 68),Z4887,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1590 93),Z6360,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z7662 u40 40) u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3800⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z5024,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1943,(R (R Z6608 u40 40) u104 104),Z1943,Z1943⟩,⟨(R Z2835 u127 127),(R (R Z7808 u40 40) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4079⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4480,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1322,Z5457,Z1322,Z1322⟩,⟨(R u107 Z2270 107),Z7156,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3206⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨(R u84 Z1456 84),Z5772,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7533,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3574⟩,⟨⟨(R u16 Z783 16),Z4952,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u84 Z2661 84),(R (R Z7689 u40 40) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3866⟩,⟨⟨Z1108,(R Z5212 u79 79),Z1108,Z1108⟩,⟨Z1975,Z6680,Z1975,Z1975⟩,⟨Z2877,Z7849,Z2877,Z2877⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4219 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1155,(R Z5245 u79 79),Z1155,Z1155⟩,⟨Z2159,Z6998,Z2159,Z2159⟩,Z2965⟩,⟨⟨Z270,Z4607,Z270,Z270⟩,⟨Z1358,(R Z5564 u103 103),Z1358,Z1358⟩,⟨(R u109 Z2318 109),Z7254,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3319⟩,⟨⟨Z512,Z4833,Z512,Z512⟩,⟨(R u93 Z1498 93),Z6118,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),(R (R Z7589 u40 40) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩,⟨⟨(R Z907 u20 20),Z4981,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨Z2763,(R (R Z7741 u40 40) u104 104),Z2763,Z2763⟩,(R Z3984 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4322,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R (R Z5269 u79 79) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2188,(R Z7056 u88 88),Z2188,Z2188⟩,(R u107 Z3045 107)⟩,⟨⟨Z310,Z4714,Z310,Z310⟩,⟨Z1395,Z5633,Z1395,Z1395⟩,⟨(R u45 Z2335 45),(R Z7320 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩,⟨⟨Z565,(R Z4860 u103 103),Z565,Z565⟩,⟨(R u93 Z1533 93),(R (R Z6202 u40 40) u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),(R Z7639 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3756⟩,⟨⟨(R u84 Z970 84),Z5005,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u68 Z1854 68),(R (R Z6570 u40 40) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2786,(R (R (R Z7775 u40 40) u64 64) u104 104),Z2786,Z2786⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4392 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5303 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2240 107),(R (R Z7129 u40 40) u104 104),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u16 Z361 16),(R Z4769 u79 79),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u60 Z1429 60),Z5710,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2397 45),(R Z7394 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4922 u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,Z6384,Z1639,Z1639⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3818⟩,⟨⟨(R u29 Z1044 29),(R Z5031 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1949,(R (R Z6616 u40 40) u104 104),Z1949,Z1949⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7812 u40 40) u104 104),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4090 u103 103)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4506,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1329,Z5476,Z1329,Z1329⟩,⟨Z2279,Z7168,Z2279,Z2279⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z474,Z4803,Z474,Z474⟩,⟨(R u29 Z1474 29),Z5798,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2508 113),(R (R Z7542 u40 40) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4957,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1712,(R Z6456 u88 88),Z1712,Z1712⟩,⟨(R u84 Z2673 84),(R (R Z7707 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3875⟩,⟨⟨Z1118,(R Z5218 u79 79),Z1118,Z1118⟩,⟨(R Z1999 u40 40),(R (R Z6893 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R (R Z2890 u88 88) u104 104),(R Z4195 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4202 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1139,(R Z5225 u79 79),Z1139,Z1139⟩,⟨(R u109 Z2115 109),Z6956,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,Z5527,Z1341,Z1341⟩,⟨(R u45 Z2298 45),Z7210,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3304⟩,⟨⟨Z489,Z4809,Z489,Z489⟩,⟨(R u93 Z1486 93),Z5848,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2513 113),Z7554,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3620⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4964,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1737,(R Z6472 u88 88),Z1737,Z1737⟩,⟨(R u113 Z2713 113),Z7712,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4235 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1170,(R Z5253 u79 79),Z1170,Z1170⟩,⟨Z2170,(R (R Z7012 u40 40) u104 104),Z2170,Z2170⟩,Z2991⟩,⟨⟨Z286,(R Z4623 u103 103),Z286,Z286⟩,⟨Z1369,Z5593,Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R (R Z7268 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3333⟩,⟨⟨(R Z534 u43 43),Z4842,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨(R u29 Z1504 29),Z6154,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),(R (R Z7608 u40 40) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3682⟩,⟨⟨(R u84 Z924 84),Z4987,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1791 u43 43),Z6534,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2775,(R (R Z7746 u40 40) u104 104),Z2775,Z2775⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4340 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,(R Z5278 u79 79),Z1210,Z1210⟩,⟨(R u107 Z2222 107),Z7100,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u60 Z3060 60)⟩,⟨⟨Z329,Z4737,Z329,Z329⟩,⟨Z1408,Z5656,Z1408,Z1408⟩,⟨(R u109 Z2356 109),(R Z7341 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3488⟩,⟨⟨(R u16 Z577 16),Z4871,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1565 29),(R Z6248 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),(R Z7645 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5013 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1865 u104 104),Z6580,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2803,(R (R Z7801 u40 40) u104 104),Z2803,Z2803⟩,(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4422,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u93 Z1292 93),Z5427,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u60 Z2256 60),(R (R Z7146 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4774 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1442,Z5723,Z1442,Z1442⟩,⟨Z2467,(R Z7509 u88 88),Z2467,Z2467⟩,Z3546⟩,⟨⟨(R u16 Z729 16),(R Z4927 u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6408,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3829⟩,⟨⟨(R u93 Z1076 93),Z5040,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,Z6630,Z1968,Z1968⟩,⟨Z2853,Z7821,Z2853,Z2853⟩,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4208 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1144 u88 88),(R Z5231 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2136,(R Z6975 u88 88),Z2136,Z2136⟩,Z2942⟩,⟨⟨Z244,Z4563,Z244,Z244⟩,⟨Z1348,Z5535,Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R Z7235 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z501,(R Z4818 u103 103),Z501,Z501⟩,⟨(R u93 Z1490 93),Z6048,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4971 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,(R Z6486 u88 88),Z1756,Z1756⟩,⟨Z2734,Z7721,Z2734,Z2734⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4246 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1174,(R Z5259 u79 79),Z1174,Z1174⟩,⟨Z2178,Z7019,Z2178,Z2178⟩,(R Z2995 u124 124)⟩,⟨⟨Z296,(R Z4643 u103 103),Z296,Z296⟩,⟨Z1382,Z5604,Z1382,Z1382⟩,⟨(R u109 Z2328 109),Z7280,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3341⟩,⟨⟨(R u107 Z542 107),Z4849,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6180,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2551 113),Z7616,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩,⟨⟨(R Z957 u20 20),Z4993,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1820,Z6542,Z1820,Z1820⟩,⟨Z2779,(R Z7767 u64 64),Z2779,Z2779⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4356,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1221,(R (R Z5285 u79 79) u103 103),Z1221,Z1221⟩,⟨(R u107 Z2231 107),(R Z7115 u88 88),(R u107 Z2231 107),(R u107 Z2231 107)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z349 u103 103),Z4741,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨(R u109 Z2361 109),(R (R Z7362 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3498⟩,⟨⟨Z595,(R Z4881 u103 103),Z595,Z595⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6264 u40 40) u104 104),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2589 49),(R Z7654 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3794⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5019,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u109 Z1906 109),(R (R Z6602 u40 40) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,(R (R Z7805 u40 40) u104 104),Z2817,Z2817⟩,Z4070⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4450,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1315,Z5449,Z1315,Z1315⟩,⟨(R u60 Z2261 60),(R (R (R Z7151 u40 40) u64 64) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u65 Z446 65),(R Z4779 u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1450 84),Z5745,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2484 u80 80),Z7520,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3566⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R Z4932 u79 79),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6420 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u60 Z2645 60),(R (R Z7684 u64 64) u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3860⟩,⟨⟨Z1096,(R Z5208 u79 79),Z1096,Z1096⟩,⟨(R Z1972 u104 104),Z6660,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2867,Z7840,Z2867,Z2867⟩,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4213 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R Z5240 u79 79),Z1148,Z1148⟩,⟨Z2156,Z6985,Z2156,Z2156⟩,(R u60 Z2959 60)⟩,⟨⟨(R u14 Z262 14),(R Z4591 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1355,Z5546,Z1355,Z1355⟩,⟨(R u109 Z2315 109),Z7245,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z509,Z4828,Z509,Z509⟩,⟨(R u93 Z1495 93),(R (R Z6072 u40 40) u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z7581,Z2522,Z2522⟩,Z3649⟩,⟨⟨Z883,Z4977,Z883,Z883⟩,⟨Z1761,(R (R Z6502 u40 40) u104 104),Z1761,Z1761⟩,⟨Z2750,Z7730,Z2750,Z2750⟩,Z3976⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4316,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1195 u88 88),(R Z5264 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2185,(R Z7035 u64 64),Z2185,Z2185⟩,(R u60 Z3003 60)⟩,⟨⟨Z300,Z4666,Z300,Z300⟩,⟨Z1388,Z5613,Z1388,Z1388⟩,⟨(R u45 Z2332 45),(R Z7289 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3422⟩,⟨⟨(R u107 Z554 107),Z4854,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1528 93),Z6192,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R Z7633 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩,⟨⟨Z962,Z5002,Z962,Z962⟩,⟨(R (R Z1844 u4 4) u40 40),Z6560,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨Z2783,(R (R Z7772 u40 40) u104 104),Z2783,Z2783⟩,Z4031⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4374,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1226 u20 20),(R Z5293 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u107 Z2237 107),Z7121,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z353,Z4746,Z353,Z353⟩,⟨(R u60 Z1420 60),Z5698,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2384 45),(R (R Z7373 u40 40) u104 104),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3505⟩,⟨⟨(R u68 Z606 68),Z4894,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1606,(R (R Z6370 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u113 Z2603 113),(R (R (R Z7663 u40 40) u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3811⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z5025,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R Z1945 u40 40),(R (R Z6610 u40 40) u104 104),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2836 u103 103),(R (R Z7809 u40 40) u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4080⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4486,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1323,Z5462,Z1323,Z1323⟩,⟨(R u107 Z2272 107),Z7159,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3207⟩,⟨⟨(R u14 Z465 14),Z4800,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R Z1462 u124 124),Z5779,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2505 49),(R (R Z7539 u40 40) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨(R u16 Z784 16),Z4953,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6440,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u84 Z2664 84),(R (R Z7697 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3868⟩,⟨⟨Z1111,(R Z5213 u79 79),Z1111,Z1111⟩,⟨(R Z1976 u104 104),Z6696,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2887 u104 104),(R Z7851 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4223 u79 79) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R Z5248 u79 79),Z1158,Z1158⟩,⟨Z2160,(R (R Z7001 u40 40) u104 104),Z2160,Z2160⟩,Z2979⟩,⟨⟨Z276,Z4608,Z276,Z276⟩,⟨Z1359,Z5568,Z1359,Z1359⟩,⟨(R u109 Z2319 109),(R (R Z7257 u40 40) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3320⟩,⟨⟨Z518,Z4836,Z518,Z518⟩,⟨(R u93 Z1499 93),Z6120,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R (R Z7597 u40 40) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩,⟨⟨(R u84 Z920 84),Z4982,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1771,Z6520,Z1771,Z1771⟩,⟨Z2769,(R (R Z7742 u40 40) u104 104),Z2769,Z2769⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4324,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z5270 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u107 Z2217 107),Z7064,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z314,Z4715,Z314,Z314⟩,⟨Z1396,Z5634,Z1396,Z1396⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7328,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3456⟩,⟨⟨(R u16 Z566 16),Z4863,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1535 93),Z6222,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,(R Z7640 u88 88),Z2575,Z2575⟩,Z3758⟩,⟨⟨Z979,Z5007,Z979,Z979⟩,⟨Z1858,(R (R Z6572 u40 40) u104 104),Z1858,Z1858⟩,⟨Z2787,(R (R Z7797 u40 40) u104 104),Z2787,Z2787⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4394,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1261 29),(R Z5305 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u107 Z2241 107),Z7134,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u16 Z367 16),(R Z4770 u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1432 60),Z5712,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7493 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4923 u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,Z6390,Z1645,Z1645⟩,⟨(R u113 Z2613 113),(R Z7667 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩,⟨⟨(R u29 Z1050 29),(R Z5032 u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1956,(R (R Z6620 u40 40) u104 104),Z1956,Z1956⟩,⟨Z2840,(R (R Z7813 u40 40) u104 104),Z2840,Z2840⟩,(R Z4091 u103 103)⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4508,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1330,Z5489,Z1330,Z1330⟩,⟨Z2281,(R Z7169 u64 64),Z2281,Z2281⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u14 Z476 14),Z4804,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1477 29),Z5807,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2509 113),(R (R Z7543 u40 40) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3593⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4958 u103 103),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1723,(R Z6458 u88 88),Z1723,Z1723⟩,⟨(R Z2675 u124 124),(R (R Z7708 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3876⟩,⟨⟨Z1119,(R Z5220 u79 79),Z1119,Z1119⟩,⟨(R Z2001 u40 40),Z6914,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z2891 u88 88) u104 104),(R Z4196 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25095 ok25095)
