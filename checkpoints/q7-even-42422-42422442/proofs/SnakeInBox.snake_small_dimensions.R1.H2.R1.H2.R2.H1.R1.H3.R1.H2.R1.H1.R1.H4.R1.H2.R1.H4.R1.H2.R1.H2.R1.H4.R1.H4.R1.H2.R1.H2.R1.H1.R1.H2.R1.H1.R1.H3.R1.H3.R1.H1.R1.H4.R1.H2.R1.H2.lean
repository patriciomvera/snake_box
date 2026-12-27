import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105559559266368) (lf 57349) (lf 57349)) (node (lf 57727649128457) (lf 819754093462863924) (lf 57727649128457) (lf 57727649128457)) (node (lf 125357547602052) (lf 972886380290555912) (lf 125357547602052) (lf 125357547602052)) (lf 3211529)) (node (node (lf 10268778629) (lf 7084369463003828371480) (lf 10268778629) (lf 10268778629)) (node (lf 1071952929991475342) (lf 6443139150) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 778333) (lf 91262686642208) (lf 778333) (lf 778333)) (lf 3424585)) (node (node (lf 87421443301511) (lf 819741998834958366) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669463) (lf 1130531059885998102) (lf 135802102669463) (lf 135802102669463)) (node (lf 7315693637) (lf 9076861023945032040484) (lf 7315693637) (lf 7315693637)) (lf 734173610880778264)) (node (node (lf 319523) (lf 810742496027377708) (lf 319523) (lf 319523)) (node (lf 2056363) (lf 1130537660042870852) (lf 2056363) (lf 2056363)) (node (lf 1958121) (lf 9076897063737167347768) (lf 1958121) (lf 1958121)) (lf 810742501865848876))) (node (node (node (lf 872488965) (lf 5637783619) (lf 872488965) (lf 872488965)) (node (lf 8560118005452542083208) (lf 963869282075787316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259970569) (lf 118756651433996) (lf 57729259970569) (lf 57729259970569)) (lf 3440927)) (node (node (lf 1155205) (lf 83568118824984) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 138003205914632) (lf 12148170899) (lf 12148170899)) (node (lf 2056403) (lf 891820483057057824) (lf 2056403) (lf 2056403)) (lf 3490135)) (node (node (lf 7896026205551489900678) (lf 86867861667870) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 138005219033120) (lf 35737953558553) (lf 35737953558553)) (node (lf 7449944167) (lf 1071975469710950438) (lf 7449944167) (lf 7449944167)) (lf 107212584943640)) (node (node (lf 125906229469349) (lf 7896071249239915102252) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592303) (lf 138005219836022) (lf 4362592303) (lf 4362592303)) (node (lf 7852433461) (lf 1044953874094161990) (lf 7852433461) (lf 7852433461)) (lf 107213927219244))) (node (node (node (lf 11074183301) (lf 7895918115857467949080) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 100061195894838) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 1107963581577953294) (lf 5839167571) (lf 5839167571)) (lf 3457321)) (node (node (lf 9597722761) (lf 756691604051656734) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740197) (lf 1130531059214909452) (lf 101716973740197) (lf 101716973740197)) (node (lf 778327) (lf 1099008059235991584) (lf 778327) (lf 778327)) (lf 3228009)) (node (node (lf 119307280507017) (lf 810740296735686696) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719541) (lf 1130531060959739942) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577781959) (lf 1044942872669356080) (lf 16577781959) (lf 16577781959)) (lf 864777994370547742)) (node (node (lf 96218610196615) (lf 810743595673223214) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 140754334679156) (lf 1581121) (lf 1581121)) (node (lf 135805928259766) (lf 1108015265201700972) (lf 135805928259766) (lf 135805928259766)) (lf 878307492533633076))) (node (node (node (lf 13355786375) (lf 6641611576436974796824) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 105558754050112) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415303) (lf 9002749780780306956310) (lf 135804250415303) (lf 135804250415303)) (lf 3391803)) (node (node (lf 10268876933) (lf 783713201413275678) (lf 10268876933) (lf 10268876933)) (node (lf 65424767508531) (lf 1130494775867523092) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876131) (lf 118758262046756) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 18144022421519) (lf 92365419773992) (lf 18144022421519) (lf 18144022421519)) (node (lf 516157) (lf 17181925424) (lf 516157) (lf 516157)) (node (lf 15906676909) (lf 1108019656671526960) (lf 15906676909) (lf 15906676909)) (lf 810740302842593320)) (node (node (lf 22542605918217) (lf 95662746697774) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441906360) (lf 7231871349203642138632) (lf 140750441906360) (lf 140750441906360)) (node (lf 208914457788476) (lf 9076897093423981297774) (lf 208914457788476) (lf 208914457788476)) (lf 100066497560630)))) (node (node (node (node (lf 1204357) (lf 117660831105096) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 864790089333997620) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217785703672605851654) (lf 1108004264716713992) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3178765)) (node (node (lf 756688309476966532) (lf 819738700702728216) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 1130480481410842632) (lf 26941189365801) (lf 26941189365801)) (node (lf 778315) (lf 1071947978161569824) (lf 778315) (lf 778315)) (lf 3457357)) (node (node (lf 118207768879239) (lf 864777994706092062) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010591510958326464662) (lf 1130538756467507222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778560549) (lf 828753594659766310) (lf 6778560549) (lf 6778560549)) (lf 774708756306296856)) (node (node (lf 1466531) (lf 810742497369554988) (lf 1466531) (lf 1466531)) (node (lf 532541) (lf 118760543928347) (lf 532541) (lf 532541)) (node (lf 2105581) (lf 1153030369411907652) (lf 2105581) (lf 2105581)) (lf 864785697394393132))) (node (node (node (lf 2483134469) (lf 6443139139) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 963869282746941492) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1044953870201847820) (lf 59928551661581) (lf 59928551661581)) (lf 3178789)) (node (node (lf 1171471) (lf 83568521494552) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 1098953083653939208) (lf 16308920467) (lf 16308920467)) (node (lf 6510321749) (lf 140750642249760) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 18143619768329) (lf 86867861733406) (lf 18143619768329) (lf 18143619768329)) (node (lf 3825655833) (lf 1130511269615927332) (lf 3825655833) (lf 3825655833)) (node (lf 7449927751) (lf 1153049059096592422) (lf 7449927751) (lf 7449927751)) (lf 83569326710808)) (node (node (lf 8412526040113757855906) (lf 94564443029548) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 1130537662458789992) (lf 4228309023) (lf 4228309023)) (node (lf 16443654324) (lf 140751985492038) (lf 16443654324) (lf 16443654324)) (lf 864786796906020910))) (node (node (node (lf 1006706695) (lf 7895963151853741735960) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 963870381587415094) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544200348022960848916) (lf 1153030365788028942) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3457327)) (node (node (lf 9530605704) (lf 6641602572536254922782) (lf 9530605704) (lf 9530605704)) (node (lf 134702591025317) (lf 140754333827084) (lf 134702591025317) (lf 134702591025317)) (node (lf 778271) (lf 140753461166112) (lf 778271) (lf 778271)) (lf 3309933)) (node (node (lf 119309428007061) (lf 819747496258879528) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 1130538757541249062) (lf 106115288719513) (lf 106115288719513)) (node (lf 1908841) (lf 1044943972181000240) (lf 1908841) (lf 1908841)) (lf 89620801486878)) (node (node (lf 127004935774343) (lf 7084369475098456277038) (lf 127004935774343) (lf 127004935774343)) (node (lf 11806208975238779568176) (lf 747672307484590088) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986913385) (lf 140753462034542) (lf 7986913385) (lf 7986913385)) (lf 98961281540148))) (node (node (node (lf 11208417415) (lf 783709903281045528) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 105559559405632) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571270) (lf 1107967979624464406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408193)) (node (node (lf 810731505810817156) (lf 7895990176750040891422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 30239992635415) (lf 138003206012948) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892515) (lf 140748494602276) (lf 1892515) (lf 1892515)) (lf 3416479)) (node (node (lf 104464276177038) (lf 92365419823144) (lf 104464276177038) (lf 104464276177038)) (node (lf 516123) (lf 1130531062167699512) (lf 516123) (lf 516123)) (node (lf 7449960495) (lf 8560172056890246201400) (lf 7449960495) (lf 7449960495)) (lf 92363808899107)) (node (node (lf 57727649128487) (lf 95663149383726) (lf 57727649128487) (lf 57727649128487)) (node (lf 680003) (lf 828737101985349640) (lf 680003) (lf 680003)) (lf 210014640521278) (lf 107214598307894)))) (node (node (node (node (lf 1335431) (lf 13087014984) (lf 1335431) (lf 1335431)) (node (lf 128104447402121) (lf 864790090944610356) (lf 128104447402121) (lf 128104447402121)) (node (lf 126458200121538) (lf 9076861008551869251592) (lf 126458200121538) (lf 126458200121538)) (lf 3162383)) (node (node (lf 11476787339) (lf 864774696439644184) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132681343016) (lf 137997836353544) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12765570287955020955674) (lf 127550328537120) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457359)) (node (node (lf 118209782145171) (lf 7896071241543333707806) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 16844718112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638241445) (lf 1107976775717486630) (lf 15638241445) (lf 15638241445)) (lf 878300893584719896)) (node (node (lf 88253503491431971867082756) (lf 819749695416352812) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559221) (lf 1130534361642156102) (lf 12953559221) (lf 12953559221)) (node (lf 16577896691) (lf 1098997069488488516) (lf 16577896691) (lf 16577896691)) (lf 94563100811308))) (node (node (node (lf 4630814725) (lf 6420178589958019465240) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 864791189650931766) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 78068547059726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 3326245)) (node (node (lf 10671480971) (lf 83569326850072) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 1130484879725854732) (lf 31339638464533) (lf 31339638464533)) (node (lf 761941) (lf 140750776483872) (lf 761941) (lf 761941)) (lf 3490145)) (node (node (lf 31338296188949) (lf 7084324435803647606824) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339638497305) (lf 1130533259848810532) (lf 31339638497305) (lf 31339638497305)) (node (lf 6912794663) (lf 9076897053841562697766) (lf 6912794663) (lf 6912794663)) (lf 774706001822973982)) (node (node (lf 1368103) (lf 94564443078700) (lf 1368103) (lf 1368103)) (node (lf 516127) (lf 1130537662727225452) (lf 516127) (lf 516127)) (node (lf 974963) (lf 1153052359779008582) (lf 974963) (lf 974963)) (lf 95663149309998))) (node (node (node (lf 1543626759) (lf 6715389545532692463640) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 963870382258569270) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308438262509764628) (lf 1153049057485979662) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3309873)) (node (node (lf 12013707411) (lf 774706002426953758) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1130504671069667342) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1585320401457348640) (lf 747687701318516772) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3285391)) (node (node (lf 253979) (lf 819747497601056808) (lf 253979) (lf 253979)) (node (lf 101716973658265) (lf 138001997414448) (lf 101716973658265) (lf 101716973658265)) (node (lf 15638241449) (lf 130856380121136) (lf 15638241449) (lf 15638241449)) (lf 89620801552414)) (node (node (lf 6715398561535624495238) (lf 7896026214343152943150) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11806208974138999439392) (lf 1044909887320227848) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1693418338862825528) (lf 9076861061328427384936) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 98962489376803))) (node (node (node (lf 40134926082057) (lf 6715425574329711493144) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122169894) (lf 6443139144) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 9076861016248450646038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3547567)) (node (node (lf 30238650343447) (lf 810734799177547806) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855654) (lf 140754333892628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 972886382169604132) (lf 1990851) (lf 1990851)) (lf 3539325)) (node (node (lf 999903581552427150) (lf 6715398563727063498796) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548467) (lf 1130538758749208632) (lf 1548467) (lf 1548467)) (node (lf 13503516619794991923246) (lf 8560181064089500958776) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 107213658619944)) (node (node (lf 31339370061861) (lf 963865983540903982) (lf 31339370061861) (lf 31339370061861)) (node (lf 46734412161093) (lf 1044909887320358920) (lf 46734412161093) (lf 46734412161093)) (lf 3162371) (lf 105564055650368)))) (node (node (node (node (lf 1597579) (lf 117653516156995) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 98961684267060) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575395639430) (lf 118756651302924) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3408153)) (node (node (lf 1206988890263601156) (lf 864774697781821464) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369129474381414440) (lf 1130504670667014152) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2056413) (lf 17180262432) (lf 2056413) (lf 2056413)) (lf 3473749)) (node (node (lf 118209782145159) (lf 86867861635102) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772813353) (lf 16846094368) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443547845) (lf 972885282792177702) (lf 16443547845) (lf 16443547845)) (lf 107212584845336)) (node (node (lf 99517413531813) (lf 864785691287486508) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548469) (lf 138004280311912) (lf 1548469) (lf 1548469)) (node (lf 958579) (lf 9076861041537218084932) (lf 958579) (lf 958579)) (lf 963864889196724268))) (node (node (node (lf 13221568645) (lf 711652308840333336) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 100060793208886) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920488879339946054) (lf 972868788506902542) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3260711)) (node (node (lf 11745353871) (lf 6715371534432717832222) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 1130494775330652172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510338127) (lf 17181638688) (lf 6510338127) (lf 6510338127)) (lf 3309923)) (node (node (lf 84122774184073) (lf 7084333443002902364200) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543145) (lf 1130504672680280102) (lf 4362543145) (lf 4362543145)) (node (lf 15638257831) (lf 1107986671322202160) (lf 15638257831) (lf 15638257831)) (lf 810734798842003486)) (node (node (lf 88859811084653856798556166) (lf 6715425586424339398702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 1108016358136594459) (lf 12819292335) (lf 12819292335)) (node (lf 7986667575) (lf 1071984269159415912) (lf 7986667575) (lf 7986667575)) (lf 819754099167117364))) (node (node (node (lf 4764917767) (lf 774702704026288152) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763674252) (lf 105558351380544) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 65426780905495) (lf 1044953870738718740) (lf 65426780905495) (lf 65426780905495)) (lf 3359031)) (node (node (lf 46732801155093) (lf 774706003769131038) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 1130531059349127182) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 106994141370981130044981282) (lf 1153012775078117412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375481)) (node (node (lf 14765490324) (lf 92364077596712) (lf 14765490324) (lf 14765490324)) (node (lf 864792845495992472) (lf 138004682096688) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1941613) (lf 1099005860212703280) (lf 1941613) (lf 1941613)) (lf 86867861594142)) (node (node (lf 8486322024707295297670) (lf 864786791201767470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 9002749773083725561864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056427) (lf 9076870070726705397868) (lf 2056427) (lf 2056427)) (lf 864791194952532022))) (node (node (node (lf 9740205152083657170950) (lf 810731501045317656) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384971431) (lf 117653516222540) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564376728) (lf 1044925280483049504) (lf 14564376728) (lf 14564376728)) (lf 3162439)) (node (node (lf 84023517546404981246148614) (lf 810734800788160542) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957927) (lf 1130504671606538262) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 1098997067341004836) (lf 7315726437) (lf 7315726437)) (lf 3441023)) (node (node (lf 53330676293657) (lf 783720899605282860) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564843) (lf 138003206406212) (lf 1564843) (lf 1564843)) (node (lf 16040960233) (lf 140751985377336) (lf 16040960233) (lf 16040960233)) (lf 92369916264488)) (node (node (lf 57728185999397) (lf 963865984212058158) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681079912863791333380) (lf 7305739390291907379208) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3449251) (lf 107215269298240))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107215269396544) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 819754093865517108) (lf 57728185999369) (lf 57728185999369)) (node (lf 125357547602052) (lf 1153030365385375752) (lf 125357547602052) (lf 125357547602052)) (lf 3293449)) (node (node (lf 11342520453) (lf 819738699897421848) (lf 11342520453) (lf 11342520453)) (node (lf 1071961176664260750) (lf 117654187327566) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 761939) (lf 828753594659684384) (lf 761939) (lf 761939)) (lf 3375437)) (node (node (lf 100615985504407) (lf 819741999237611550) (lf 100615985504407) (lf 100615985504407)) (node (lf 100617327796375) (lf 1130533258909286422) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 9076897052742051069988) (lf 7315693605) (lf 7315693605)) (lf 711652308504789016)) (node (node (lf 1351843) (lf 810742496161595436) (lf 1351843) (lf 1351843)) (node (lf 1126004373065187498) (lf 1130538759554515012) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2105583) (lf 1153055657374416952) (lf 2105583) (lf 2105583)) (lf 810742495423397932))) (node (node (node (lf 1409359877) (lf 117660831105102) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468488) (lf 98962489589812) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1477237857281671176) (lf 1098955282677366796) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 3490079)) (node (node (lf 11610988677) (lf 83568521478168) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (node (lf 2056395) (lf 118760409694240) (lf 2056395) (lf 2056395)) (lf 3359067)) (node (node (lf 1253401) (lf 86867056377886) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 17181925408) (lf 4362543159) (lf 4362543159)) (node (lf 7986815079) (lf 1098997067475222566) (lf 7986815079) (lf 7986815079)) (lf 963853888912908312)) (node (node (lf 99517413499013) (lf 864785692898099244) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 17181925592) (lf 4362592287) (lf 4362592287)) (node (lf 7852433461) (lf 1062968272603676742) (lf 7852433461) (lf 7852433461)) (lf 810743601377476654))) (node (node (node (lf 13221666949) (lf 711652310450946072) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 963870381587398710) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 140747018207246) (lf 14430134419) (lf 14430134419)) (lf 3457325)) (node (node (lf 1171597) (lf 756691604454309918) (lf 1171597) (lf 1171597)) (node (lf 99517816152213) (lf 1130533258238197772) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054815) (lf 1108015258624950304) (lf 6376054815) (lf 6376054815)) (lf 3309929)) (node (node (lf 119309428007063) (lf 810740297540993064) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107974313) (lf 1130533259983028262) (lf 101717107974313) (lf 101717107974313)) (node (lf 16577781927) (lf 1098986069003108400) (lf 16577781927) (lf 16577781927)) (lf 878307491057238046)) (node (node (lf 127005338443943) (lf 810743596075876398) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356162593) (lf 140754334695542) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805928128694) (lf 140753327816812) (lf 135805928128694) (lf 135805928128694)) (lf 107214463893556))) (node (node (node (lf 10134610055) (lf 6715398552731947221016) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 963875879145553984) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441649815) (lf 9076536757075279380502) (lf 119311441649815) (lf 119311441649815)) (lf 3522875)) (node (node (lf 12147957909) (lf 783713201681711134) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 137998641790996) (lf 31339772698647) (lf 31339772698647)) (node (lf 1925351) (lf 1044925280483147812) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 86441664369572614550798358) (lf 92364614500392) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 499739) (lf 1130511270958104632) (lf 499739) (lf 499739)) (node (lf 130307833233580) (lf 140753863868464) (lf 130307833233580) (lf 130307833233580)) (lf 819747502097350696)) (node (node (lf 57727112241189) (lf 95663149350958) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 972868788104249352) (lf 565315) (lf 565315)) (node (lf 1711431637323710524) (lf 1153055660998295662) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 100061195821110)))) (node (node (node (node (lf 1335429) (lf 6443040803) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 864790089602433076) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 140751984984072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 3244301)) (node (node (lf 1006739467) (lf 7896026202248525037592) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 1130481580922486792) (lf 35737416622125) (lf 35737416622125)) (node (lf 778267) (lf 1107976775717404704) (lf 778267) (lf 778267)) (lf 3490125)) (node (node (lf 118209782161559) (lf 864777994974527518) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925158) (lf 140754333909014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15906709733) (lf 118758396264486) (lf 15906709733) (lf 15906709733)) (lf 774702703288090648)) (node (node (lf 1351717) (lf 7084369473998944649260) (lf 1351717) (lf 1351717)) (node (lf 4094074925) (lf 138003206422598) (lf 4094074925) (lf 4094074925)) (node (lf 2105577) (lf 1044953873959944260) (lf 2105577) (lf 2105577)) (lf 864785690951942188))) (node (node (node (lf 4630618117) (lf 13087014996) (lf 4630618117) (lf 4630618117)) (node (lf 3020251147) (lf 864791188845625398) (lf 3020251147) (lf 3020251147)) (node (lf 12249124504285601153092) (lf 1062968268711362572) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 3195173)) (node (node (lf 43433863667727) (lf 963853888912998424) (lf 43433863667727) (lf 43433863667727)) (node (lf 8929043885775664726162) (lf 1130537656016338952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510321741) (lf 118760543928352) (lf 6510321741) (lf 6510321741)) (lf 3375457)) (node (node (lf 31338296188951) (lf 963857188119035934) (lf 31338296188951) (lf 31338296188951)) (node (lf 35737953542185) (lf 1130512369127571492) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449927719) (lf 9076861025044543668262) (lf 7449927719) (lf 7449927719)) (lf 107212585041944)) (node (node (lf 8412490009117514285188) (lf 94564443062316) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516151) (lf 1130538761970434152) (lf 516151) (lf 516151)) (node (lf 134706416615604) (lf 1153049061244076102) (lf 134706416615604) (lf 134706416615604)) (lf 95668450951214))) (node (node (node (lf 1543577607) (lf 756688306724732952) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307602444) (lf 100062001217590) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308438262509879316) (lf 1044953870336065550) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178801)) (node (node (lf 1543675923) (lf 6715389548831227346974) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 1130485979371716622) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038111) (lf 1108019656671526944) (lf 14967038111) (lf 14967038111)) (lf 3162479)) (node (node (lf 119309428007049) (lf 819747496393097256) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107875993) (lf 140754334040102) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047028777) (lf 140750776483888) (lf 7047028777) (lf 7047028777)) (lf 86866519416862)) (node (node (lf 100617059360903) (lf 819750794525327406) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568160) (lf 74770012176392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986913337) (lf 1108019663248212084) (lf 7986913337) (lf 7986913337)) (lf 98966985932852))) (node (node (node (lf 13355901063) (lf 783709903683698712) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 963875879816708160) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191327264458147414166) (lf 1044953870872936470) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473729)) (node (node (lf 1237015) (lf 783713203023888414) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 1130531059751780372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990891) (lf 8560118002699601379364) (lf 1990891) (lf 1990891)) (lf 3441021)) (node (node (lf 122056462221454) (lf 92365419872296) (lf 122056462221454) (lf 122056462221454)) (node (lf 417835) (lf 1130533261190987832) (lf 417835) (lf 417835)) (node (lf 7449927759) (lf 9002893914660080746552) (lf 7449927759) (lf 7449927759)) (lf 92369916067880)) (node (node (lf 31338833174537) (lf 963865983540887598) (lf 31338833174537) (lf 31338833174537)) (node (lf 1614019) (lf 882780298319101960) (lf 1614019) (lf 1614019)) (lf 210014103650366) (lf 107215269199936)))) (node (node (node (node (lf 1597575) (lf 5235114051) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 98961684234292) (lf 101716168319113) (lf 101716168319113)) (node (lf 117661100425350) (lf 1153052355618258952) (lf 117661100425350) (lf 117661100425350)) (lf 3244303)) (node (node (lf 909820592747806859) (lf 864774696573861912) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1369121227842879528) (lf 1130493675550572552) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1827037) (lf 130849266073632) (lf 1827037) (lf 1827037)) (lf 3375445)) (node (node (lf 100615985488007) (lf 864777996316704798) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 138001863180320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443613413) (lf 140748628820006) (lf 16443613413) (lf 16443613413)) (lf 819744752580083736)) (node (node (lf 88255274414894044227608610) (lf 819749695819005996) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559213) (lf 1130537660177088582) (lf 12953559213) (lf 12953559213)) (node (lf 16443662515) (lf 1108004268743245892) (lf 16443662515) (lf 16443662515)) (lf 94568939372588))) (node (node (node (lf 9463472261) (lf 6641539518842936737816) (lf 9463472261) (lf 9463472261)) (node (lf 11745452171) (lf 7896071254737473241142) (lf 11745452171) (lf 11745452171)) (node (lf 61028197556295) (lf 1071934784021987342) (lf 61028197556295) (lf 61028197556295)) (lf 3162407)) (node (node (lf 11745222795) (lf 963853889584152600) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 1130485979237498892) (lf 64325255864357) (lf 64325255864357)) (node (lf 761933) (lf 127557845188640) (lf 761933) (lf 761933)) (lf 3514795)) (node (node (lf 31337759285257) (lf 7895981175048344272936) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825639465) (lf 1130534359360454692) (lf 3825639465) (lf 3825639465)) (node (lf 16040927463) (lf 1153055656166457382) (lf 16040927463) (lf 16040927463)) (lf 878296495940796446)) (node (node (lf 30239724216359) (lf 963864884029325356) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 1130538762238869612) (lf 12953575607) (lf 12953575607)) (node (lf 974951) (lf 9076897071433748742214) (lf 974951) (lf 974951)) (lf 963877534318641198))) (node (node (node (lf 2617368583) (lf 7084324427007554584600) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 105558217130048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761367) (lf 9076861011850404134926) (lf 1761367) (lf 1761367)) (lf 3375413)) (node (node (lf 12013723795) (lf 774706002561171486) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1130511268139532302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 193520556818464) (lf 6789149506826970382372) (lf 193520556818464) (lf 193520556818464)) (lf 3342703)) (node (node (lf 221195) (lf 864783492264230952) (lf 221195) (lf 221195)) (node (lf 106115288604825) (lf 16846094384) (lf 106115288604825) (lf 106115288604825)) (node (lf 128108541542568) (lf 134154915053616) (lf 128108541542568) (lf 128108541542568)) (lf 86867056287774)) (node (node (lf 8486322024707362447522) (lf 819750796135940142) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 1107960283042938888) (lf 141300197744825) (lf 141300197744825)) (node (lf 206716105818168) (lf 9076897090125446414440) (lf 206716105818168) (lf 206716105818168)) (lf 98966986031156))) (node (node (node (lf 9740061028098481635332) (lf 7084360455804573614104) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 91277957943850287122169870) (lf 117654187327560) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 9003083047152732979222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178821)) (node (node (lf 47830836387863) (lf 810734799445983262) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407855638) (lf 137998775877654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 1153030367264423972) (lf 1990819) (lf 1990819)) (lf 3359103)) (node (node (lf 35736342749209) (lf 7084333445201925619756) (lf 35736342749209) (lf 35736342749209)) (node (lf 1548459) (lf 140754334187576) (lf 1548459) (lf 1548459)) (node (lf 16040943791) (lf 9002902921859335503928) (lf 16040943791) (lf 16040943791)) (lf 92369916117032)) (node (node (lf 26940786647049) (lf 95663954706478) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336097181701) (lf 1098953083654111240) (lf 42336097181701) (lf 42336097181701)) (lf 3293443) (lf 107215269249088)))) (node (node (node (node (lf 1335443) (lf 10939531340) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 963869282075770932) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 1107962482066194444) (lf 57729259987013) (lf 57729259987013)) (lf 3424537)) (node (node (lf 1155211) (lf 83567984574488) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1130511267736879112) (lf 1466419) (lf 1466419)) (node (lf 1827027) (lf 1071957873766367264) (lf 1827027) (lf 1827027)) (lf 3359063)) (node (node (lf 6715326495144419672198) (lf 86866653708318) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 138004279394336) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443547813) (lf 972886382303821862) (lf 16443547813) (lf 16443547813)) (lf 83567984533528)) (node (node (lf 95119098552453) (lf 864785691555921964) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548461) (lf 138004548747372) (lf 1548461) (lf 1548461)) (node (lf 958565) (lf 1153051260133146692) (lf 958565) (lf 958565)) (lf 963864884029186092))) (node (node (node (lf 10000375941) (lf 711652309108768792) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 963870381587365942) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322848423038629232654) (lf 1153012773601722382) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3309863)) (node (node (lf 96217938911371) (lf 7084306415907579953182) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 1130504670935449612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 1071984262045827104) (lf 794719) (lf 794719)) (lf 3342691)) (node (node (lf 101715094462613) (lf 783718698971414568) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 1130511269750145062) (lf 4362543129) (lf 4362543129)) (node (lf 16577847527) (lf 140749836845104) (lf 16577847527) (lf 16577847527)) (lf 878300893987373086)) (node (node (lf 88859811120682653817520134) (lf 7084360467899201519662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 1130538762373087342) (lf 12819292319) (lf 12819292319)) (node (lf 7986896983) (lf 1099005866923688040) (lf 7986896983) (lf 7986896983)) (lf 878301994975412276))) (node (node (node (lf 4765048839) (lf 774702704428941336) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 105558754033728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672326) (lf 9076861015148939018260) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3424567)) (node (node (lf 10268876947) (lf 6641611579735509680158) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 1130534357884059662) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892581) (lf 828752495148138532) (lf 1892581) (lf 1892581)) (lf 3408249)) (node (node (lf 14765490316) (lf 92364211814440) (lf 14765490316) (lf 14765490316)) (node (lf 833265998702641304) (lf 138005084799024) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 7315497005) (lf 140753058463792) (lf 7315497005) (lf 7315497005)) (lf 774711505823563816)) (node (node (lf 1384489) (lf 864786791604420654) (lf 1384489) (lf 1384489)) (node (lf 1153027620231151800) (lf 1153011673687425032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 208914994790492) (lf 9076897092324469669996) (lf 208914994790492) (lf 208914994790492)) (lf 878307492667850806))) (node (node (node (lf 9740205152083657170948) (lf 810731501447970840) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 6443139148) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564376728) (lf 1098968476816801824) (lf 14564376728) (lf 14564376728)) (lf 3211591)) (node (node (lf 87421443301523) (lf 7084369466302363254814) (lf 87421443301523) (lf 87421443301523)) (node (lf 105015777091751) (lf 1130511268676403222) (lf 105015777091751) (lf 105015777091751)) (node (lf 7852597349) (lf 140751985213476) (lf 7852597349) (lf 7852597349)) (lf 3473791)) (node (node (lf 1297071879269629976) (lf 6715425585324827770924) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 2056383) (lf 1130531062973005892) (lf 2056383) (lf 2056383)) (node (lf 17248936173) (lf 1153049060304551992) (lf 17248936173) (lf 17248936173)) (lf 107213658783784)) (node (node (lf 57727112224777) (lf 7084369478396991160372) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115941660810297348) (lf 8560117987306438590472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 3482023) (lf 963875879145463872))))) (node (node (node (node (node (lf 1106053) (lf 13086851144) (lf 1106053) (lf 1106053)) (node (lf 89464347826477860678582280) (lf 7896026217641687826484) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630279) (lf 1044953869933412360) (lf 1630279) (lf 1630279)) (lf 3326217)) (node (node (lf 92919001325701) (lf 819738700165857304) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176664227982) (lf 117654187327572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 761883) (lf 118758396182560) (lf 761883) (lf 761883)) (lf 3391821)) (node (node (lf 118208171548823) (lf 7896026205547059920926) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015642742935) (lf 1130534358420930582) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852564549) (lf 1153055656032239652) (lf 7852564549) (lf 7852564549)) (lf 878288798956634136)) (node (node (lf 1368227) (lf 810742496564248620) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 140750642249755) (lf 4362575925) (lf 4362575925)) (node (lf 17248919785) (lf 1153056756886061112) (lf 17248919785) (lf 17248919785)) (lf 819749701120606252))) (node (node (node (lf 2483101701) (lf 6443089987) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962452104) (lf 963869282075836468) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5302231115) (lf 972885281047347212) (lf 5302231115) (lf 5302231115)) (lf 3178785)) (node (node (lf 1417357) (lf 963853888912982040) (lf 1417357) (lf 1417357)) (node (lf 12282388627) (lf 1130533257969762312) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967398977738) (lf 1044942872669356064) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3391835)) (node (node (lf 18143619768341) (lf 963857187447881758) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339772715033) (lf 1130494776941264932) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047274567) (lf 1108004266729979942) (lf 7047274567) (lf 7047274567)) (lf 83569326448664)) (node (node (lf 125906229502117) (lf 94563100852268) (lf 125906229502117) (lf 125906229502117)) (node (lf 532543) (lf 1130533264412213352) (lf 532543) (lf 532543)) (node (lf 16443654372) (lf 1071975471858434118) (lf 16443654372) (lf 16443654372)) (lf 810743594935025710))) (node (node (node (lf 13221798021) (lf 756688305114120216) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 100062001201206) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 64327135043605) (lf 972885281181564942) (lf 64327135043605) (lf 64327135043605)) (lf 3506477)) (node (node (lf 1171593) (lf 756691605259616286) (lf 1171593) (lf 1171593)) (node (lf 103916265447589) (lf 1130534357749841932) (lf 103916265447589) (lf 103916265447589)) (node (lf 778319) (lf 140753326932000) (lf 778319) (lf 778319)) (lf 3342697)) (node (node (lf 101715094446217) (lf 810740298346299432) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 1130534359494672422) (lf 101717107974297) (lf 101717107974297)) (node (lf 15503777959) (lf 140750642249776) (lf 15503777959) (lf 15503777959)) (lf 89620801454110)) (node (node (lf 100616656707719) (lf 7896017207143898185774) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738221944865) (lf 639585917098639368) (lf 35738221944865) (lf 35738221944865)) (node (lf 135805122822326) (lf 1099009165458571374) (lf 135805122822326) (lf 135805122822326)) (lf 98966985867316))) (node (node (node (lf 11208351879) (lf 7084333434206809341976) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060967) (lf 105559559356480) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415255) (lf 9076545764274534137878) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 99516071190661) (lf 783713201815928862) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 1130511268542185492) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990887) (lf 1098968476816900132) (lf 1990887) (lf 1990887)) (lf 3375485)) (node (node (lf 86441664369572614550798350) (lf 92365419806760) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516147) (lf 1130512370469748792) (lf 516147) (lf 516147)) (node (lf 1957999) (lf 7305793459875714990136) (lf 1957999) (lf 1957999)) (lf 878301994170105896)) (node (node (lf 31339370061863) (lf 95663954657326) (lf 31339370061863) (lf 31339370061863)) (node (lf 581699) (lf 8560036922513145774088) (lf 581699) (lf 581699)) (node (lf 210014640652382) (lf 1153056760912593012) (lf 210014640652382) (lf 210014640652382)) (lf 963877534855512118)))) (node (node (node (node (lf 1597573) (lf 10939531336) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 864790089736650804) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217821735768159698950) (lf 1153049057083326472) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3260685)) (node (node (lf 80396297311661228071944203) (lf 819738701508034584) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 35737416622121) (lf 1130484879457419272) (lf 35737416622121) (lf 35737416622121)) (node (lf 680011) (lf 140748628738080) (lf 680011) (lf 680011)) (lf 3359055)) (node (node (lf 100615985488019) (lf 864777995108745246) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 137999715434528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443580645) (lf 1044926379994775590) (lf 16443580645) (lf 16443580645)) (lf 783715955561054232)) (node (node (lf 29140078370853) (lf 819749695013699628) (lf 29140078370853) (lf 29140078370853)) (node (lf 499765) (lf 1130531063107223622) (lf 499765) (lf 499765)) (node (lf 140753462198504) (lf 1062968272469459012) (lf 140753462198504) (lf 140753462198504)) (lf 878307491996762156))) (node (node (node (lf 2483200005) (lf 117654187327555) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 864791189114060854) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 1108004264985149452) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 3227941)) (node (node (lf 9961448981879698046982) (lf 83569326800920) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1482805) (lf 1130538755527983112) (lf 1482805) (lf 1482805)) (node (lf 794717) (lf 1044943972181000224) (lf 794717) (lf 794717)) (lf 3408225)) (node (node (lf 31337759301641) (lf 6420241649148895789096) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 138003206144036) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986798663) (lf 9076870032243798425638) (lf 7986798663) (lf 7986798663)) (lf 756694358199435294)) (node (node (lf 8412526037914533249156) (lf 94563637772332) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 140754334580840) (lf 4228243487) (lf 4228243487)) (node (lf 16443539636) (lf 9076861042636729712710) (lf 16443539636) (lf 16443539636)) (lf 107214061240366))) (node (node (node (lf 2617319431) (lf 6420241640352802766872) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 963870381587464246) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544308434414017740820) (lf 1071975468100337678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211569)) (node (node (lf 5570224147) (lf 7084324430306089467934) (lf 5570224147) (lf 5570224147)) (node (lf 103915996881045) (lf 137998239006734) (lf 103915996881045) (lf 103915996881045)) (node (lf 193520556818524) (lf 140753863868448) (lf 193520556818524) (lf 193520556818524)) (lf 3211631)) (node (node (lf 828746454143238280) (lf 819747496795750440) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703145) (lf 138001057775664) (lf 106115288703145) (lf 106115288703145)) (node (lf 13282128667113555558440) (lf 127557845188656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107212987531294)) (node (node (lf 127005875364007) (lf 819750794793762862) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806208975238779502624) (lf 882780298318970888) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 7986815033) (lf 140753864687732) (lf 7986815033) (lf 7986815033)) (lf 107214463991860))) (node (node (node (lf 13356032135) (lf 7895990173451506008088) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 6443073608) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571222) (lf 1108004265656238102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3506497)) (node (node (lf 17044108140563) (lf 6715425577628246376478) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633159703) (lf 1130533258775068692) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925315) (lf 9002839860469435924516) (lf 1925315) (lf 1925315)) (lf 3473789)) (node (node (lf 122058542669974) (lf 963862685677174824) (lf 122058542669974) (lf 122058542669974)) (node (lf 11584834534455200006170) (lf 1130534360702631992) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7449927727) (lf 1153029269094957112) (lf 7449927727) (lf 7449927727)) (lf 107213658587176)) (node (node (lf 57728185999399) (lf 95663954690094) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630403) (lf 891787497708060680) (lf 1630403) (lf 1630403)) (lf 1720439936224313406) (lf 105558217089088)))) (node (node (node (node (lf 1204363) (lf 5637767235) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 98962489540660) (lf 128105521160357) (lf 128105521160357)) (node (lf 126457193447558) (lf 9076897037348888281096) (lf 126457193447558) (lf 126457193447558)) (lf 3293455)) (node (node (lf 1155085) (lf 864774696976515096) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 1130494775062216712) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1810643) (lf 134148203610144) (lf 1810643) (lf 1810643)) (lf 3391829)) (node (node (lf 118208171532423) (lf 86866519457822) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515577) (lf 138001997414432) (lf 1515577) (lf 1515577)) (node (lf 15906676933) (lf 972878685722312742) (lf 15906676933) (lf 15906676933)) (lf 864780748853870616)) (node (node (lf 88255274378863047984037892) (lf 7896026213243641315372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581245) (lf 1130538759688732742) (lf 1581245) (lf 1581245)) (node (lf 16577880275) (lf 140751985475652) (lf 16577880275) (lf 16577880275)) (lf 94563235029036))) (node (node (node (lf 10000343173) (lf 6715326495137909162008) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 864791190456238134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556239) (lf 1107963581577822222) (lf 61028197556239) (lf 61028197556239)) (lf 3211559)) (node (node (lf 10671480967) (lf 6346436652957855711262) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 137998104789004) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826911) (lf 134154915053600) (lf 1826911) (lf 1826911)) (lf 3539297)) (node (node (lf 31338296188937) (lf 774711501327269928) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 140754334023716) (lf 3825639449) (lf 3825639449)) (node (lf 16577798375) (lf 1044936275599491120) (lf 16577798375) (lf 16577798375)) (lf 783715955963707422)) (node (node (lf 88858040197222780681601030) (lf 94564443127852) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 140754334613612) (lf 12953575599) (lf 12953575599)) (node (lf 974935) (lf 1153055658313941062) (lf 974935) (lf 974935)) (lf 95668451147822))) (node (node (node (lf 4764852231) (lf 774702703623634968) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674276) (lf 105558754000960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426781003847) (lf 1153052356020912142) (lf 65426781003847) (lf 65426781003847)) (lf 3391797)) (node (node (lf 945853788350218387) (lf 774706002963824670) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002857885867424759956) (lf 1130512367651176462) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 193520556802080) (lf 8560036937906308562980) (lf 193520556802080) (lf 193520556802080)) (lf 3482023)) (node (node (lf 12617678988) (lf 864783492532666408) (lf 12617678988) (lf 12617678988)) (node (lf 7084382990303170461848) (lf 138004279394352) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 7449976939) (lf 135254426697776) (lf 7449976939) (lf 7449976939)) (lf 107212987596830)) (node (node (lf 8486285992611741450374) (lf 864786790799114286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197728441) (lf 140746615422984) (lf 141300197728441) (lf 141300197728441)) (node (lf 206715971502136) (lf 1153055660595642472) (lf 206715971502136) (lf 206715971502136)) (lf 98962489499700))) (node (node (node (lf 9740205152082650513412) (lf 810731500642664472) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91277957943849737030778894) (lf 117653516173388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777878) (lf 747687700647411744) (lf 1777878) (lf 1777878)) (lf 3195205)) (node (node (lf 47832447000599) (lf 810734799580200990) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104703966975552176150) (lf 1130494776001740822) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8929278100447367282850) (lf 1044953871812460580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3383707)) (node (node (lf 53328528793625) (lf 783720898799976492) (lf 53328528793625) (lf 53328528793625)) (node (lf 2056381) (lf 1130512371275055172) (lf 2056381) (lf 2056381)) (node (lf 16040911023) (lf 1153030368606601272) (lf 16040911023) (lf 16040911023)) (lf 963862690173468712)) (node (node (lf 57727649128485) (lf 963865983540953134) (lf 57727649128485) (lf 57727649128485)) (node (lf 55531042086981) (lf 140746615554056) (lf 55531042086981) (lf 55531042086981)) (lf 3326211) (lf 105564055699520)))) (node (node (node (node (lf 1597587) (lf 6443073603) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468516) (lf 98962489573428) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 972867688861040652) (lf 40136939708425) (lf 40136939708425)) (lf 3359007)) (node (node (lf 11610988683) (lf 83568521445400) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 1130512367248523272) (lf 3691421747) (lf 3691421747)) (node (lf 1827019) (lf 1107986671322202144) (lf 1827019) (lf 1827019)) (lf 3408215)) (node (node (lf 7896026205551489900690) (lf 86867056361502) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 138004682096672) (lf 3825655861) (lf 3825655861)) (node (lf 15369543845) (lf 1153030367398641702) (lf 15369543845) (lf 15369543845)) (lf 83568118751256)) (node (node (lf 125905692598437) (lf 864785691690139692) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 138004682965102) (lf 1564735) (lf 1564735)) (node (lf 958549) (lf 1153052359644790852) (lf 958549) (lf 958549)) (lf 94568939520044))) (node (node (node (lf 11074117765) (lf 711652309242986520) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 100062001168438) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322920488879339945998) (lf 118756785651726) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3326247)) (node (node (lf 96217938911367) (lf 756691603649003550) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025196665124454420) (lf 1130512367516958732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338079) (lf 1108013059601661984) (lf 6510338079) (lf 6510338079)) (lf 3178857)) (node (node (lf 119307280507029) (lf 783718699374067752) (lf 119307280507029) (lf 119307280507029)) (node (lf 3825541145) (lf 1130512369261789222) (lf 3825541145) (lf 3825541145)) (node (lf 16040911047) (lf 891820483057057840) (lf 16040911047) (lf 16040911047)) (lf 819744752982736926)) (node (node (lf 88859811120685952352403462) (lf 810743595270570030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 140754334629998) (lf 12819226783) (lf 12819226783)) (node (lf 7986667575) (lf 1108013066178445416) (lf 7986667575) (lf 7986667575)) (lf 864790095440904244))) (node (node (node (lf 10134560903) (lf 7895981166252251250712) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763625100) (lf 963875879145537600) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12617996332616565440534) (lf 1107967979624333334) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3277113)) (node (node (lf 99516071190675) (lf 6715398556030482104350) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 1130538755930636302) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 882795691481890852) (lf 1990885) (lf 1990885)) (lf 3424633)) (node (node (lf 120958896734348) (lf 92364614467624) (lf 120958896734348) (lf 120958896734348)) (node (lf 864792845495894168) (lf 135247849455643) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 13429720636300764741676) (lf 1108015258624950320) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 878296496611885096)) (node (node (lf 26940786663461) (lf 7896071250339426730030) (lf 26940786663461) (lf 26940786663461)) (node (lf 140750441922748) (lf 747672308155727880) (lf 140750441922748) (lf 140750441922748)) (node (lf 208914994790460) (lf 1153055660864077932) (lf 208914994790460) (lf 208914994790460)) (lf 107214598111286))) (node (node (node (lf 10268778631) (lf 7896017195049270280216) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 117654187327564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14564376728) (lf 1107975676205760544) (lf 14564376728) (lf 14564376728)) (lf 3293511)) (node (node (lf 100615582834835) (lf 819741998432305182) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107859607) (lf 1130512368188047382) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 9003056033251550101540) (lf 7047258181) (lf 7047258181)) (lf 3506559)) (node (node (lf 1297089473536073758) (lf 7084360466799689891884) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1466539) (lf 1130533261996294212) (lf 1466539) (lf 1466539)) (node (lf 1958125) (lf 9003074058645175894072) (lf 1958125) (lf 1958125)) (lf 783720904101576748)) (node (node (lf 31339370061833) (lf 819754093060210740) (lf 31339370061833) (lf 31339370061833)) (node (lf 15302435010) (lf 972885280778911752) (lf 15302435010) (lf 15302435010)) (lf 3547567) (lf 963877535526600768))))) (node (node (node (node (node (lf 1138821) (lf 13086916680) (lf 1138821) (lf 1138821)) (node (lf 101716168335525) (lf 819754094670823476) (lf 101716168335525) (lf 101716168335525)) (node (lf 47834058006599) (lf 1098997065461956616) (lf 47834058006599) (lf 47834058006599)) (lf 3490059)) (node (node (lf 11342651529) (lf 819738700300075032) (lf 11342651529) (lf 11342651529)) (node (lf 8781505959233624260750) (lf 138005084799003) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778323) (lf 1044926379994693664) (lf 778323) (lf 778323)) (lf 3440973)) (node (node (lf 100615582834823) (lf 819742000042917918) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968320663) (lf 1130537656955863062) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564517) (lf 1153056755543883812) (lf 7852564517) (lf 7852564517)) (lf 756694357796782104)) (node (node (lf 1400995) (lf 7896017206044386557996) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 140754334285892) (lf 4362575917) (lf 4362575917)) (node (lf 1941737) (lf 972886384317087812) (lf 1941737) (lf 1941737)) (lf 878301994438541356))) (node (node (node (lf 4630585349) (lf 117653516222531) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 98962489638964) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 972886380558991372) (lf 59928551710789) (lf 59928551710789)) (lf 3277089)) (node (node (lf 11610988677) (lf 83569326784536) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 1130534357481406472) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1107993268392067104) (lf 1810525) (lf 1810525)) (lf 3440987)) (node (node (lf 13745439023113) (lf 86867861684254) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655849) (lf 137999715532836) (lf 3825655849) (lf 3825655849)) (node (lf 7047274535) (lf 140751985229862) (lf 7047274535) (lf 7047274535)) (lf 89620398997528)) (node (node (lf 6641602578041397330052) (lf 94563637723180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 1130534363923857512) (lf 4228309039) (lf 4228309039)) (node (lf 134706416615604) (lf 1098997069622706246) (lf 134706416615604) (lf 134706416615604)) (lf 819750800632234030))) (node (node (node (lf 1105927) (lf 756688305516773400) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 100061195911222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12544308438262509879364) (lf 972886380693209102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3359023)) (node (node (lf 1155209) (lf 6420241643651337650206) (lf 1155209) (lf 1155209)) (node (lf 101716973625493) (lf 1130537656284774412) (lf 101716973625493) (lf 101716973625493)) (node (lf 6375989279) (lf 1108016358136594464) (lf 6375989279) (lf 6375989279)) (lf 3195245)) (node (node (lf 119307280490633) (lf 819747495990444072) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115288719529) (lf 1130537658029604902) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076870068535266164902) (lf 118760543928368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 107212987498526)) (node (node (lf 127005875314855) (lf 810743596881182766) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953509409) (lf 9002686722688942260232) (lf 35737953509409) (lf 35737953509409)) (node (lf 1112522164304265398) (lf 1108016364713328750) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 98961147322420))) (node (node (node (lf 13355835527) (lf 783709903146827800) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 963875879145603136) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804116066455) (lf 1098960780235505686) (lf 135804116066455) (lf 135804116066455)) (lf 3375425)) (node (node (lf 12147925125) (lf 783713202218582046) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508503) (lf 1130512368053829652) (lf 65424767508503) (lf 65424767508503)) (node (lf 1892547) (lf 1107975676205858852) (lf 1892547) (lf 1892547)) (lf 3391869)) (node (node (lf 86441664369572064459407374) (lf 963862685006020648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516139) (lf 138003206307896) (lf 516139) (lf 516139)) (node (lf 7449960527) (lf 972885284000137272) (lf 7449960527) (lf 7449960527)) (lf 864783498371137576)) (node (node (lf 26940786663433) (lf 95662746730542) (lf 26940786663433) (lf 26940786663433)) (node (lf 614467) (lf 1153012773199069192) (lf 614467) (lf 614467)) (lf 210014640652350) (lf 100062001127478)))) (node (node (node (node (lf 1204359) (lf 6443040835) (lf 1204359) (lf 1204359)) (node (lf 128105521160359) (lf 864790090139303988) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023044231) (lf 9003074032256896827400) (lf 127008023044231) (lf 127008023044231)) (lf 3293453)) (node (node (lf 9597722763) (lf 864774696171208728) (lf 9597722763) (lf 9597722763)) (node (lf 35737416605737) (lf 1130485978969063432) (lf 35737416605737) (lf 35737416605737)) (node (lf 614427) (lf 14495907872) (lf 614427) (lf 614427)) (lf 3440975)) (node (node (lf 118208171532435) (lf 864777995511398430) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 137999849668640) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638241477) (lf 1098969576328527910) (lf 15638241477) (lf 15638241477)) (lf 783709902542848024)) (node (node (lf 55528894341157) (lf 819749695282135084) (lf 55528894341157) (lf 55528894341157)) (node (lf 499757) (lf 1130533262130511942) (lf 499757) (lf 499757)) (node (lf 7986913395) (lf 1071975471724216388) (lf 7986913395) (lf 7986913395)) (lf 107213927022636))) (node (node (node (lf 4630683653) (lf 6346391613663047041048) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 864791189248278582) (lf 11611234443) (lf 11611234443)) (node (lf 12249124504285601153036) (lf 9076861010750892507148) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3309861)) (node (node (lf 9961593105864873598982) (lf 963853888913047576) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 29140480991253) (lf 140754333794312) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820749) (lf 1107994367903711264) (lf 6241820749) (lf 6241820749)) (lf 3440993)) (node (node (lf 18143619751945) (lf 6641602578033813061672) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543157) (lf 1130531060825522212) (lf 4362543157) (lf 4362543157)) (node (lf 7986798631) (lf 1153052357631524902) (lf 7986798631) (lf 7986798631)) (lf 774708756708950046)) (node (node (lf 8412526040113556504708) (lf 963864884029276204) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516143) (lf 1130534364192292972) (lf 516143) (lf 516143)) (node (lf 2023543) (lf 1153051260267364422) (lf 2023543) (lf 2023543)) (lf 95662612439086))) (node (node (node (lf 4764803079) (lf 6641602569237720039448) (lf 4764803079) (lf 4764803079)) (node (lf 130304812884133) (lf 100062001266742) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726246480931749908) (lf 140751985033230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244337)) (node (node (lf 10134659219) (lf 774706002158518302) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 1130494775464869902) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585320401457348640) (lf 140753998102560) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3244399)) (node (node (lf 972878684850651272) (lf 7896026211044618059816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288703129) (lf 138001863180336) (lf 106115288703129) (lf 106115288703129)) (node (lf 15638257833) (lf 129756868476976) (lf 15638257833) (lf 15638257833)) (lf 107212987547678)) (node (node (lf 127005875298439) (lf 819750794927980590) (lf 127005875298439) (lf 127005875298439)) (node (lf 11806208975238511067168) (lf 891787497707929608) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7852597305) (lf 140753998905462) (lf 7852597305) (lf 7852597305)) (lf 963869282075697204))) (node (node (node (lf 1122313) (lf 783709904489005080) (lf 1122313) (lf 1122313)) (node (lf 91276186993368266130636814) (lf 6443089992) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076770979996205891734) (lf 1153049058022850582) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522881)) (node (node (lf 17044108140551) (lf 7084360459103108497438) (lf 17044108140551) (lf 17044108140551)) (node (lf 93694038668630720082395158) (lf 1130534358286712852) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925283) (lf 972885282657959972) (lf 1925283) (lf 1925283)) (lf 3506557)) (node (node (lf 122058542669966) (lf 6641611587432091074604) (lf 122058542669966) (lf 122058542669966)) (node (lf 1564861) (lf 1130537659237564472) (lf 1564861) (lf 1564861)) (node (lf 7449731119) (lf 972886383511781432) (lf 7449731119) (lf 7449731119)) (lf 92369916100648)) (node (node (lf 57727112241161) (lf 95663149400110) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728707) (lf 118756382998536) (lf 1728707) (lf 1728707)) (lf 2105536) (lf 107215269232704)))) (node (node (node (node (lf 1335435) (lf 13086916684) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 98961281613876) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 1153055654153191432) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 3277079)) (node (node (lf 42334217674763) (lf 7896071238244798824472) (lf 42334217674763) (lf 42334217674763)) (node (lf 1369129474381430824) (lf 137997836484616) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1810635) (lf 135247849455648) (lf 1810635) (lf 1810635)) (lf 3424597)) (node (node (lf 118209782210711) (lf 86867056328734) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558581) (lf 14495776795) (lf 35737953558581) (lf 35737953558581)) (node (lf 15906676901) (lf 8560118003799113007142) (lf 15906676901) (lf 15906676901)) (lf 878307490654584856)) (node (node (lf 88255274414891845003001860) (lf 819749696624312364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 140754334302278) (lf 12685058221) (lf 12685058221)) (node (lf 2007157) (lf 1153049061109858372) (lf 2007157) (lf 2007157)) (lf 94563637682220))) (node (node (node (lf 11074084997) (lf 7084261376612771282968) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 100060658991158) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 9002749776382260445198) (lf 61028197523471) (lf 61028197523471)) (lf 3227943)) (node (node (lf 11745222791) (lf 6420223629252828135454) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 1130493675819008012) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338135) (lf 135254426697760) (lf 6510338135) (lf 6510338135)) (lf 3195235)) (node (node (lf 10330428900450345598996) (lf 6715398561528040243240) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953443865) (lf 137999849750566) (lf 35737953443865) (lf 35737953443865)) (node (lf 15638257863) (lf 1098979471933243440) (lf 15638257863) (lf 15638257863)) (lf 810737553727979550)) (node (node (lf 88859811120685952419553314) (lf 963864884700430380) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 1130537662861443182) (lf 12953575583) (lf 12953575583)) (node (lf 974903) (lf 1062977069904658536) (lf 974903) (lf 974903)) (lf 95663954616366))) (node (node (node (lf 2617434119) (lf 774702703892070424) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 105559559307328) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 47834326425623) (lf 1107966880112705556) (lf 47834326425623) (lf 47834326425623)) (lf 3424565)) (node (node (lf 1220629) (lf 7895981169550786134046) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 138003205963790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 827459) (lf 9002758795676143108132) (lf 827459) (lf 827459)) (lf 3252619)) (node (node (lf 14765162636) (lf 864783493874843688) (lf 14765162636) (lf 14765162636)) (node (lf 864792845495992488) (lf 138004547862576) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 16040960235) (lf 17181638704) (lf 16040960235) (lf 16040960235)) (lf 89620801650718)) (node (node (lf 8486322021408760414342) (lf 864786791067549742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304824) (lf 738665108900970504) (lf 106115624304824) (lf 106115624304824)) (node (lf 2056435) (lf 1153056760107286632) (lf 2056435) (lf 2056435)) (lf 107214464090164))) (node (node (node (lf 79791760605869319544422404) (lf 810731500911099928) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 6443089996) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564376728) (lf 90163174998048) (lf 14564376728) (lf 14564376728)) (lf 3293509)) (node (node (lf 47832447049751) (lf 810734799982854174) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 137998776008726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 1062968270321975332) (lf 1876069) (lf 1876069)) (lf 3408255)) (node (node (lf 53330676293663) (lf 7895990184446622285868) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564851) (lf 118760409694235) (lf 1564851) (lf 1564851)) (node (lf 131407344877742) (lf 1044953873154637880) (lf 131407344877742) (lf 131407344877742)) (lf 92365419511843)) (node (node (lf 31338833158153) (lf 95663954755630) (lf 31338833158153) (lf 31338833158153)) (node (lf 46734412128261) (lf 7231952413996934955016) (lf 46734412128261) (lf 46734412128261)) (lf 3350935) (lf 105558753960000)))) (node (node (node (node (lf 7158066364012550996100) (lf 13087014988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 98961684283444) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 9002749775282748817420) (lf 57729259986953) (lf 57729259986953)) (lf 3408159)) (node (node (lf 11610988683) (lf 83569326751768) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 118756382826504) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 140749836845088) (lf 2056415) (lf 2056415)) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 963857187447865374) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 138005084799008) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892455) (lf 1044953871946678310) (lf 1892455) (lf 1892455)) (lf 83568521404440)) (node (node (lf 99517145063557) (lf 864785692092792876) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592311) (lf 138005085618292) (lf 4362592311) (lf 4362592311)) (node (lf 958517) (lf 1153055658179723332) (lf 958517) (lf 958517)) (lf 94564442988588))) (node (node (node (lf 13221601413) (lf 711652309645639704) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 100060793241654) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644899552838074382) (lf 1098956382188994574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3375401)) (node (node (lf 783713206178758790) (lf 756691603917439006) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593222676) (lf 138003205947404) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6376054863) (lf 140753058463776) (lf 6376054863) (lf 6376054863)) (lf 3211625)) (node (node (lf 101715094462601) (lf 783718700582027304) (lf 101715094462601) (lf 101715094462601)) (node (lf 94298575369917379513745432) (lf 138003206160422) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16040911015) (lf 118760409694256) (lf 16040911015) (lf 16040911015)) (lf 864780749256523806)) (node (node (lf 100617059377319) (lf 810743595539005486) (lf 100617059377319) (lf 100617059377319)) (node (lf 864796144030826654) (lf 1130538762775740532) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805928259798) (lf 140753059381352) (lf 135805928259798) (lf 135805928259798)) (lf 864790088998453300))) (node (node (node (lf 11208302727) (lf 774702705234247704) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 105559559340096) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 8707601875600417259542) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3359035)) (node (node (lf 12147925139) (lf 7084333437505344225310) (lf 12147925139) (lf 12147925139)) (node (lf 31339772796967) (lf 140754333843470) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 891802890870849572) (lf 1876163) (lf 1876163)) (lf 3449251)) (node (node (lf 1302559) (lf 963862685005971496) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 138005219033136) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15906726061) (lf 140753461166128) (lf 15906726061) (lf 15906726061)) (lf 783718705078321192)) (node (node (lf 31338833174565) (lf 864786792409727022) (lf 31338833174565) (lf 31338833174565)) (node (lf 140750441922744) (lf 6789149491433807593480) (lf 140750441922744) (lf 140750441922744)) (node (lf 208914994659388) (lf 1153056760375722092) (lf 208914994659388) (lf 208914994659388)) (lf 100060658950198))) (node (node (node (lf 11342520455) (lf 810731502253277208) (lf 11342520455) (lf 11342520455)) (node (lf 1071961176664260774) (lf 117653516222542) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777816) (lf 140748494503968) (lf 1777816) (lf 1777816)) (lf 3342663)) (node (node (lf 118207768879251) (lf 819741998700740638) (lf 118207768879251) (lf 118207768879251)) (node (lf 135802102669479) (lf 138003206029334) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 1153049058962374692) (lf 7047258149) (lf 7047258149)) (lf 3539327)) (node (node (lf 303139) (lf 810742495758942252) (lf 303139) (lf 303139)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371)) (node (lf 17248936169) (lf 9076861034940148318264) (lf 17248936169) (lf 17248936169)) (lf 783720897659125804)) (node (node (lf 57728186064937) (lf 819754093328646196) (lf 57728186064937) (lf 57728186064937)) (node (lf 13222035588) (lf 1153029265873731592) (lf 13222035588) (lf 13222035588)) (lf 3178761) (lf 105564055797824))))))
set_option maxRecDepth 524288 in
private def p25812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac72643fb87c60fea0ddc18103753c2e0c085271e153bde0c08f2504da3bda0ecc069030a0c1c0ec449b8302126a34fc69f0dbe1a9a79dc4fd0a42153279cc02700e93c1e2a18f069e6f150c2df46038d861aa430180748d8b1814362854c9e6b052423d4f33828a3ca2798cebb00e53cbe31e84d90cca1aea784c06b1e111b8e29b841587da018420a46d78aaa15c2363c6e30d8d184637086108d9f1b5c3674f2d84821404214855c81f3013c09380cb01f13cae319829281f30bb422c80f91df5192e0c0864a828f051c794c03501111b4e2b8863d0cca1b4a793c50f1df9197e37a865f06d93be60c081e71df13c96294843708113c8e1db81689e4311144a14f1f85c63bea78ec5910b8110460c284109e3704e40444ef58726094a2fac00308163bd42fa4f1989963c5e1db816e88070fac2014f15872a0552789c37d04f9192e0dc82970c67192c3194f1189ba16fa787c3b306120dc41eb4f0d8a72084403d4f0b85c606ea200c3eb007e100203cc18100f115762aa855c9e1314dc7324ef387ca0bb47748efb1d933bcc33e4e7987da14d473c4eaf9d5e000235bc6e30d6e13620ebc18503ad01ee287855280f314bc764400180f2000403d4f0785fe075a782c3e3004e0fea781c13b1ce13bf61f58efc9e03060429782ed03750cfe1e3833e9dff16442df4efd8086100a77dc1810a6206ea73ec5391cf93be613181b89def19f477981b89c0700140098e028cf319e409686e10bfe01da77ac6650cfd3bce354863a9d4314ec2e384eb0aed126e13281b888e30fb4750446f88de126c2384ef180da3972777c5191d453bb61f58e029dd70bb430b4ee98a5a11642054ee78d8601dc772c6a90c05105e0a0805d01110c462a08061082d0c3e187837706213b8e28685529d2705fc74946178302185a770c18104c606e405686138c6e1b5c3094edf8012001408d4e45830207ac0dc8ebb00ed185e2938057037503e607c86390da2185a16dc06708290b5e16d837105ad10460368e4482431184208411d8242003c08e45ad830600f40d345a98b5a13742d44edd8dda190e36a86429db714740d74ed981aa007a76bc3b906111b1633286c4832b05fc014824303293b5606780e88b8b033c047801e8b87170c27285c483b3150c0ec4ed386f20952768c39b04a93b3e1b9837907b919c637f866386da19c433142f385e61be432dc6df0cb53b362e085bf060e11aa765c187045e007a758c04f1d613b2617281ba9d8f0ed41eb4ec5802213d2761c53108130f942044ec187ca016c2054ebf830a14fc27a4ebd830204a4176807303763aee6ff85fe9d73083429f805f03a93ade03a862b8c561b8c300464f8dae193a75ac54d03723ace6ff86bc8c971b843254eb187ca102403a8eaf8cf21b842ff4ead8b922c7a755c5c916bd3aa62ce89429d4f111c752c6eb0d2f1b7c34b4ea387d63a8601c84028b2b13d42eb859509493a7e1d083c89d3b1bac36ec5d30bf317e436e4e9b895a176a1fcc3e307f131e6370867898eb3a6c63a8c8703ba31e263ac1f503d231d274dcc771922078c6404e9985ca251a74bc17f03293a561c685dc9d270ac427f802d032d3a4621284ab085938161dd8e049d1f05441d480f102c53a360a883ad01560592739c3a11ce53a2e2da85e49d130e3c2ad85e08cdb1ac4359866c9d0f12a426646219c7e18821f0c183006e146c164821303590f7e1f0836f07bd3a1602183fe883301ac20c4e8389a217ac740c6f30d55186e36f861a88330fb42338541083139fe28783fc9cfb061417e820f03ad39ee27f81949ccb0fb47324e7988c2105a73bc2a7070539d62e68d249ce70e241e64e71819e047a32ec6d10cb9104e1f684129cdf08b412946cb8dc21b2a736cadb094939ae28e8045080119de35486769cd31b8c315441388c6104a733c5371cbd3996231841681a303441c14631819e010416780e88bef17dc3184e63894a0dd40ae4e6187da104a72fc3ed082939761f68e5c9caf066c00f461d9cae18726fdc56505051a466fd86909cbb151420a4e5b830a076272cc0cf0235395e37a86aa9cab13ac2d34e53845a0a0a728c3ed0831393e72184d09c9b0fb42a284189c9706142a281d89c930e541ee460b8dae182a346c6f50d19391e2c885a48ceb1b8c33a4e458a8a075a34dc6f50d3517ee2fd86909c871b9c3564e418d361bd437246a18d661a8271fc5f90d3d38f61ca815a9c77167c1c685de9c730c5471bc39507ad38d637985e89c67195c36f86ea9c6308b413f4e2f89b61702716c53b0b8138ae37986e49c530e4c1eb4e2786a60f5a712c34f1bd1388e0c381890705387e70f83ca9c4308b412c4e1f9bce17aa70ec5c91965386e70583ca9c33382c1e44e1783320e5c12946558dd2195270ac44108bd384e14f8e11845a0e5c1c14e0f81ae04da706c32f0b3e0f242ee8e0b8dce19a2704c39901c60562703c15b02ae0e640744e05820605b2701c519080538063148dff8dc218ca6fec6ff0cdf0f242fec5fd0cdd37ee36a86fa9bf317ac139c2731bef1bec324c6d50c9137d626485ea8c8f1bd43234df3819e007a373c6e90dcd37c63338def8dea18726f6c6fd0c471acc31146f38dea1bca6f5c34d1bd30e441eb4de78de61bd433344d58736056a1e8c4b909a10f3e1e88361079d134e26a848109a5) (q (ReplayFast.packedGroup 6 0x30bc62d80ad1a023574638c4ff0a42032c7b34c11809201d214bc0cf058e03a2056c0ad1dca1b0c6cc40ad852e31c40568c111b8201340278d2b1eda36b26e0cc5b015a30446298c2f00420a5403a429798b602b46088c53185e008414a804b052e3b943618dc11a02366662d8dd91766374429082950a9a184c27b8ddb1b310a5e14b80768d8b1b1403a4dc19766374427f80ad1822012c62d8c53185e008414a80750c0239a47b38d5c98b72ecc6e88dc118e23dd468084ff18b53dd60568c11176637442108e6b1b31376e02284029b832ecc6e880ad1822107c6d684131b81316e6298c2f015a304401082950096316c14b807298b702b46088bb31ba210846cc8c53185e008414a86011cd2065c1fe8e850a32316c15b8dda98a72ecc6e880ad1822314c2108d991ee300fc1ff4f6d9b823cf62318f3c98a73db414a80ad1822030c629804900ea37645d98dd10a420a5477286c30c2615346cc84f708013db60568c11004e36640128d011e8314742004f218a1e1002776c0431dd9126e295849a9ccf0b1c0d64e5d80da399a661c2b3198535fe29b82da9987141c0cb46e1853e0c32360c2e3128d194675d81b88c2b14dc2a946118a72154a16bc54503a90a5e0948cc2852b02b46088d5d04022ecc6e8417b80be0222056c0c7015a076c0bd8d7f041a34ac6ae82d718e2015c10c8dd10a4e084c6808c2f005208f435286291bfe3bcc14b40ad85ae31c46178dc102f635fc0a58d5d018a314c661808b00a20584308800500c2017c6d68d2b04c614c405686e10c2a07740f4863b0ca234046e881bd0a220b740d5835d046e0f0414a46119b8205ec6bf814b1986031462982d718e230bc6ae8f330112316c01b81250006340216bcc2f1b820b5c7a08d990056357420b80371a023db411e85091ece18b43058f7085af05ec6bf8d5d03b6084c10c820d1a02374469584ff1ece18a46ff8e8b052f0314629417b976637442e78ddb1dde366414b8dad083605ea14bc2d71a56017c72e417b818a314c6e88ddf0c2235740ff817b19860f1c2c1854d1bb21b04133829685af37446ae81ff018a314c66183c71ed505ee0bd8dd10a42149416b417b8a3e35740bd81db03e2154c2888d009767162c6ef417b82f634ac298852b05af36b47a58dd882f7370428f83151766017c786821102f636640a38ee31a02316c16b8ddb05623c827b3c029047a3a5a72fc05705c606ea313c4631d99184627e84fb1b323bbc6ed460f8a3606b2306c29f07720c32304c49308d9135e26d8e5e82ff03fc06a417b842e00dc02f8f66819739a435f854c80070584045823d005201440bf80cb01321824306860f0c22000c313862f015a135c0bd828d1d2d3dce316860b01313dc606280990116314a7b7c05b0a62126a7b6c1f503ba07c46e88d2b1cfa35fa7b5c05304c6149c3254f6986de05527b3c5390a223d960eb81d5035a384c0d54f6387260f5c7b0c37904b13d7e33885e69ebb14740d54f5b806e069a7acc52703de06e213dc27b0a7e396a68ac27b1a293d5e1dd830c9eab0d241eb4f53899e17c43564f518b6a22aa7a2ccdb0b9a339a78fc3b707b93c2e1b9815a9df3015c7854ef78a0a0fea779c26303713b2601c8ec89dd314d42a94ee1872a0562675c2a101a9334e29a8efe99a333446758cd303d2336a766c0611cc13b262878402894b2cac2524ebd8926055a75ac61309fa00bc35f867507f53a2e02982630a4e06e2309c4fd0a9902be02982630372184c0574e7b9d923bea73ac3b9061539161da8e3699ab026c00f4cd199a2338c0f28cd499a307b40ff8cd09a2b14fc0ea46f58a863b32374c04b1d791b860298ee08dbf013472246d58a4e3ad2368c4f91e891aee2948ef68d7339d468a46b3809a3be2358c05b1de51aa61f28ee88d4f016c78f46a582fe39ea351c4c11d1505960a88164832705fc0c9419182fe06420cbc17f032d059e0a8816682c705440b141bd830206f20dac1810369102e1f2840a837306040dc41b7830206da206c3e508190236359808c8d171acc35846658d661a2a302c6650c0917ce35485f28cfb1aa433e46158d521852307c6a90c1d1a2636a86888c831b5432046818dbe1a0232bc6df0cad17c637485f086db1ba41b646858dd21a12303c6f50c0d196637a86588c4f1b4431340038dc2000a26cc6bb09b1198635c84d889231a9c24846078d4612422f8c6a509210db6330836c811b181c04640038be2000a2f9c5f300053c9602a8f249df7016c77d42db87da0b6a76dc1831db53ae60c28eb8832b140c0ca4ec380b63b0a746c4c71d193a4e0fc8e929d0b0fac7424f4f876a38a2209c06b082539fe1f58e7e9ccb01ac7324235830e08d20eac18503a9074e0c281d2835f060c0d741ad830606b20d4c183035106ae0c181aa83a306140e843ff87d60ffa155c1890555069e0c181a687fb0fac1fe4e7d80d239f2725c06d1c9539ae1f58e6a9e9b0df41bc830a84bb03ec00f425784ae0dcc12e4eb583d23ad27a5c0611e9314f472f431187da11841884f478a2a1002709c3b91c250a5e32782969e0f017c1068f068c7b199431e4f4583fe1532785c1ed1e153d0e17c83829d6b06041328eb49d673acc2a64f418072105a741c4bb1d051a7e248869f08bd3c1e0c28f06824315040904f3f8d5a1a5637486949e7b) (ReplayFast.packedGroup 6 0x23f20c7c2bd119e0e1c48b8fb50de217f437586570b3a404c156832f0b52063c1e49017073e22f447e834b1a6d063e48b859d057a233c1c38fb50dd617e419785d30b5e175429182ad0b52195c372901305160f0c147823911c222f4043818f05720a6c14e88fd037e0d2c73a418f917a1524091818b031e08942a6834b0d8623f4772829d00022aa432f423986d608e415c5017870e0cac0c685a307920d9415c50158b3a174a809c83902f22462808c69708953ede0e58ed687b716a46e642bd857a0f6c7db455f8ac2157c27a500f874a28ae2608a2aa01b16d47c0c3a50bd10f6e1c4839b1f02029448b8919094e05542ce80d707b6177a804c32b1d3d3d561d98f549f6f0af44848fb7094e246448b89090976403480788f11fbe4022807cde91f3623f2806c4bb20173f7437e5009871a168c2ef4ff58d42117a7f6c34707ad3f4e35586f3141312ec7cd43db8dd61bbc34b868b0896121c26642bd9fa60f6c15e888f14a6295c7f484bd141129561cd80a502aa036c070807d010e3b2c4f14a09941229542d1838d095e3f7c2ef4fbf876228aa04ec0a3013a007a4a9c1990435203628a8402857b254c1ed8fd305790c3e70c85de857b0e6c0bb83a302a23fb4052889f02b6055424c84a701ae038c07080db14e20e2450a85a30bbe1b943758def0de6191c32b880d078e0cac18b8961147a021c06480a9061e197c15e82271f7d0c3e1cd836b05363fd41c183b913ca09bc26485e90362059c2d780eb061d3fd61bc8ecb020e38360e28308901b0e242ef86f10bfa1bac32b880d05760afc1e4829b053a062c51e82531c1a0de476589e5020e0a3418481c512c1254e7e9831512a63fd40bb80a5113e0e6c0ad815514e2129c06b80e3142a401e14e85a30575401637286f3200713247cd4f938962174c7c985dea0030f2433386f31f313ffe1e48ffd9c1617827c6cf8d08553fee212842a9feb0f6c7e9888f1fea284c7f4c3971fd13fe626180f71fef16e470a4fe787363f9a7fac3db1fa6223c4a983150736294c52a84af014a055406b80e314123fce14e82ba9fe306c417842bb871a0aea7f7c0a50191254e7e983db12a5383611683b904a6027400f81cb016e09f26a1c0c704b128ae2da85e892a70e6c4a9888f02ee227a4a9c9531c1a05dc6a18a2a9c1b28f46a1c34b068a278a4a9c22d12a628f452b80a513ca0d2c1a283a302aa258450a8a7114da16a4742828d070a16746118d43085238324a9cfed02ee28ac1a58345014a254c50481550b3e16a407080db029205146a98c071d9603240f380651a453fb63f581771021278e05289e29ba70544256838d0cbe1b9471d49e382aa096412980e1137b145c0d642bb8576195c37585de913b038c16a46dd83320b4a26ec3931f450f6e44e839309ba0f6c1ee83df06f20d3c18a86dd147a27f425680a5071a167c71d815504a61bac06b818b0cae0afa36ec315099216dc7cd86f914261b7226ec89d072626f41a4834f06a616a40528155027605240a280e10192160c2c5858904b2388412b822f035a02fc27b84dd09b6011c03380650b8211bc50989e31bc234c46b086d51ba53f962d085d2937b3fb426483b107260f5c1d98f4f137a3f9437286f30bd63e6c51cc56f14713f965098fe514e23f3c50a4fe59fca3a6a7f6c3931fd13fae0d982f09fd3038c7f3c0a502a93f962ac8fe3814a3d8a7edc29d0b6e06cc178865b0df23e6a4f1c5b50b6e28ea4dec9bd13c6272c7d48fce942716742cf8a12913b3f4c1c984c9113e3e0405284a7113a3f6c1eb83150b3a3ebc4418de910ea3f8671d8fdf8dde3f7634584cc9f5f16dc7d78f9a9fb70e4c1bc83b304b2220c2ac8fd99f36167437b86e71d353f4e0b981750736295c7c080a5094e055453884c91fa60f5c1d98a3d1faf0ca47e84fd381ae3f5c7e98a3c9faf0c5453881231bd20d1c50a85a908fe25842d1838d1c761bac6a986570bf20afc7eac1f50ba93f4e264831514e23f462db8f9b0b3a3eba7e7c4b11c753f362ce85da85970b2c2d44fcb80d639627e4c39b1f013f1e76e82449f8b0ec42f48fc39bda05927e0c4c5084a1a427dfc18b04a53ef62b785ea9f771bdc7dcc6e71c753ede1c98f808d2317ac348843c9f6b12c42ce85de9f67042400f4fb19c56177a7d7c5d31f5b17e437c4fab9d123ea67158f9a9f4f199437e4fa58d2e111a7d1c3b507b93e7e7cf86529f4316f42f44f9f8de63e6a7cec4c51f370eac7ccc5b70bd13e5e1a983de9f2b02e41414f938bf21baa7c8c08701911a8635086fc9f1f150420a4f8d8cca1bba7c5c51b03513e263758f878bf217527c2cc4b196605846354f838dda1a242174f81814a056a6e2c56f1b8937a61d983411bd13dfe02081a69efb0ec40b385e91ef703ac7bcc5af06193dde0df827c9eeb14440d44f6d8352069c26d800503a93bde0358e6087b70ecc1a483da9d6f14247b34df38a2200dc0d54ddf809201ca6edc0631be5376629881b8889f181c349844e9ba33adc7b3427b80ca09ea6e0c0251d6e314a6d6c0671e9136662228ef69abb13ec2a64d1580ca3452695c03d03550ac615881909a0301a417e81d6859f010428d82cf0359316e34e845a98a713fc7b34c2f87663892056c0ad0b06377a5d9c525083e009427f86c4852b009c03b40ad9bb20a545d98dd118a6))) (q (ReplayFast.packedGroup 6 0x3dda833c10307760c22832c16f0199418e1be837103320952830c3891f690bde22a85f084a300f412881ae85eb0bdc1b282f49eb301347ac505f80ba033c09c811ea0bb11842e1505b856e065a1fec51507f9416622282b712853ace75981b8a0af0d4c10d46bb80b61aea82ac0310a123a5a762c0131d89414e06c8196a0a314c4359504f9c9e1782826c03d0a2e09440d5504b81520322374c52f0dd1412628c83fc881310742045047840604b4000504583c201d2821c4c902c9410600280bea07f13e40f7854ca07b019405f503b9be20f2a16bc06d05ad40e626490031bda3a3a81bcc5305271934149503584ca3cac24d4ea38a2a3a8a819cc5309fe032a158c62b05613cc60268f31093540c6700849aa05f02fc0644bb3809e2eca816c05b0da9314e0fa8c52a053013c20545578aae3afa810c2ff0b81184628786108c5718ac0394003824a000a364c04b024e01ca362c04f09f2080420f85250d8919de364867707f11936734864ca03b12f42fa4fe584ce0a4a7efc53903a93f76132852b009a0a4c7edc63303713efe230830c9cdb09947364fb387460f2a7d6c1f501961a920d4c2c903513e7e0df834b04453e0e0c3818504f93d361ba815a9d13043c08a801e9c6711fc2374dfb838e087a6e9c233050534e625d8a091d02133a51bc3bb0996045c0b6499989ca245626d85aa913f0eec0818168901f132c082816a9017132c082816c8e0b0ebc2b78df88c3b0eec08981688beb059415ec61d099d074e0bb8704831f06fc14040cd83a603340c78285857a0a12217c4b31f060d9a15ec17502ee223a142ca5702e6227a066c1d3031e0af41428177135203340bb809514da10bc2ad838706ce1bb434484b31229091e1c3828b048d10be0bb859d14e103364d48387101e202c1d18a71096229b42ad85f512c2021c06480a914de03341b385a314262852066c425098e054437286ed1bde1a343038689085610bc1fb8097019917d62ad8a71070e0a3c2fa8155073228542d1832b031a0d9c37586ed0cae190c80e45f5870e035c0718a150b460cac0c683671c660afa142c28514a5115e2558fdc8877146c0d7428594ae10ec4cc4281850a0de4140443b897a27f2066c167087610f4066845700b214a42fa4a13873237ea4fec4ab1fbe3a22123c229048d25662618fbe91fb0ee442ac1bf1e9a09fa329c6e71f6917462f48fad065e3f9211dc6f90bd1074e15e818f10aa0e5450985d11eaa074c1ef83dd062a0d3c1ce83b5047628f44b089e5142a13247ed423b847627f20e9cf550ca60ed41e981d3097a0ddc4ac8a37064e23f251bc94713960e3c256833304520a2451b89fd1d12156c07186ed05a2190c0c5824492b33d5432983b507a6074c1bb823b13fa2276071889d02aa0b44050851b035523f64ae8fd90ab625620e9ca3d12c227942db8327051206cc69c8d090a86074a329cf5507ae389418a89fd071608ec51e89610b3e132414e818d1f3e0ae211dc38b0b3e08ec4a384ad031a28dc2ef855b0dd61bb432b864311f908ee2cf84bd07160ea414e8653057206344ae8dd304763f62329d0210ca528e62568e3a8ba31744509c9a9095a12f41ca8f55131a23868058f9a8ba317441ca83531eaa0f5c1bb88e113fb28544fe84bd071e12b47cd8a131f612386071889d02aa0b440c1819f0342169427880870136053c0a6847501fe3eca2e8d029072a409c1a98f5507620e2c51c88e10dee1be432a865b0bf2174251cc9cb095a38ec37286f3147237d2815c44301a940a60a883b109920e541c590271eaa279451e82290ce1409e1da8e26a04b0e547aa502380ca0742808d0110dd537d61d88df4a0431bcc470501f8716063419982be9bf7038c0aa4aa9876a3892338c5b7053a19c42f449178382072c1ad4915885e1094537489b8ba63eb42f448838bda37b40b34855857a063c42a89a9072a29b4264838f0ab612cc2f086e50dd61bb437986570c863e6c51e83b31bd20f5c50a8315068e167c48a896090ab12f40ba8855113612ac2ad838f072a178437286eb0dda1bcc32b86431f36220c1d98de907ae21d418a83470b3e211448ac18d11fb0afc15c80d706d6055404a824891e302a46fd48cf80d20742137c1b304dd063e0c78315122920e67158fb4831f0af4467818f12122aa441c891911e212ec48b86e50de63e6c47e8fab876638da48bc2bd119e0e3c48b48f1895a0e3c1a78353069223c445e88fd053a06342cf8e3b1f5338cc15c4aa99552245648c82bd119e0e3c0c78909095a24541ca855b07ae0ecc25d85e11f5223f2554c2bd119e0e3c0c789091f5623f455486570dd6245e7da89169f570af44678919095a12ec7d5891495530e3c1a08aa911e2407c2cf82bea03f036448b501d848a0dac15c501b872a406606b815495530d041a38aa911e1405e0df827e8ba30a741d5859f063a16dc15c85d105e2062c2a481b10439404e2cf8e949f330d3c1ef4e75895612ec2664aa9831a22f2470c4bb1f311d160c682b886cf156c25985e2849712cc744418f922e404c15e88cf070e1d1c3a28fb50b3a1bac37686f10bf2190c2fe818f11e2038c1cc8155122a025404d80a10ab6092c14583c7051e23842ea88bd0a92021c1a8814d0446053c0e0847501fe007a125c3870496091c0c5836707920c5419182d1053e) (q (ReplayFast.packedGroup 6 0xe946fe8a2a8b5713c426f85aa9d1f05cc7474271851209c222fc45f1c7526f612c8041137909c61148270a28738ac2f0509b8b52441c6b145ad8b5a3dfc0aa5093a136424a89ac51b0b4d441e2cf9134a137441c84d4319863225444a2831712ad067e05380e102a902161a8819f010a086a8a0c18d12ad44fe054889ea23703f488d513d9bfa376289dce0b1d3d44e68028fcea13f132c84f513783de344a87ec3ab21f93dee1dc8f7aa26b16745135133801e03a263bc18d18ed42ee1368d129e3b060479781b684d71bcc85d826a922b0e242f045919b0a360c78e8591122916562a085948bc70e342f15131800e005407450b3877206fc1d884c91dae42cc185512f872a3c7a0cec19d04ad0b7e2a882de9d2b1bac74a418b8316156412b4e8f87623a3a896c1bf077238c270fc3a51c3d0aa62eb82a9070523c66f786f311e144ae2d184b101b20aea541c4c1098a2a0a7f6c3b31fd943f626090fca253060c0c2821c9c4f0edc713512781ea0bca892c3b722470e4c1ee511d874a44727f8c6671de71bcc51542278b6e089a21dc21d0876088a113c3ab063a0a740a884c91f423bcc33886f90152089c32d8ff104f9448629b84f4822f0eec08b511f84fe0d2c1be8ed6a23b0cbc1e5511b854a3b5a85fc34707bd10ee01b843a85e70eac2de82f31bb1419e44f8103217e419a7bdcdef0de63dec1be88f0a23338ac5155117873e0f2a478c3b111e141f61d4907ca22b3eec80151138a1a169a18cc319140e0cac51a431986320c7c508460f807a183a871c5b721c5444627f8196a21f0b5402082d2a21713241d88162a0870ec482150cba196442a886c399113943fe87f803705a1432e85290caa217429451a4e8f879637c4747510987223b1a22fc48308bd441e07a80f1125544162b280a9050143ee87d86e4a20701a41405101830e061413f4edd9dba17727e1cdf5076213247e150ff85a243bc0d550fd8b7a17b287dc6f321f615946fa50fb875205446f786f320860bac054865f044e0a0a089c113021a007a87cd0f700d209f2175c3ab09923e8417581628547175c15150f7850609f429f81d69c5f164471785a4a1eb1a8422d50b78732039c85b50f3870e0f3240dc81b103e007a7fac4c10b7a376422080f51fe943c67158f5e9a5743bc69582d09ef713241d88def0de63dea877c2d10a360b52706c3bb1c19420614f9080a1db0e3c7da426b874e1bcc32c826b0cbd045e265811702e143ae2a085c0a18b150c2e041f983f2343285fd0cf0619112e243869508951a462628690a14742fc87589569f6f041c7db4ed3a146255c19e889887b33b4c1ec41e197ea344c0f08ce883470e5c0d190c4a1d70c9c19e888ca16716bc07590b2a1d307f410081e71a2d439e60681f517b5439624c9074a1c716d452850c78762431a870cbe717ea07a460650df853e0c2286ec16d00c605ba86dc39701ce029c0aa4c938dca1bcc6ec4c31990230c41368c92a1b3435c54c81ff1545435e54b8b4d04062d5286ac5a505a50b7e2a784f484d30b7c13450d38b4a0b62868c4791b9d433e2a1806503a9433629a85c0a163130c1d88dd901ee42c27afc3af14550b0e161838284d30e9c17282691ebd432e1948898a18f08b413e8e310152159486390428c331a5430c50c980be075a863cded1be938360898e0c834b15840d250c5814e094a861c0eb06253a3e2648e8ea1830e7c19083ca822b04540b550bfa17e0cdc1908950a17f223418f884aa17b0e242ef50bb891617a2135c26b0bcd42e60cc8256a16f067c1684fbd898a3ef285ac5ef193142ce7d090b19bda058a7bdcfa11ef6058a857c189212107360e68e30a0e70e9483948f19bea23c482150ad894e3822118c5d904620e0a839c6e50de241cc841425d82020972847c389211e0f32855c5970db909ae1b5826b05e138461508e10a12f02f484b4f938b3a3e4a854c5a505a9429e06f80e7003d429619d8323111905966f88164a1470ce419d884aa1430e841d188eaa13f3a240b6509d83660c7c68449078646241a84dc8b301ee210a84cc37d06e60b4a84bc0bb003d425606e801ea127223452880f3120d4246150801ea11709fc8458282a11f19a4846c6e720c1422e03281d6a113066410f42a385460e0a81dd03b1d1d421e02f81d085830b041c15085858e095a841c5fd079542061dd8382a0ff190c123507d81ee130c0b1466584663dda322c6650c893d5e14f8f56a0eb0e640ac41a5872e069482dc22d04a915d62b9857509e937460f98dd094ab3fa452a4f3183ce3cc281fc527207d08e61c582389b8307d46e04fd989763f627b5c1e91ed53f1625b8e148a0f141c82d4409809e1022364c0230d913bce2648fc48dbb0e5c36e4c7183ea31c25d9c1fb1765054e0298ef2811b054c0464fa1899241d26ecc3ab1f41366602d8dd88353146c0d4402f805e36621b3c38f06cd3a2e0f48e8a82430fb409046a980b21aa236bc4370a52099c36b42518a2e09427aec0451eb937ce10b8df29c9b01b47264edb808a3b6a83dc3b7101541e625584d0a0ef39ac7a38252a0eb0ec42f44ed7837e3b5a7d0c4c11f4141ce2648def0de6058c17385e8a0e312ec267506f838613d42eb82a31c21070e0e185751c6141b61cb80a51c2612640ae506b86f20dbc12a5069899e3a042f44f778772) (ReplayFast.packedGroup 6 0x3b52447c311167d1ae635c84190d72076c10482131c8e3be46ff85d9111e016c8d589d504ca464e8cc8b9093ab464c1ba837b07ae469c1e389d4a3570e042eb837b04be09fc0db853b05ba171c2328b8a911f082410981db1c8e3be401b8183111e2cf402a8acf23260dd41bd83d7234e0f1c06687eb0162044a447cb3d00aa2b3c8c9837506f60f5c8d383c7235a021c44746b98412084c35c91932356461a8d6c05d024604c4570905f1cb21fac0588e88a357016c8d4c5cd1729469e58a805b161d464e5b2805b16711ae610482130d72464a8d2c5970ab2176a35cc6270d72189c8d2917316e1469631382e51741466e8328b0ea32708240ed8e471bfe466c0db9192a337076c10482131c8e3be42ec825f23362d241328bbb234714f42bb519b8426189c8b951938c4e2cfa8b9c5cd16cd3be66ff8b37169a3be457b85cd16be2d4c188846516a245cc2e14e478426085c8c98b55169a173c5ad851b0b9a391c5af51938d7a084c104821703b60dec1bf918116d22d048c98b8d00b6466c2d786b105ca01e41858b99160218ec0a0867d1d82114c82f8aeb16d20dd41bd83d7163646861e381311101466e10b820903b6084c35e91811682464c5c6853100b62eac8cd81b90c7619f476084532342467629d919ca3432d045d386bb233f031456c519d8bae16fa8cdc217175608245a085d904be09945d391998a7615da8cbc5d90bae060c1f5851d09e9464e10b919317560c445cc5193842e082410983ed16d217642eb837b06fe060c2d7830b139613d428d85cb1751460e12f857693972d04172838106f614f413f8ba704ca272a8c0c5d90946127c24c818323020fb4368851d0b2a460a368c6d116722d8c29386128da30fb42ec84a30bae127c24c81830da2165427a853d232646562e68b82a3273cec8c6c5cd1775462e5d78f3b16f91b4628b851b0da2149c2e78b468da31b442e78bb0a30300dc8c0918b231946465c78589172d46368c7918d0c262d8a8c7c5250a4e2cf28c6c6d10c262df42bd8b86a31717642eb818307d6147427a853b2305462659c91878b9a2d228c1d18316e23bbc2e48b6ea307173c8c151858b9a2e828c1ceef0b9a2efa8c0d18116ca2e4479d85cf16ea3bbc5c951818a4a46045b686d1175e16245de51818a4a3cec2a684f709f2100c8bfcb7d0b122e1a8becea317352b6e7928ad5159e40b456d4f2598f237fc7458b451e4a2cf28bdcb8d16f6107455144fb89fa13ec5c051798a6207740a98e0120a9309611f8e96983b309c20d8c248c9b08fc60e42999d2e193414c4eb38a4e3aca838c3a5095a41c28bbc16d019945d61919116867f009c28083fa825704ac19f460f8592183a773c0270406149477386129e37017401a8f1aa2e345c46d4517385ba3bea8b8cc0b083a3652319c05b04ca126c3198290a28b00848a25045804a41128b7c04d228b079c03a4ec18a623b0233bc429005619dc7965127831a0cc466d43d987260f6284fc3b7213d446e07883a902c5439614e9126a0e30e248388be50d5a1ad437385fd217a172c1e544279d3a42f21b1c59d0966110425b8e870d561ab434a86e7088e177c2ed8363084e181a808c3931ea93f7e7e785a320213ef60328fde82cf0ec40b34d3d875e2f92602cc050842107c69e4f7d875245126a8c34b22352a0e25d8a829a430ebc7de4507805a141a685c4c91ef919c61d5867093c70e6c4f145d1874a1742160c2c721ca0b02626c3ab139130f60ba87429873342c61c8c4d04ca30f2685cd211aa2342a8a9c38f0bbd45460bc8700a13305dc8a94eeda0e6092a6b8cd39131505fe06e817e9a933bb484c4d418a8a13d25fccbf708362fe2602cd41083a3522600cd69083a35c25fed16717e32ff46008c0497c7454460281e917c52fb65f88beb08362fb2728c4db1ca145b61bb836f05a545a6071814ea1b3060c8b450d783de2cda648c3a51d0507f60fe90d699032f2c64881ef190107f686c81fd04022da21f7c3ef09e2139c2e0846883db429c0ac41e583ca07b28b5c3ef09e2139c2e08472a2cf459c6c5841d1b4145a60c382549803106c6005167883e10846c35165895612a44f451638a2e158a0bfc44302fd4586286851105a545460f382011a3d2f7e5ef83fea1d30d342f750698b7231b240bc4ab0952205a5f2c4bb20d12f7e1cc80e7007e05520f2d0e903ca07a40ff8bde83cb43a45f281e517f5453e1cc90af05aa0b4c0c190a6a12b0764234421b8306086a150c4e109de158a0bfc2a102fd343601d90948437061410d49a5806a425404448b7a29e0ce419188b8858b22dc8a842bd885226920b1c4bd057a058a160c2c505812fa625b84ce8a3314642d241ed83da3424686820317b907b68b08bf103da2fa28b0c1ef03d634d28afc2a101ba03528aece6b05b142461cc8e2321220e0a644c26704c63222690c26704c634826a8c26d1aa1456e272915989b616928abc18322ab062486ac4f309c243528a9c1750e29454645d88df0512233270dd0610712386a610cc21048633828a7c8bb064e23ea877c74d04961cca7f5c3a71fd522de87788b7051622d2877c28d051e231a2fac4bd074617d2854d0ef2151452e256914aa29b0e247c9514b871241842f0885b0ab6228a8a4c4b708b5451e1c78972885f156c1c7842ea28b130c07b81669bfb)))) (q (q (ReplayFast.packedGroup 6 0x1ac458085c50c761acc56c80210369171602685c4837306dc10a812b15462dec0138f8f0a562d045aa81db036a18ec772916e836b01342ec81b5175614bc0dc81bb04be15dc29e8b8d1e4a451633f860522dd06d62ec85d70a7638b42bb82dd04be06d27c7c52b036e08540958aa3168201345aa81db174e126c31d8ee51f1e2dec890c02722dd3e3e5a0804d16aa2e9c24d863b0b8b3b948a28f4115810086031802100462b042e28aea8a5706dc10a812b16822d540ed838106f639ac5bd917b17323be413f8ba704ca2d0429583e306f60dfc209812116020c4c5d582ed139e16c42b38bad1e3a14042c48ba49df317641c0837b0a7a36b413e8576901b3d04406825895a308dc8cb804d16aa14f481a8ba68f5b01dc09a8b1a8a9f175c2df85c108a60b7473d41b7836e04ac11141b78a9e06da36fc5b5178506de0c185111d422b443d681b70bb2175c8cb84f50dbe1f762c58b968dbf0dec1bf8ef9004e10747c7830b0dbe0dfc1bd830b0b6e1f72866c5b51cf51b7e5af8b490a621f7419486df178609942bf8bba9f1f3be420e81db0bae16fc2e0845308ca0b7459f8e7b9cf63b0277cc58b170d2b46568812b1df22a8a7b5c4650b7d3be62c58aae9d4317642eb83ed224139662ec84a3093e12645c18b7507da1652723c5cf173d2c4e28e8b098bae169257ec5cf15552b9e29d8aa695bb17248ad8b6e8f5b1eb45b1919715a2153c5b447ad8256088c0958a9915ba2d9420e81830a22153c5a68b390bb20e042eb837b09ea2b9c13f8b6d04ca1eb2573c57f16e52b762ec85d703060fb45688b690a224482568c12b0a92088a565c42907f127562e585a517510a56210829493970fb42ec85d7030613d428d89d51396171c23085d7093e12842e0846c93ab175c5d585c708c22e623f2c41f08422dd20dbc12b0446153c0db46398b6a2742172cb87083a2aba0dbc18306fe0dec184812b044614440a085d90bae465c27a849f09420fb4239837f06f60c240db863905ca2ab45ca841d17050b9617182e505da2be231cca95167a107459d42e38b6a1f920dbc49f09420fb4239837f06f60c243ee88090b7a2dc45a482e3161105062eb90cc8257082410981b70256050431c8f8f13aa0dfc1bd8309093e128423585c293ab0c44735837f06f60c244ea841b16c6175c2e785c122b22e024eac37f06f60c242eb8b650b9e17048ac8b929397173c5df4639842604ac1ba837b07ae17bc233cb730b9a2f0a0a0c1410826084c0a084190c7204aa0a0c12b036e084c10484671cd601741ba837b06fe19740a0846513960c2c1eb8e591596106c5b28b51167a2e5457389d516292b2e1ba837b07ae0dfc1858b8316762d8c5a78ae51626275617291a088cf0dec1bf8467061618e40a0811d1397127c1bd80c502dd18e68c28b6688cf119c32e91970c722d4a32ecb8b08362de231cc4db0a762e2c1c0837b04fe0dd420d8b3f16ce2e745bc82651d4610048be83d71632096455f83c7048225ca233c14108f510361e38f6a8257084c104821703b62da45a08b5508ce2e3402d8531025618e416e82e51756197429d8ba7093618ec33e85c308a6103421b919e8cbb175c32e85c68c732da42eb86390d7238b45d585cb1752223e28d85a48d732d545a0838106f609fc5d38265111d18e65a08b8d0a62016c1bd837f06161ae429d8ba716aa2da458d83c70c711ae62eb85bf0cbb11945cc463984ca192a095c21704122d042338b8d04262da40ed8b010d4e0b8c31c865d16aa2da42eb8b1b02560ab42cf91351751119e10b8b5504122d0410986b908ce2d045b48b0105c60dfc1bd83090702272c6d6827f111d272e5a08b6916020b8c1bf837b06120e044ea46b9842e08245a0821316d20e041bd837f08322eac18582e50d72272c4eac27d111f2d545b4837506f6223a4e5c6b9042e08245a0821316d210645d582e506fe0dec1858b5507020dd46d6827f111f0f5c58d83c713911ae610b8b5504122d04233c26504c62e9c6d68ad8836f084c104821703b60dec1bf8e471bfe06dc5b48b4116aa119c580888f171a1ae41888bab0616272c732488f836e085c0ed8e471bfe084c5b4820916822d542338b0118f2016c2988d991df63b0424d815304be0b7456884531d422e9a35cc217036e2e62233c5d900ae397c171849b0a3e06d48c18ba6836f391c63c8dff042608240ed85d906f60dfc77c846706121ae429381b7111e2bfa0dbce8b0a4e275457c8acb15ba2c241728efb036e2bf41328dad16092b761888afd00b63664760849b04be114c7508b0493ab149c2ec888f80ae397c77581b909362db45b8825f23311ae62338209093e0dec8bb8b0e88cf076c10482131c8e3be48c086bf0cea119c28f852713aa463a233c1db0412084c7238ef91bfe175c35c888f1d1606ec16e8ad115ba150423385c695bb31e40ed8dff093606ec16e81b904be170c2ec84530816464a568c2dd03b6391c6ff849b18f2084c56e8b7115a22db46d68b651e4b16f47604add83b6391c6ff849b18f20dd424c807915ba2eec6d68b951d82114c82f8158911f1ae40ed82090426391c77c8c79111e2cf420584531e4a46748c34f259e4a031456751878412084c8c4488f8412084c59c888f230d275610483ed006e17642eb8183232e13d459d851b03422d1c0178ae10272) (q (ReplayFast.packedGroup 6 0x40228f5c842b175c5bc840f042a2e0a207c5cd0b922d8c2e28b80850f17245db4181825639ac54d41358b922aaa095c3ed0bb20e0425185d7093e0dec24c837f03060f8c09584fd0842163c56e859509ea147c29e8135008e01ac0338061081e2a3c189828715162a545568aa705da09b40c089d1139e06f42b385bb1e5d04d609584210306163c56e8937152a175c2ec83ed09ea14f424f8499094616545568aa100020dec1bf8413151e0c4c1768aa7152a0e041bd827f152e07a409a49378306175c2ec83ed09ea14f456e80010702128c1bf84a1006e06ac11b8937082e051c06a801f013a26960628092926f2e740628ad716a62cfc0f480532069163e095842109af146c28b84db09fa0f8c16d84d7008e01ac0368061151e2a545508aa515562a2c2938ef9154e1554136858f0a562ab22c7c1810b1e0bb426c863d03791ae61f680010702128c1ba8183018e02240498259003e05fc0d3412b8c0a04ac551806109ae0004302812b1546018401b808907da176425185d7093e0dec24c837f03062b742ca84f5175614f45cc841702962c041868b6905ce1ae230bc38109460dfc25080c5018e024c00f89a501aa105c5cc460583061444750412b80020e041bd8b990a562eac2098b01025610445a082ed1df22e9c5aa827f03ce04d61328936825714ac1bd837f00473bc4189402188223efc726400180423bc400080230042082c0958a9d171a10847358b74800304d4010820b0046185c5c6820716ca18140ed8af51722000479d4af58b062e5a569c04b025a0a5230bc18300422b7428d8545026a1814103820b03b62b4c30b80210416081c0c18add0a361514569849f06f62b968bb8b1a8c2f01b45728af90096185c79d8f4916d92b962e78b07208e3b943618f3b1e922eda569ce651732391c5b34135826a008c01082070416060c5ba8b6316f62b7428d8ad2826b008c01082070416060c28e919715ba150c5b291a9171900063618ee5000204d458a4add8bb2175c1f68d4095a7173c5c0460580460084103820b025617642eb818315462a6454e83ed0a8a181427a4023804604ac010820b1546081c54c85d715a6173c2d28aaa95a70084105812b00462a8c1038a990c0b146c57e4023880a0084105812b004618144eace6b22f520361ba837b07ae17ba33cc58317591816010820b004617642eb86050a3e14b42948bab174e17040df85768c0b0084105820700462da402781db0c0a146c28e8ba916f6172c0138bab173206dc2298465205219e458046058042082c103802316d2013c20281db0bae127c250880d16f6009c5848ba90b962eac0db8453205219fc30280770dea11940968b00901b0084105820716d2175c8cb854313aa2eaa011c0210046465c2a1880d0b9e17345898bbe901b008401191970a86081c56e8b708047107c292804f0042081c0ed802316c6184c30bc0270c05008e01180210c2e18c45cf880d025a2c1c2e68bbf08ca06da406c41f009e3b9a318c5d7111d185e0118b810c2e048c099812d15ca18c457d4617883e14940ed8eaf2052114c010841f0c2e2bec8ca85d70a860c1c2e3461788a6175c3548f371705008e01082070046173c5b1402383b6107c02780270c06008a0dbc5d71e6d008e2928612804304ac0ed81b70042008c54a8e6b167610842a3918f0c261afc33a8023004204ac54a8e6b167610840db81db0a8e2cf459f85c5168e00bc570804102920b1c07480cf15ea013c3618ee5052a04a4587429780820a5a2a3cb3f0b8a2d1c29585c9169114ae2eb8214837717245a341b58bae43aa0d0c41b005d008e0d086bd1bfe04ac0db8023152e00840ed85c5155617245568aa1036a0b741808617151d06d62eb905d1c5a2a747b78aa6834304ac0db802303422a6c55790e90369068609580230042149c0d08aab1542175c2e48aad0376106c54e82158a8211842df41bb83b6184a0d0c5c5036d008e0db85c50042008c6ff86bd0342107c0ed81bb0a4e13ec2a641bb8042008c31d8dff0d7a068420f867d1d82114c81f81b5232e101401081b7042a0d0c29585c30b92151c2be80ac8343008c6ff86bd0042076c0d08e6b0a4e2de42108612834306dc1ba8499034206d47a082c702b906860db85c5004618ec772804d0042076c0d08027084201d20d0cb75170217245c38b8320ba0d1c2f74023809a00840db81db0046108420f85c515a606840dd8b4f16ea126c40641bb87d6149c02681bb05ba175c0c18d5d09363aac77c8e2d1db72e4c2e48b949d571764251849f09322edc5c885951ce317245dd4d5d8bb2128c24f849916a22d6c2ca8eaa95a72b4c0da8b4e95a7126c0da8b75101b3be45bf41b59db60116022838106ea2032011c1b70bae06d40ed81b7004239ac3598d5d0d863b94890804d03b606dc0108e6b0d661b0c77286bd18f2126c745852703760b747ac825f16fe2b4c7388eeb15f6018c7928b751d82114c781807500462b92792c5d9234539c65bf85d923322e0a6aec4fb03b6149c2a646b38a4e01345a785c516b6357435f86c30cea3b94017829515c6048c02082c701d2033c57b8129162117162eb81b48a5714742ec82c90332158c5d841b980c639c20dac2c9226900860db82150256076c0c18b5515462d042958f8f03720fac02291970a3e14f429d8b8d1756) (ReplayFast.packedGroup 6 0x102454e402b827a00ac8c844099e0e0f8476d41eb8b922e4a015c045000217642eb818307da18140f58b7b174a413428b8ac115ba13d45aa802b1682147c29e8ba704ca1024551803700c2185c0d6440983ce0134328916e83d70fb42ec85d7030607ac29e84f50a2e160c5da43f99de23be20f5c1eb1de2011424f837b059e2cdc0f78a9705ab03148328b10859f011424f837b03d2080454a8287818a466a0f5c2cf050e0b540f58bae85ab011479d86bf0d8619d477281eb008a000416a81ab034e136c28d8bb1005e2bb45cd82c71cca2dac26b8ad316050b561ba8499008200f40ae42cf827a060c5be8517081e3962143c3ed008a1764251849f0932060c16782d523163cec28b8add0b2a1b445dd85c5050d0b560228f3b16b10b3e1678b570b122d82167c6bd1bfe0fb42ec84a3093e12640c182cf175e145c56e8595168a2eec7758b0508262e72167c6bd1bfe3bc41c0837506f609fc167858904b22d0c06382651eb22a92167c045000226945a541eb8bb2458a0dec02b159506e602f81a185fa031487b9086827b04f40de81a103d606e215ac4330c0d07ae0d0880c8373173c5b9413d8a5a27545d58b99008a175c24f837b027a136c2df846515c904f629689d5175606845cc8b7b037a011400085d90bae060c15a813d0a8613d4354876c827b2da4022800106f60dfc5a0813d15462c2458083090d521b0209ec05b004e07ac2a7853b174e1aec56c813d0bfe1eb209ecdff18f21a9c77d8ec116020b74229813d03710ad65b48b7b0b2e00042ec85d706ea0dfc0c182d515d606b415a8445001a00dc4a184f51546150c0f58b40837b06f44ea8631175106f60de84fd09f245fa0dec1a10a5a0114000849f06f60b3c35f86bd0d8619d463c8ee515f218c45b78a87170206f41fc8aab161245dc58f43f98a4a009c7828ad3205210241fc8441097e1094257869e859f14940d085d7111e0b3a202d17716450b3e0228b6f0a9a06f60ff8b5a834314b44ea80450b8a06845d48bbf0a4a13ec2e68b47037a1af42a681e916b506f62e68b4700b614942eb8c790816114c2df853b176e40b45ad41a1859e14b44ea81a117562e0c0de8aad004e2f0c2c48b5f0d8a02b20dec0450002127c1bd8b0922ee2c820d0c2cf13aa011400085cd03422d040de8aeb15a20b1c7bf84db0a2e163c2a789e1154506f60de8b7a834317342e28405008a13ec0d08b3b0dea2b840178673169616242c18b43166e2d1433b8adb01862ae237ac1a10b9a2cec0008ad1058e3dfc28b858f16862a5459b80270d8917362eb8543204106862e284fb008a00042e685890b06257437a81e9205a153c5bf84db03422b4457746f5808a00045a781a115c62b441638f7f09b6163c37a8a9692bb149424f837b0ce619d463c86bf1d82153422981e90b862c4418091768b9b06c42e284fb0a4a01144ae8aa11d82114c2e182dd159a3bec0f48ae3169e068433a86bf0b9a2b5e0a5847a95432a8433d4acd8c6a2a8633a8ad6837b00bc3398dff18f22a8428f85430a762d045d3805b1d823b0c22981bd0b852a862eb85bf0b82114c17f8ec1168125764ea804500022b4416381491efe136c28b835b05fe163c4ae8aa31682153c4f0c1e716a925765578b4b0deb07bc2a745cd95fa1532167c52d13aa10145cc8ba10a4a0b3a0dec2dd0ade06f2167c5c5173e2de45cc80450b9a278457482cf154117362eb849f0942173437a8b3e859f011400082cf058e2e7c57d895d0b4625024f0cb79008a000401b83e11e0e2e7c59f85cd15d23ccc1638145226517362228eb503d22d4a296c5cd13aa278458985c50a5a2754022800115fe2c240a18b6309fa17245558acd0d7a31e45b84acd808a15341008acc96e314b45b84b6393aa2bfc0a1800116121714296804517522a8c5b1867318f22dc68148b6788a611da5b1c045005e0a5c5754aff808a127c1bd91771636127c1bd804522ee17147564acd8b922d6a4f0c5cd0b5e275420280450002127c2508b9908d227845508acd15fe11644af8afb84022d4a566cb7913aa2e642e689e1154201140008afb03de2cfc68084db15992bee24f84050b5e1284234852d0c26257c35e85bd1bfe3bec4a382fd167d17364ea85cd22e62e6257cc631173d2a6633b8ac08b9b17344ea880d17591aa60228001093e0dec0fe8b0915c917365b189d50d52173457d84fd008a16242c18b6b169a07f45b68677018e2aea354c52d008a000430986bd0d8631e477286a90b9a2be45848a99009e3ce25b1c9d51627103c5bd49e187c22782584c037082d2bf655781ef16952bee2d78a8b0b8a119a56bcbc1170e06845784ad18082399a566c5c916122e7a545cbad0b922f024f0c5c9173d27561ba849913aa030c0ad49d5893e16041bd804520ca0e041418b1d159a2c44133843713c12696132893a926f37cc2c7c38106ea350a022c2150b1e39ac022858b05c9011602287dd0b1d1f9654e8b9116a201340f390348b1f163c10a804513a9163e10a80451cd614763f28a9d08362a6a10ac0c709323d320c0c1ab1fd206b2095c0c7134901160228181000200dc030808907da0e042518183018e0314049801f025605fc766412b80020e041ba81a7035a145c12c4045825618140228b7b0c0a060c28e8add168200047ae8b5503ce2b42022c12b042a))) (q (q (ReplayFast.packedGroup 6 0x139c27887e90a8e16542e085b70ae1151e7128391069e13c42a3459589ce137c009800d09e2052c1a7834906a61f5c2d387e90ef6075c0d6859f0b2a17042db8d6103e630522cacce519ae079c5ec457189be13c43eb85a70b3e0c746c0454786ee42a2296c00310210c3e1c4830e8a430e3470c8fce89f7418c36e42178b3a085a26bc389218110de2ad87a0881b156c6cd43f387da32c427d841b197d085e2cf87cc827b0b640a482d2813316fc36f408b8a063092001c3f30006148409e821719f6022c21b805b081a0fcc001813d0132076c1f58d951b8606043148dff093616046e4443787e61484001813d0422349a206cd5707e7162c09e4181847e415209ec0990116000c0ed852107d614b426b8d8b189636dc28085470b0636e46a685290aaa10dc13386d7030210343668d1f07e639a410682091aee04f467a45479b7e135e296809901160fac20d8c451b1a34fc26b83eb0116106c00185210a4a14b462280991b1a13e42a38cef0ae2165468c820d1ace076c3168193055a0acc2d58d908b2b000c0ed83eb1a7e098c79581528ae3022c20d83eb0a42000c2968c45013236342a38cef047e34fa2a3c52503b6082469f8d1902a618dc26bc6cf0dae135c6c7452d818a148226bc5831b2910366db855503b606042b88d1f0d9a082436385950ab9060629484d6813302642c385891b7d0266045841b07d616246ca408b800614841f683eb1b0e060468d82090422351c6788da100621034316860b018a031c6238c27011608f404c440d87da14b20c0c3ed0006076c290818119e2151c6b782191a8e368429380c5018e311c613840d02a5151e1f681810006351c18a83ed19e206c40ed821d07da0fac6c38509006236a42bf85851b4a368c132823f052604f2296cc53018e309a206ce0118a506061f680030a42085c6d08d47042635bc0628cab081a311a001c00d0006004c26f852103020222001c4e709be0fb4001852d0aa63682296c3ed000633c41f58d870062148406380c5184e351c2dd8c4680070fac001852d1a9a106c69f400389ce137c2a9852107da0fac06380c50006151c20d8c1d19de311401485bb811608f47b98c528a8f0fac6c58cf51852312c018808b047a3dcc75b40038a42004c1f580c5018e139c2a38cf503ba347c00181d48b2b33d411f8db68b1f08f46154547883607d4677452d89ce137c2a9452187d60fb429091670b1645c2290c5210b160fb41f58bf08a430fb41f591708a3f0ef40b744fb87da13ec2c58cb089f713ec20e858b17aa137c2738c990aa6161c0ed8219042e08442c08cc5193e31fc6468cc90a0200c402d9031027913ee1f5858b1951135e02d82650da6126a219c6f31a41103e2128f8c85f70bec7a1407780be3cca025c04b00ed0fee27f854c80ef009409681f700ed0cfe15685a6859f0e547d141fd980a2fb20dec5010379069e12090348007017c62581db0006022401a8f6903f9000e6148cb303b635345098081059e278c0d38cf503e235dc799813f18b2000c63542cf83b60dcc11681550b5a051467a81f11aed07f602f8c29189632cc0ed8d4d006e00d467a8c5902aa07c400183731aee31ac17e90f6835300c41fd413d847e07c474b40019cd60002022c467175900ae0bc90708043052c0444001827a01140158559004200040d48b8d16f62a8c28082cf018e2a6419f41a98c0a24dc54e4001804204f40008b8d027a1f72000c02103fa18145aa81a9174e0114000838106f63bc45a0840984fe26920fec60516aa079c7788b40835300843028678804306a40108b7f0b062e1a010c1a9004207f419f8aa70b062aba19fc045093e0dec7a582d5818a419458e41fd827a2a745c580450002127c1bd8b0922ee2c52010c1a9027a008457a8b90804306a401584f9008a000401085c503fa2edc16a8b45207e1afc33a859d067d0b5620882ff1ce107f62ec853d0aee097c77881fd0402435a0fec0450a8e01347594021835207f41fc8549008a00041bd837f16da080c16a8e6500420c24582894705ce272a16ac541231907f60d48b9d0b062e8a0d4c02b09f2152402280010aaa14840d482cf05aa10245a78a97169a07f41f1840f0a9a1b0c7728ad315ee2d4c23187690832257c35b85bb16bd103e29084f9008a1afc2a6903f04063bc459c440985aa0b3c0228a971de22cdc0f786b285ab04f45a842cf808a127c1bd82d4835300ac2ac8001081206a401b8061018a163c35c8e51035506a62048521005613e402281a9153608042a686bd1bfe0b3c7788b3a859f09947ac41a9881200ac27c8045000219dc21981a91512183c555840f0cea1afc79d82cf0b921734556440f808a00040178a8d09ae2b420d4c04509f219dc2b285590002009c1008f3b0d7e1b0c33a8ee5081e0114000838106ea09640d48ac7005e2ac41638f7e886700ac02284f90cee10242a481fd1e761b0c772843315122aec5698ab308262afa219c0450a9207f479d86bd0d961024290802b0aaa00041c0837b09f6147c21985708a3f097c13282d7152913ee00080451e76009c2b284090d863b9420744338aca15bc778827f1275103e1c0837b018645bc03a828300920b5c5674409805613e409e804516ea19dc55e84091e761b0c77280c7153a009c061807500922b52204c13d03fe07a41008b65167a) (ReplayFast.packedGroup 6 0xaf45b981f116c10af65b081db00022cd40f981dd155e01dc5a5425b970e2ed40008b3507020dd4564825b04860af22e8c00304b209540478e5685a30df41b982d08b5707d411e90368aaf000c0508cd48a0b000c28b8556884f32042138bd103ce321a213c20103d22f2200ecd211bda3a32006c3450c19000e00e8003001a41c21f9c3151ef50b8e2da85d0801b0074006800302ee1d5421381d3a11a1ab2006c1d30d7212ec40b8003001a208c26686ab0de63e0469087b30172227c171400d801a12ec8068002801b1bf434584bb102e1332001c00d0fd6007400185ef07e5000e00681d30fde1fac00184750d721b343a144f18172227a273c5b5056b130422084a9099a1aac379869b0bd2179422d83690569137e05c83bd1ca50fbe1c2832d07950fb62b78e82842f0ef47ca41f98996147a0e9c00d003a19e43f5802b0e3106b60548504827b0ecc0e94117988642ec6af4019876a38c2009cde11a6209946b0400d83f204f41c9811709ce3d5400683b5045a409c845400d89ce13c409e839303f23d542e084df0026003472d8019076e41ec7138e2505c606b42d58217027a08dc1e0811707da36cc6f08d311a0635840ee863280330fbc0fc813d0026006405f80a51e2a03242c481451ec514166448c3087df07e409e83eb87263e5c7cc83dd06f2278a17bc0a504a507e609e811709ce0fb427883eb014a38f436086731bd2124c2e0867908fe0fbc1718dc71b2635546e58dcf185a141433b85890159074e1a086e0827b04f433c801d0f1e12ec0e941df99a2077c0f881f503ba345a0efc2f703be07e2367ce811d0d109e3aa84bb1d0d06ae6668c7b0b12325411f8cc0827b137c006813d010e3e5c1a9858b044a06ac55481ae835704f41a9808709ce137c009800d044a088c0d78c2f1cb504f626f801d09e212ec40b871120f6133421386ab0d5a1bcc37381ab0006169409e83b31eaa0d2408583711ef23e820d5c78f0496201209ec4df09ce154c00681ab003a04f436e86d1001a137c0d5854b042e28243678cfc8e23007425d801d08ea000c3c781d393fa201209ec39103a604f236bc3471f5509de13b82fa8d970e0436b44ed9c56092a22ac4b1088203647ef4117822e007217bcd0903c634d20e9c3771c49045e40b85650976045c8058df4822f12ec27686cb102e159408b82f703a628dc3ae83a507561f6a0e9c1d31fd21caa17bc4bb09da205c26685650d561ab4379868d0bd617941b483a50fde1ff43f9842505ee10e208bc4bb09da205c2b28c911d0613443f7874306d20eac35586ad0fb61bcc34685e50fe6109421e84390be202a422a81170ff913b6365839109d91b2e2b287110b061b2c40b8e83073a3922388c6cb102e159438b87110e4212ec74184d107621aac3a186f30d461ae43fe47218aca1b2c39047178d96134c35686e70eca1fbc3e084ab1c751b2e2b286cb0e761da4388c7110e2d1da60bc87ef097619cc4fe878c8e770e54276c58309da139c7d185768d9716042c1873b0d951d1e6748cff03d2336239dc4df09e2169c00683df06a606b41a4821709ce004c0eb83ed07d637546cf8db51a66341420d81e30ed91b2e2c188170d961f0425d8fe08d9705dc36587470d722014403836310111b2e26f84f10b4e0fac00184750d721b2c39d87550b3e0fc46cf476582f21594390c81719211c4625d83a50bd61c4437b86e71f9e1c823aed00b0bd51bd65ff86f518051d3e0548fc28a3f02e428f474da28637d2399c0b921ed1cae25684cd0d5a1b9c36590ef13fa05dc3c646f58836303236ec75d13fa1dc2171c5b705c51b5e00082548da700041c0837504a91b463e18fcf100d074e36881d30e2d1b460bc8c3c8d9f1eec3b2818d0f0d0fce1f583f319511b3625584bd02ee13344fe87f90d5a1e343738fe91f9e1f02365c7ef02ee1d32362c407087119b623c8cb88c0b19b41e54427884e1d344fe8732886f3ee43564427897212f43a7401d8c0a200c1ca801d0026003400c882b0962167440d84271c76176c3eb8559086e1aa6052861702a9109e006801d0032004c40d882b0b3a12c421386eb0d2e1aa2360c4df09e21692353c0011ec9181630283c109be0074009800d09e20fac00c85ef1056169440d86a71b3d1ae61f684cb020a28dc8b546b3814a3882354c4510d4f0fc4408469f8a92175233cc47f000516ee2dd8c0117f50aee197859f071238ec15d86f106ca420a339c01d001a0e6c052865181d2055230bd0851ec518162ce882a8a5b38ac6fa4427884e1cac302852d0fad181606b8617103e20ac2ce84f109be16941cc8155084e1cac09784ed014a10dc2b18605181d185e213872b01ae137c278881f105603643eb83990b4a167430b46319c163eca30bc4ed09be055405284370c17158c660460581ae109c395882b01b21f5c1cc85c5818e05522a3c3a50a8d14b606c882a884f035c2968803103e12cc2e287e9073e0c8c30287d70b3e16dc2134605903e12cc27684df09e23fa43d084370ac620ac2d2859d061e35f414783510ef5171640f84b309e217141a2829f073242a22e2c80309be13c43eb85a7065e167c71d86eb0bf217542e2834b0ef6152c40845c587da0fac6b98d6b083620422ddcbf9083e10846b24595883a2f422b8c59d061d151e1c28ff1223914b606b852d204a)) (q (ReplayFast.packedGroup 6 0x116132823f1259008e5d1804b00022cd40118aaf03e62d82011c047175a0114025802300022cd40a58b6103ba2d2c03c847a8097012c0238bad00462e5c0228001166a016429a85cd02822d2c16e8efb0c6a02647348ee900f6142c1728bb5032a031c56440598096011c5d68023172e01141ba849f0932128402c807908e62d2c04c80f905ca3c6c063815c81f3016c03d8533177a161c7908b61176a069c564409980462e5c02d804b008e2eb40228001166a086455782e516c200942878f2708022bc4564823d013218a46ff849b0b022ef204cc001166a175c2838191067e2f0202ccbc3008e2eb40118b97008a02645858ba300b2083c10c8b4b155e03e479a8af080b301140118b97008e2eb40258059178602645d1837b06fe16dc4a783130a7201ec56b82e481332e8c022806d828611ea02cc047175a114c36f85d70a6a16fa025c04b08a601645a581b70dbd01660238bad009601645de853308a6175c04c405980b215940d8838106f610245b04059800615940d88047175a17641c085d706f62d8413f82650f560b7a025c047175a008c5cb804500da012c5de852900b219fc31e80791696016c24d8b60825b15bc4ad4079893e128409640599d82102c5a580591cfa2c2a025c00300da011c5d68023172e01140008b350bb2175c24f84a10a66012c3b58ee309ea2f0427b850f170e01e433d8ec1169604b673e85cd08e501e601886751cd206a42d18196809700040258b3480db011c5d68023172e01140008b3512be012e107821916962abc5b08ec1004a4512023cba300462e5c0008b3509fe152402285d7008e012c2e68b4b00da2abc03c841b170e3bbc7518bc116c22ed411f858d1c5a0b7477d86351cd2167c0c94079808a012c2e68b4b008e000459a84ff00462e5c2a7853b177a40b45b0406d808a012c0238023172e149424f837b083e01b481484530b860c04202406d800201e459a404b80962abc023806c819740a403cc67d0d860fea039c5b7131901b60118b97083e14940008b3507f6107c0008b35009e00943014065883e01762db894680972f0c023804507020dec0a5804b00ba019410682fd082e421c3998ede80cb008c5cb8b4b00b6000459a84ff16c2019436a8bbd00da031c2be825a80db1524039406580462e5c2a4841b00e62e1a025cbc300462e5c0008b3507020dd424f837b06fe1284585847308b2012c5a583130d620bb420d8b871d462d8412a8bb5047e2652025c023172e0114106805f12be022420d8039170d011e0008b3503ea2d82011c001166a01940118bad03c6011a011c065057a2bc40ed804b1786000459a837506f60dfc29b8ee317820b6415b807b170e11145d18f090b6e008c5014065800617642eb806500da2eb429b850f09ea002c20140739dde2a2a036c06500962f0c2a49049151501965d1806500da104c585406d893e0dec075840480cb2e1c0008b3500ca2eb42108aaf1e962ef40638ac9082a15145a58b6104ca16aa032c001166a2e1c0188ba31e122c2c0328aaf1afe161c56f8bb516c206043178ee51bbe04a459140658a6e2e1c5d1804500022cd41ba837f00c208640a38ee315e20b6482c8bc0809714ac5d140479de22d2a022c04516e6011c0a08bc30b9616945e0404796e62eb42e784671c5e2f02022c065008a2e5c7268047175a119c2308ba2808f01940228b970a8a011c1bd837f174639e4732830c808b000c0328185008a2dcc0008b350bb20e042eb837506fe012c5d6853909ea1434287850b22c22f041728bb516c20954159823f12fd012e5b98001166a011455781f7004a107c27f806d1616012c3008e690196065a036c065060e119a032c2dd16e6000459a8045155e07dc012837b06fe2d2c185830908322e5c77d86351cd2330c5e08ba3019611940cb8cd309fe2eb2023cb7300022cd40228aaf03ee00941bd837f008e0b74039806516960c2408c806b172e3bec31a8e6919862f0466980cb22222eb2032c04716e6000459a8045155e07dc01285d90bae127c1bd8065038a01b403481cf039605c45cb8ec500f22eb420f852520ca24ec45e801d1d6101e65b98001166a011455781f706ea0dfc286850f22c22f0417282b3128101ce1bd837f061601a4186404796e6000459a8045155e07dc2ec85d7093e1284023806d00d22e5c5858073178611cc1738459129e28ec0e482e5083e3b142878bac80e7175c8624047808e2f0c03981b5172d01ce5a58531008e2f0c5b98001166a011455781f7004a175c5d18e2f1782330c3148dff1b32397c585806308ca2b7c2e3826d0a762ef2023cb4b008e2dcc0008b35008a2abc0fb802500f218d47348cc3178201cc031806b15be2e5c0f886bb0c1a2ef42c0822080e72dcc0008b35008a2abc0fb80251696011c03c863b1dca2c2c096807283e3380c172404596e62e8c02286770ce6000459a8b6103e20dd41bf85a517820b4c33c82111d5119e62eb837b06fe0c2c18485351ed516962eb85a48cef000459a85d7055a0acc8898bc08ce701142eb86730b4b14342d2467382822f0c5b985cb178101165b980450197000459a82ad056616a45e04045975a2e8c0228311172e14940008b3509fe2dcc5b081f10ce63bbc5c380310836032c0cb4673975a2dcc2e78bc08c1b0dec1bf85af06163a6215ec001166a) (ReplayFast.packedGroup 6 0x2cda02ec185030601740a08b2e84871014121824119c9101660f823f184510066b1823f1a090c362cf830c87f702e413e43cd830a060c1e68ce487f306140c18746879b33f40f48cd6870306140c1905686ff167c3e9437b9a42379c74f421b810e086a1bac2650bd90cfe2cf8780861b16743e54309872a388a183c1030b7e0c4a126c3b9045a0a0c1cd8383054a0a9c04e824c83230a0c88081908603082486442ed896217c20e9c1d303d503ce079816285cf402c69042e5877a02e40b442df895605dc1d182d58ab6097215ec3f1095e114215bcdf11d190ace1458e9e85333f3c7218e86850f005400781b684bb0e247fe83cc84b712ec2548e4f1f9d0936116827d1c42141412942218ade3f0210ccdef1d190856126824f070508460f3849a83ef05bc0f8c36f02b506a601686751cd2414c0d441ed80ce39820f5c4a9099d073e1c48fb51c16135a0e4c441096e1172001c0031bb506ee001909e8373000c0f641b78006453a0dac003215d069e00190908343000c68641978006429a089c00302250656001825c8323000c84b4181800641ba09ac0030abd04b600185748257000c744409d80060272065c00314a902660018eca80f7000c75f4079800613d200fc003003d01ce25684bb209d01b62588fde809700e41ff404788661b92022c3211d1d00c629c82112191008e018880d004500c601180470062011410a8aa2808b2d540008b2f004a07cc2c485ef174a0f0411f8503053100c6023802300020654018804b00de087c022858300ba0e041bd827f127601b40968b4480db0004026809904ca2ccc6e080c315890116037841f084201cc2c185890bde0f040228b3d00f21f92022c38106f609fc02e852b008a01b45a4404580020e041ba82550a4e01ec1328bbb16662c7420980250dd2011203dc04d0c9501ce20f805d00022cb459f8b8b009a0fe45ce9035047e16245cd4065809a4112025c04b0046011c0ca803107f208541c0837b04fe01740008375152a087c55382650b12095403d892c8097008c02581950062017406580650b0616242f783c1042a2a54553807b0c65019654e8b950b0601e458a8b3d0702127c1bd84a104fe2e44132892d00ca170c039884d027e052c2354073962a127c1bd8b8b08ca25e40b68175118d019624f837b06020d1c1a5816d12e621340b988c68097008c0ca8065019600c48c7805d00020e041bd813500e6012c59584ff00f2160c2c4827f17222e3c2aa82650efe16dc2d88f1c80f30004595823f0b122e3a025c1950046012c03c40cb86ea1624365404b8b12031c02540798836008c0ca803100e601742e485830bde0f043198bb703222dfa039cb3d083601b659d8191037501960ca803100ba127c1bd806d00e6019403c828680cb127c1bd8065162901e62db8195006201748664073952a2a742da85b71cf501b602e800100da2a545498aad153a13fc2a7902d15cd01b602e800100da01e403984ff09fa13e45948ea3166101e600085d7093e0dec5928b0f22ee0c040638e2d157231c45a240738002128c24f8499094201cc252854f205a14ec59940738bae127c1bd8073162a45dc18080c71c5a2af46388b9080e7127c1bd854f205a14ec16a406d893e0dec5908065818a419202ec00103ea07a45924031832a011c01185cd02563bc402e8aad026a173455680011526127c1bd8a9122ee419417e827b154e31c4544806500623d1c54d406580020e041ba825500f601ca02ec023032a3bc4023812b0b9a065c02e802306ea0194066806d1c4e17ba036c5cd00ca0dec24f917705fa01b423f849f094211a451d85b7174101b6032837509320dec24f917705fa01a42298f0302b101962e6806508a62c8458a8b1908b201b45794065832a008c023812b030217340008b0d16422c5429180ca80bb06540118047025606042e6849f09423bc402e8a91032e2c8403282fd0b6a11cc4af405d9de206042e6849f06f6128402e82fd22ee11cc28e819700f22ab454e8a8f08b224cc2c4807a80bb173424f837b082201740cb9065019a02e48114197883e14745ca819103d5017620881810b9a2ab402e81358a3a064409a4181800207d41008a9280cb00045868b2115222c540fa80648257000c1bf820d00ee12840cb80d500be031c0d385cd030a0e04251849f06f60314095801f0102068416b8eb908e6060423e865c8303127c1bd9065030106862c18282832f017c106838106f606820cac197166e065454b84990942127c10680c7094601dc73141a78006083403b805f030a0e04251837b06fe128401c81b902563b620cac5cd16be148c0ca8b53162206d420f81a6836b07ec24f837b22ee0fec0a186bd08fa31e4229846320522d420d3cef116a1065e5a98195032e2a5c01281e306ea12645d98b510a56069c0a48158834f2d7c588847d08c61ba457b419796a6052c23f419580022c9a0c8c5d70a3106060008b0d163a2c6c6388ab4828307d40ee8b4081f31cb439a82890e5d0266251849f093212841318e6c80f70004549823f1549012e000807b00962cc203dc23f047a2b0a03cc00107020dd41298f470d9500c65538001152607d401884fd0bb23cec35f86751cd206a482a8197046e158c28985a1155501662808031047e3eb2025c241156d01160ee8b05008a2c0a023c58b0045))))) (q (q (q (ReplayFast.packedGroup 6 0x329c3718cbd09fe07747a58ea3198e02b4132823f078a30d474586350c6e1b1c734864f0aba022c0c98291096600b415d43c5809a2f4c0148caf00ca329c16d84db08e101960268bd300ca031461a424d98ba189c65b4065809a2f4c0328127818e306a032c053009a2f4c0148caf03ba3adc3148dff0936016e7a58cc6809b00a4657802500ca329c0268cbd1afe016c61a404d80ca329c284804d0a4e108402c86d5015a01d62be8cc680cb01340148caf03ba019465e807509363a2c6638dad186901d601286351cd2314c0458c1b1e8e02b2032ccb7005232bc2878537004a077477e8e6518ae317436481270c023cc47348cc7011615e4056405b84c6077402d808b015a01942c38cbc80cb01340ee84211eb237fc03a405b809a18a46ff849b1d16331c2c08cbc8053077402d824d00ca00a45e9841d194e3c8460d823d0b0240d4663406589ee093402d84d718360f142818065015a15e466344d7804a09340ee84d70bfe304427a44d780b637fc24d8581198d093665e84f90a62093426b44f9997a107c27bc02917a5135e65e8c1b09ae106c7b88ca689af306c02d81dd09ae2f4c03a8dff20a213d60618c3480eb00942ff807489af13fc29881dd02a61af42a641539bfe03047458c34805314c40ee80c7018a306c61a823d0052054c8bc8635194e39a476486a5197901960328ebb04211296256859f1d3a38ea0f8c16b02d2124c0f8417b806e05ea126c1f5206501ee1dc8f83045a09f40e5824d077208b413e8e530bae1764369856100f5128e32986ac89430cbc19f448b9fd2278a10ac00104290a5e25d900c850f080c569426d86364392108c04d04210836004828680ef083403b413b82760a5a0b3c4c902cd09a61368268830306940c041b9873206e220cc1770be90f160148dd0867f1814267421984321aaa17bc33f18aa098c69742d38726061c0c182f684c30e6c86c401b84c2006a135c35122ad09860c3818302cb0e6c17b401b80261e2400d875b051a1df400987890eb603c41c4872f030a0ce40b284191f65086e0c2818704fe09f42b2874e8037004c3c4801b04d6086c38481790541086e009878900360f0c1e2826b0efa086c1a583510f0206143c2829d09de13a427987930b8215dc2db8d210ade2ee469686ff04c2198a135c01b00261e24078872f02cb05dc3ce401b891606140c3801b193e44a4641821b0afe326c132877d01e209fc1dc82d28037122c0098789030e09ac3c28343003612847bb80f101521cbc3c983a31f66131c0b244a184d61e141a1878100261e2400d848b0efa0e841e586671bde1bcc2a38799146e1cbc233d04304ce37d2135c26b00260b741ac84670efa0b7427784e9030a13cc2e085b7191609942bb8cc688cf0b74274800b030e0044279801705a617042db83bd1642069a135c0130f120d2c1a8878500361e04009878922ea199c3798def053a0e7c24584670efa16dc1354467830a03c4233448b862a122c10d870889170cec009878888f70d0c1a887d920721c52233c2d90e5d119602b849b198e3bac65d43f9830a0fe42328d1303c6356a232c1dd03ea34a2230c57d0501050e0a1835c888b43642c2805c8883160410f44198cce37bc37982d8882f40148304405895a0fee0bb839d87120cbc3188e3a87030a7489542f1895a42f216cd043220a37d2169c7090f0a40e439742a18f3a0a2c3da41cf839e1d420a0c4bd023712b426740f99c361f82078c185030e0ef41fd401b870a0e1c3c0401389e605041d984e90b820a8400983b5076e0e740c2801100360b4c1a6834f02360b6407c84c905e21d7c38385b701e23194131826511050bc60c281830b6e0bc438680f118c6077463242f1830a0a240d9870901e2319216cc2d90b6e06146888c6903661cd4078870c85b31cb438385b701e231a2169c18302820dbc8aa80128543004c0a083b306de06240c1878505421d8c1a690d485430ecc1da87a70512076c1b78185002206240c182a105e20b4c16c83d31e660782150c4e903b613840c28183054233a2178c3b309d20ed43d3828903b60bc40f183811dc6356a1c0c1db09d213840c2818305410bc627481db09c206140c18d1305430f4c2a981de802705041da83b309c213cc0c182a10026169c17887850f721e9c3b18289031a3392178c4e109e6169c0a083b309d2170400982a1076a0edc0c182f10efa1e8c3af818d0b6e340a178c4e109e6169c178872d0eb61d840a884c9071e1012178c185036616dc698401382820ecc1da80130f4e1ee43c282f10542138427985a7082e0f4c89484170306161420c833507021c4a20ccced1a6e08fc6be4417871e06140c18d631a661004132852d0bb9004e1508141076a0ecc27484e109e617042d380130f460c742db8d8107a63792009c4e109e6169c150814109e60ecc27485c1030a16dc6f2801307a615fc8944375895a454a178c2a102820ed41d983b7073a1cbc39b873d0e6a0bc439e84e909c213cc2e085a70b6e3582178c29d04520e3c1c0870106360dd42db82f086eb1b941b3874885e31bcc32c865f05e2122c1ba4381810e0e02204c23f0bc10cfe2b2811704ce099461d42a182820cfc15083b309e613a42e084090ab602b42cf85b70f7110262cf87c4880b08a4338414180460c2202ec185030601745aa8b2703c6) (q (ReplayFast.packedGroup 6 0x3c60f38bda815b008c1fc802d83b613a427085528047049c01680f9004607fa01cc4ad09723f82011c153030603c400d84e1030a13cc2f78023051641c405681790072021c2d387a3043e167c0e740238bde008c0c3801b01e213bc27484e10016004427980170f5208940d483bb146e069c2bb87f108fa169c1018dc4844b0e3c25684e909e6060c2e087d9141216dc37b8d070dce10220ffc1530bde1384279812703fe00e42d3830d1ac5086e1d78df881f300b40a9821b030e060c0b280f101f1086e093815309c213cc0ff80390bde169c1bf8d6283ff054c23f85ef1aad03e615087fe815b1ea40bc870c805b1384093802d015a03e427980390b4e048c0c28183010e087c18681cf830a060c6998d051ac6305c00d80251e6210046f185791bb903e60a9807a815b054c2f7407b815a01ea016c12702a613a427981ff007200b41a185c1004203e439f8701039e1cf207cc02d06860c541d885b701f211ea0ffc4e109e6169c18681fe8407167c3de41ff89de13840c18c9518f6006c11f82370c1504e62dc8020824f054c3b381ff024e061c0c180f10ebe0e840b2875b027243cc33486e704961dba0ffc72d0ef212b40ff81530ecd07fe1d181ff0eb6080c16f876e84070e24093828b0ebe086c1dc87631dda1dba0ffc127046e006c12e855904c104e63ad8767051603c43af41278272049c0a9c2d3002504e60c38183027202a40a9876701e205943af875b0ee6051e14582290742051a0a9c1390186054a09cc1390ece0edc184849f02dd04e609c877909d206142798179074a1c1c05280f10712227c407875b0ebe1d8c2e38775051616f46ec8c4116ba344437f82690cdd04e60a98767027203220a9c18703063bd400941398ef205e438381f102a604e475e41bd831a0afa0d4c4e9030a13cc0c483bb10160c1a0a3cd210ade09ca056c0ad028e1d5a0a9c16f02d60dbc09c8154828f01ec84c81730e4d04ce15b8e72824f1d9c39681770ef102b684c915080f71cfc84c87fe80eb0e3c125855b1f8d019619c857080b316d40104055a0c21b94379900e80a73ec44ac404d831a31ea01cc39904d500de197830e805f12b412e402d8732455a014c223006e0872013c30506060e0a010cc97004e013465e802d194e00842108bd3083632bc0308075196d009e0268cbd005a329c010842117a6106c6578f4b198e325c01386350d8e333c2c480ad1e5a049a013c04d197a00b4653802108422f4c20d8caf004e31f464b80371e96018465b802908c631742328c8b0a8a082416d830105ae0224006807b1eb500a60268cbd005a329c010842117a6106c7668cae804f00840168ca7009a32f42108bd3018e306c64b804d197a00b4653802108422f4c20d8caf1e96331c27e8f67005208f43168c8b0c9e15147f282db186900860108bd3005a329c0268cbd09fa015433a8053195e00e40178ccb026602b40de8c1b028e15343618ee5004e32741438cb708263172013c053195e00e40168ca7009a32f409980ad004e31f402c8c96804f014c6578039005a329c0268cbd09fa00845e9802f1996015433a8133015a06f460d81470a9a1b0c7728027059226640324147809a32f40ed820303f632743078c7c805f013465e802d194e015433a85cf005e32dc64e8c57029211fa032c2db182230d201cc04d197a149c01c4053992e013465e8525005a329c0108bd3040232dc3098525009e1af43618c791dca014a02acc970d7e19ec300802d194e00845e98027009a32f41008f3b1822331c61a8dad195e013c2928cb700a7102c14a8453024611f2010c02d194e013465e8053191601946578525004232dc0a981470cf61afc79d8cc71a2a30d402a840b08a611d20a3c02d194e32dc0298c8b00be054c0a38c570042013465e84fd0cea39a40178ccb03fe32740a583e1108a06a463e41ff80be013465e8e9318fa00dc28d915b0d4d054e0298c8b00ca32bc64b804d197a14940168ca7041231f402c80ad026716246674021809a32f40108c7d03ea325a010c0531916017c0268cbd006e325c0108cb680eb07d4010803718f90196029803880b70a948154053809a32f402981e9192d014e0168ca7009a32f427e8065015a325c0298caf205a01d2029cc9700a604cc61a4053805a329c0268cbd09fa014c36a805a8267325c0268cbd005a329c27e8dad198e1b5402b824c80cb00b4653804d197a149c27e854d0d7e19d40de8c1b0d7a054c64b404d8b16333a016ce85005a325a01ccef1191500860ed81ff004100b6099802d186a01940628bd3197a00e4657841f009e37040618c1a807300a4645854505b500b67358c7d0052322c0328cbd18ae00b4149825f04ce331c01c80ad009a08945e9404d80ca32f475c804d193908960328cbd1cd631f40fa8c57005a022c3178ee50052322c3648bb318ba32bc79e8cb6807339ac63e80291916019465e8c57005a0a4c1338cc70a7e097c0fa85151e8e306c629862f1dca100c002803903aa396c5e982250d920bf462e42938b56306c0fa8f47015a022c11f829280cb325c0328caf1cba0ac46454065992e315c7908c1b0562322c735806518f90ac601481339cd631f2010c0211939019611e802d1e1a2f4c0f9804f0c22083c64e82b102663c9c62b404d9dde173c6654029809a2f4c0148caf00ca) (ReplayFast.packedGroup 6 0x544264881d0392156c303868308620254112423f826e200411f875902a213240528225a036089211fc4cb1e320edc0b68829021e072418490db04c104de0b981370eb2132c28f87b7047e1e7c1cd80a51f9220a40aa849705261f5406f90db04d70c240f8816f00460de4049423f87120e9414583c90cce1bcc6908824844b0f8c1f483e71052072411f4137864205cc3f38a370eb100fe416803f026e08940f1c75902a213240f14225a0f628dc39483290fcd04de1128828807f00fc3ac8137100220a4264815107d20f9c12e82ed0cd1078e0f18828826f00fc3ac84c902a20f8c1f483e7026e3c5440e81c9012a0294303879f0d060a1a09bc03f0eb2035c41483e307d204dc0e48448826f13240a883e907ce1a4c0e48606807f132c01f80d704d6200483d83b70e5205b441480eb05a6186409b426b874a00fc06b8389079619a434a82d3105100fe01f8801105228dc3f3838909620ac488b87d50cd20e6437381550bc2029440e808f8ab61e7a01fc4cb07c60f9478c83b71e2a023c0b68127007e328c2318ca0848f025480d4203897227f20ffc3e907ce054425e81751ea5077e125828b2275065e221810f01be33aa0cac4bd095a065a083c3e307ce09ac48a40fd81fa041c095412f825e080c0ca41c9879a20a4257881c832b06542538481090a12b470481de832b07fc06d80e101ae0f8c1f483e7032a112434986990d361a240e48095014a091c3a582870e61091e052809b012a0c2403c8f2307f20f14123881c8393038c0e482930fa9072607180db01c2035c1f281c901d60c1c0f8c30903e106564148753061a1f8c2de819483ff0fa41f281ff10521d4c40a84b7060a05540e7839b01d61e5c22e8e4104950c16050809b060a0fe20ffc1ff103a1d6420080a10136091c182880088030f8c1f48a1302aa1f541cd85a30f3e111c7528366848f0f8c1f380950142026c05280790f3e0b942ad87b70862191412341ff83fe12dc1f483e507f2284c0aa839b08021a7422e80eb039e0a4c39c440187c60fa434a86e7088e168c3e3824b0f050fe625b80950142026c05283e100f20b941fc87ed0f221ebc4098195045215bc14585bd043644fc3ef43f987c609cc3bf87951d223e9c690427387c60f9c13943e187c60f9c1e9c73104e61d2a0ffc3e307ce3c5404a80a10136029418287310e96156c21886870d2e07fa182c07906090f3625484ab10290f161f183e70f160a1c3f6437fa04a1f8a0efc82903be1f52184c0b506110c3644f823b061302c400b430787d21d4c036873885bb1f54414829389620ac20efc3e307d20f9c25885a303bd04be0978729095a0a4a11dc0b50c39065e1f483e702a205dc7a94195896e0fa41f29149032e38fc1b4823a825f0654097881509560a4a143c55b08610656414812f825e06542588bdf04c30ac43ea419588a606545b384b109820f8c1f482dd050e1a4c2248125194506561f18260825f114c1f18195025e098623b8b76825f065422983e508ee2e241848a9f060e12a41f183e907ca04a40978261039106562548194861301847288470860f11dc58b4305876e06a4770430389520f8c1f48f1501ae112479f84cc86030bd40f54225844a200217ac6ad0d2a07fa16fc1b305e90b2606c82c8852706541b4829285bb0fa41f384c10c0d065e1f483e5032d06561f483e507ce13040ca42d387c60fa4258844883ff0f8c1f481fe850f0fa41f28286859316840dd42b78a820b6a158c3e307d23f3c2d18ea6832f065c62d42a18d1a1a4a14ac6e5049504e616e85c302710a4e1f483e50b6a28ac26090f4850f065c34e845c84e7092c2ad826b8dda1a24218426988661a4a130c69d0d2a112212ec3891f6509361f183e907ce12c411fc59d089d08961f183e90b3a12c4753906084130e2485e85cb1f6506562f8819483c712c40f1420389860fa41f285b508b638fc37c895883ff1674258844683c70f8c1f483e70b3a077e7d28490832b1a740ca41bb889a120c22841b9853e0d0c85b8e0d002d069e0d38d97083a36aa0d3c421083e36220d0cdef0de6119a0cbc3e707d217c20cac5b508b506262b78690830f0e6c359418586460ca418e8872830704ac7858092830301ec0b6417b895a3eec504415387720d1c42a413581720a02096c20902f5002e00585d08257002c2ab40038016000a093c00b0375044e00581b8815b002c0d0409d8016065a03dc00b022501e6005819480bb002c0c04057801604d2016c00b0259008e005812a803f002c04e401b801601e200bc00b003d004e0ba911a8023015c780400b815a008c0ed8183030a006c02e802d00260d7c63a8127005a004c00d800b030e004400b807b0776069a093c02d0026006c01181db06b900b60118185030600b2056c58b0159006e0c280230306006c016c02d03bd006e00d84e109e606240c1839901c6434a00dc0230026054c093801b05121ea40f187bd031a138427985a70f7a008c1e685a10fe9078e00980ad0046076c2bf835707724402009c0ad0046004c1c9844503fd054e05684e109e6169c0a98023030e060c3de81e30b0a080c672818d1da21e220f1c15309c213cc2d38203004606140c18ce51a1e078c6ac41ff815a0f4c18441cf82aa055c1b781a9892605b20a9c3c10bde02b2093c023051e006a07cc1f317cd))) (q (q (ReplayFast.packedGroup 6 0x3ca232c0a9043510de1d083a311c50fde2568389067d0fd60bc8177107907fe1c381fe847f08fc125433d886e41c41fa8465086e12ec4eb886511be0ec42558e8309a2159435686af0dce17e40e789730bde28e44dd80a513b6167474d8559217224e419e869f0b190b261f882c887eb0fd421b907087eb119421b83f50956242c00e8a5887eb12ec21b84d10d5613fc0d090b4807f0fdc1fa803e8a0311fc64744ff886e119425d84d10d561bcc690890c89f30074450402f874200ba27bc24b131500be145855b005d13d61c3917488cb10dc2f7802308c913ce1918a091bce0aca222c03501910dee1c4837a85670e1c1594437886e05dc0bc844509df20c441e84b907a620fa222c43702f228dc011818506b217bc2d48d830b3e167443d43e390d21a2c1f141df8712077a0cbd0611c860f8a011c4cb032e1114050809b0612008c0b544458996065c07381f100460c240fb4437886e28dc2228175121a237c48584e98972138625582e6888b2244432889307d220da073c39901ce055221bc437145a12b41bf4437897612ac80584bb086e111226dc4ab06fd13662db8880885b282442841f782de0de421681f685ef355c69381dd19f507ee0fd8ce88553392c84a42559cd641dc12a41e78402079c6944207840207cc67f41c1838608b410381c11cde416c00f82a900ad045e17b811689af2824443425384263b3c12942ff85fe38ca261c8f502f62402160c2c104a512be7358d4889370edc83d8a3706b60f5a248ca3911b507660ec846a80b7044402d400b8132002a243c5b713fd0a4671d8a18835b14bc0d68fdb052106b60d68265186512166598c8503d2323a12dc86b04b62182241cd571816079c6934481892a112c7e5846888f7096428b82528127005c00f8092813f08bc04f43d19f52178a10cc21907a111c61d2833e88cf39ac12b4465946e0d640c28c9e88af115c232841b0b2911966568421179d115e6508ca5083e2f32227c25904ae010404c418588ae061422744639c7623ba226c5a9089a373222bc18508ad117608c8111002d115e19d832f10e1113e440833513f511362cf859d141d08c61cd8383046208b42bb444b892a1822224c47f19710b0e00082c2888b17ac205856f1412272221fc3a5086f0ebc62641a7834e1bd2219c58904ad10b624b809288172824517400d8216003207fc10901fd10261bc90dd013110062d1891c87f30c9c7f540ff81fe005a194c3291f5d0fa61d683e7815608821f2c4570df90f8e25c8e8687c312e414c43d38d9e3482036c48700d90e060748f14813f027c049849709a90c6e18d8380834b17dc0d240f981f2336217dc2fb05da00b413f43cd801e0014074411f823e09f21e5c4a9095629e21e2c4791aad0dfe25d88e086d341cc48a41a38b3e1674512419f8736067a01fc1a3007d0c1e2db8994860b0edc71b4303871e0722180c5b70c710bd61c784bb0391029e07080a71e290bb62eb8e7685d7035400b42dd9a4229fa01fc03f0cc10a8e01f86b6834b00fc26c41a3807e17ca0c8c9771a4226ba05ec3290b3a40547d7844b0db502ee116839b077a069415181a3005a0a0c0c880bd0176384424c811285a712e445542b1866a1292150cde91a72290a149c9af050f259c0c68a2084e70c8481d426b88f2323a134c86d003a22aa130c5b7120900de2cf8036849b408c0e880691e45091e7da823f9c56282208fc0d3023d07fe19d833e839f12b40ca41c99f6a390c0f5411f80d2047a0cace4f049506261d881511bde1bcc175865e82e30a7c1a190b2826f0d04884412f873602940ae41058996008c0b8403f825e00fc0c481c9026e04140ca8fe70e15065609b81050e36041e25d89fc820b041408384ad07ce0fa425d81510c0e1aac2664107895a041c0aa8095014a0f82083c3990e720a4c3a94105820a202c40781cf06ee0dbc08341378976035c09b823f0086065414982d3049a1a4c1b481510de617ac12380e301b607fc39c42478e0607e4387856f0e3908fe06b819507c609342f78b84832b1fdc38f819501c2036c3a981ff8612203a09bc0d7095a12ec1f483e7026e05442f8824d0dee3e8438f85b706fd078e0528256839306240e484ad03fe04de25683e307ce04dc78a8095014a02840f14137895a0f8c1f38137012a00ec05281e38136049c1e941379c7a12ec09b83030ea504de24980d707ce28dc1db8f1903f2437405480b1013a078c3f18821026e1ec20f1c29305a61f2413487a4839312b40ff818903c60a4c0e481790e821efc2658399032e1fb411f815b02aa125c073826a847f12b404a80a504e61e2a0e4c1e3095a12ec0e441e380561fda0c4c1e30311089621b84ce83c712ec40c81e3104e12b41f183e7044a133435686850d2a10b412382d2844b12b43fd81790e46284c7f4809504e61e6a0f1c4bb0602209a0e4c2f5099d06263e78293104d04de1d58188811f0414405880f06ee0dbc04781cf020f0564050849501aa0c22047c0e101b60c2201fc12f105a00fc09b872903c6200440e81c9044a023c2008828811f0254052808f020d089607182dc83c704bc416803f026e1ca483d81e2826f04dc400823f0f3e08943ac84cb1e320edc054816d021e20a41db90dd07ca0f9c28f812b104a1edc78a84c50ade035c21f82a105a508961f183e907ce) (ReplayFast.packedGroup 6 0xfd2000c001035a007c25d81ff13fa20ba0ffc4ab00ae0dfc41a41ad835a05dc000820903fe041e08388528413007c1da81ff097a000471b8315041227f411f4209895637a44fe8fe1109d07fe0d681770002007c0e08057030e22042ac8fd9112906b600f81ad000212ac25e84d105860ec425e84d10d6a17f435686e717ca082426c41ad803e00040d684bd039d06b60e083b5097a38dc18a823f1bd206b442741cb9c762322000c001039605e417d41cd873608b4052847a82cb08b40b241cb800207340e5801f09760e94255827102f207fc17f42718d5a1b9c1cd80a51c42156448a40018002072c0e68e751fa623ea0e6c2711ce9015e1dc839b045a0294710847b05da015c01681cc84e300ac0e58001003e12ec35686e709560c94138433d816602dc00b4325877208b40c38165042a0a7c23142d9849626b2161c05b0d55072e000832482bb41b4161816480b71bcc7d085af1bea15946f7910b01d6410c05482d907723dec0e581bf11e2374c1af8373013a016c095815d08fe112a192c5ef02ea112217dc4bb20f109c64fe88cc84b737a436b80bd845a0c92000c01f04e212ec255800104b602f426641c1845a0b040e08324817b1aac35686f30dce02f412582c10a05096e00083b51c6e0ab41ad81c10a06080c26141c1876a38dc7248395030e07042bd801880030ed471b83951bd2000412d82c79192080c47a425b8dae0e541da8e3700020c54255838d058e0f847e7859d01b21bac32b82bf04b6063446042c791aa080c4914271803e0ec40ba83b51c6e0e5425582c704e20d340b18be51d06407407585af0aca02a414084111c650b0605282c084e309c40ba84bd09560d6c17d801314060c0c4bd42fb8382431a166c58305010b1e0ba84bd076a38dc18a839509561b5c6f485a9000216b426786ad0d5e1b9c2fc824b04e22614166859d18f63f5464a427182ea12f40d6c4ab044900060528000817b28244764001845a39bc23d800105f501d61d381ac803f007c03a80bd10ce05d44718023146e26fc4e6831b13d102f605e82a9067906b60d98270817b02f403a833d095a06b442b88a3071e0b1c7da41ad814a3c5445181ad058f1b943798d21114106b67e788770c2e15647e640bd867a01d400f8175123605d42568d210dee1b9c05e88d106ea167448e40bd814a3c5448e80d71f9e23cc6f488ff0b6e02f203ac075067a0aa40d682c68653035c124c249012a3c52163c4bb058e0f9443142c790d637a443083e110d10aa651b82a9225d06b600f8175067a01d425d88e70b3a0ca446e8de911b60f844724075867a01d40d6912e80eb135c03a423f90a210b42db86f90bf2405442d41ad867a06b451b82a8835b121403ac1ad067a01d4163882f047e20d2163c3e9058d01d61f683e91bd21b5c255825b108e01d443c4485867a121426b82a9876e132c0b6810f21ba3c5c1ca8023061204ac24d8f151c7a020c02084950b1611fc154821e89af121400f81ad02ea135a281c4bb11960ca42ce88d489af0ebc25d84d704961b943798d210bd216dc48044d789560bfa242c01f02ea06b419e83ed9bd21b5c51b84e90956096c46088f500eb08a4144818d00e90b1e42c84ed09ad06b619e8393035a449489183df06f202940b28f1508f6010416383ed15a106b619e8393035a3f2405284931e2a140c242850709b620d21f2c3e51411141e0528f150a0e185c2ac83e9110e3f64454450787d2221c0bd8878835b0cf400f83931f9202942498f150a0606b4242c3b7004605b424d84851da906b60ba84ab09760dfc48183d30359141625c82e68a07029478a8393076628dc6f486d707ae13fe1e68325045e02fc27f45018976402c2f244ff9e660322234c5ad051231da1f6c3cd01d2084c00a902e864b0e540528165137a3c520a0c32505bd04f625d81c91239014635686e7147237a4479401f803e0cf40a089e7097212b42678d390d561ab44e68def0de61b9c028910b1f4228e407585af027a26fa0a0c01f028228dc1d784ad07da34e451f4141867a007c1d784ad02820fb448d4141875e12b400e88a12072050469e8163147e1ab42d780eb0dce04f451c8a1684b7234c42c81410d5a096c3738de908d10bfe1bf88ca84b72644009885880a31b9c51b8de90921007e22482ff067a014400f825b0956008c1bf88dc84b7134c357861b0d5a1b9c24883b7099643740b6810f01d638dc095825b062a383c78a401f867a0bfc02884d30d561bcc2558d21003e12ec0d683b709963c6486e8deb03a2162c06284271f36252a0d6c37f1201007e26986ab0de6348435686e7035a0edc2658f1921ba05b408784ff0612007c1c9849b090b066c21941ad89a61aac3798d210985014626986ad0dce12ac12586ab1bde0f041d88be51d06410c88585af0aca02a402880eb08fe14042378e4b0b1612140d68c8485ff0cf425582ff1bd2140c26986ad0dce1aac3798a371a4238ec47a450389a61aac0d0850089ff092c234ca3913050bfe19e84d30d5a1b9c51b8de909221aac6f7910b01d61bcc7d085af076638dc1ca86d70b12162c17f831306fa11a4052825888d316b463a824b12590bfe16b82fe859b092c49741d983b211a2049c099012508861d7822085870b34161413988a604e20a0c17502810b067a7822d076a0e4c16040f382ea)) (q (ReplayFast.packedGroup 6 0xe6483a80df0256056a026c185009a07040c2804d027604f2026c185114e217c0d5804d10fe37a4446825d108607e409c425d871e0ed411fd0fb049501360c281ab009a089e0fc8190809b210c42f838b055a0ed41ca859f044e223436b884b0b5a16a402641ab90be061443781ab10860edc11f887f115a37a46f5856f098a223442580751bee3e6a11fc1ab1086217c0c288a710de167c1b386e50de60aa47af88b2835721bc42f8185114e06ac43f82259bd222340fbc4ed200506ae42f838f075a054411482ad0b3e0d9c37283950cbe0a7444686d708d2212a073c02301cd06164538899030a07dc1168389044a02e426f8565115a0e9426281ab1c3e3ddc76942259132210c1d18057035507de0c2889910be0e1c12586e50de217f48ba888d019e210c1f9825c830b226443783a103ee217c25981ab11323f9c0c280d7057621fa106c6f303ff348445641f7913221bc0a0c3a10516050209ec13d10dd06ae44c90cb1c3622c20c2c89902f222c47698e1a827b04f4421414189660b5209ec01d115904e609c88b281eb14f4778828081e706141ac8d3a817722cc6ec888c808f12b40158047017605d425d801f000204f407a890b14b63f5c0738a2d133603cc71581aa81eb000423c801f097607dc6f485c3076e37ac6f480e7032207fc6ec80f50b7a1be432d8e3f1c2a27a40a0896283ff25244c789cd0b6a0a246aa41f7803e05d425d891d1fae37a447f413d94ba29e47eb81f681e7033c0ff40bb808e007c000820d17d203cc35586ad0de61b9c09e822503563d7c4cd80bb13ad08960008de900b104f65158361027908361508a5c83ef37a4521404783ee05d400f804704e2282c47983b7027616d471b8981062a0e3c7c98a18808f000452e8a1b123e064451c8a75008e27aa0ffc9d71a4229620fbc001003e07dc5f486ab0de61ab437384bb14560d840e4829083ef12ec1128a1a836f0e64887820d036e04ac184815b092607da0e5c0f51fed039e1cd80a5038a039c0aa8fc901be124c18481fe822702e428f823b05ca124c24e810d0306044a0e2c0a50736436c26a81550476126406f8099210105e605283430332385c168822f013a01fc0e28952803f007c0008179078208fa0d1c4931c6e4374781816c819f02e4104405b837e04d200fc001019e007c0ba805b0396068a0ffc16b20be03220e5c4bb04c20ac405c82090956072c10181fe8397102c71581ca85630ac44ec90f103950ac6270820312e509c62da82b084130eec0b7816909260822130c39b014a3f242f7815508f2124c24c844d21b6037c0f8830908120324840905e834700040678175003e016c0ba85b5121a0ad4487405b922212ac02d80b90a3e0b94249820906fe28ca02dc4bb13ba1384531401f819e0e540ba8001003e070476383150322016c13085c3023a11e428185b5071e31b47c981a284c306440ba8de90b6a070415882c683230e547638fa30172147c172849304123b841308f0280b707040ba88d70406249200fc17500b6007c09d819104e10a4e2de82b484e304ec25b84ab201637647af89710406273a0c8c3b71c6e0c546f485b5056206447af86f70df21b9c2fc824b202a26120c8c9c1040625ba00fc191003d068e07a8902803f12dc25581752016376400f4191876638dc18a8de902ea064437b86f90dce17e451c85b5202a23da0c8c5b51ebe0ac446d405b84e204ec0c884ab0976402c504805a83230e546f486d70b5a11e425584bb201616a40c881a304060a4c67c427191d213a4492426b817243e4172421785ca085c09a837305fa3b1a104c23b021a04ac70380c9006a055a0e5c24b1339033e0008209047e0ed472481cb0172147c17284931dc238f4067812b04c301a416641cb838212ac25d8261099e1aac35686f30dce12ac6ec80f30396092c46541cb895603cc6f4824b0395098625d90790d5a1b9c0e0827103820982104c001041208fe2f7866c8413000411f813b04d612ac00082c30b860822161c4ab096e133c35686e70d561bcc09d80011bd211e42d48cb504963d7c2ce897484d712ec83c86ab0d5a1bcc373824b032104ee1db8e37225e02947e48f15092605b409d8432847f08fc25584bb099e1ab437386ab0de603cc02c8de91ebe124211fc4bb095608fc83c86ad0dce09ac138c5c30042092c183426b8d5a1b9c130cde9049628e44c3423f897609ac26786ab047e170c01083010342098211fc0a51e2a0ecc6f486d709fe38da02cc5c300b103ce1d880f2841312ec69c84cf0d561bcc02c805b93a23484524401f9ebe2372000c05b0002004c44890710002004c02d8891003e05dc0fc883a83d712a419f405b8056004c000801f00b605d40fc890a83570e3c7da8a5a80b7007c0fc80130002242c009800100b640e4516405b803e12f4009800100b61aac0f58a5a8027004c167801e80a30e3c1234013803e07e400f8001002620ec25e81c110ae0e3c45184a31d0d004e000801302ea12b425d823f00a21332009c01f0002070426986ad03561b9c256823f0026263c8768a408357007c0e083951bd21b5c2d680010d561ab410486e7035628e447941ab8de63e842d4858b035611fc70e423f86fe23fa104c6ad0dce1aac4688a391ef60d044c041bd866a0e2c0de40018002132c28f801e83ff0dfc4c541ad8406) (ReplayFast.packedGroup 6 0x3fa415ace2506ee0d3c1c882b5113a021c23a9168856b0d3c1c880e31e2a08cc04d80a101fd0aae09e802b05560ad40bb88e7032e239215acfe913ae25cc10189d8855741c4015813d1fd20ad20f5c38703d504f6165802b0556011c4188de90002218c436813d08f204742e180f718d90b1e8058958855700ac15542b591be12f415a42ab80020aac023886d1062219c0bb83a3057712ac15842b593b6451c0e4410786fe26e2015c02b020e0aec05689bb20f627142da89c1056a270a15dc10705760b1c165c04710c10b1e6f48047095a0dfc43142bb820e00ac155c04710c9063e2e18dce820f063c08382ab20f60aec25d8a2107a62892155c107005612ec50584e11419063e083818e842b0aac10a42bb895a12dc1738a1706c6287a106c4ad0561041e0568106833f1aac35686f30dce37640c2c4f71459041e0158107008e12b4011813b0a0a228410688aa820f011c44880e7020d00ae0c2819f137e12ac01584bb011e271414bd00b052d00ae0cf8185005621820d2c3230575067e0c2819f034a023c2b782c70126261c4c085b509561402163c3a1051608a427981f113fe07fc50241a5942e023c1d08a2103fe024c4c1419f830a063e000804710ee063c43e40939fce3f240cf80db092e024a0c7c8791a4215bc37d85fb034a21d20c2c185015a0004023886d10d60a5c1f186fc805f26bc0178a74830b02b40c240dd87760a7c44f83450206419c11d80dc830b06140238001078217bc0e285c308f2063c6e74185808e000416181850dee1b9c8a542c3896e0b4a056ce091426028404d80ac857716e48a642b197d23bcc35542af8b7a37643508fc4807700ec22242498716035c157824881c3053406d80e106190aa62cf85d30db21b6c34d86e708bd0a8e1ca85ac8543159c2b582a2850b02040a282ea83030eec0c042459dba091213ac8d9050a23e2003c0072081072e2898e550ac505ae8838d8281ab072c35090fc815b01e424a849302da05ac1bb80b5061202b406a40f3876208a42b780ab06da03cc13a41cb8982072a119c14d010e43fa09ac28f051624fa01ec1bf017204d411d82e51eee043411980170106032401e84408523277c489801d14c900862e190e3004109ce1cf817304e50a160c688c4801b16bc0064225865e089213cc38304f20c4a141c32104c109fe789831284e33fe43108f7c83ab0754189426b831a254206ec0b1010e03740a640e5868a03920f8ce05113e12d42324093814a0c240f881010125099e116848b0736067c05281551f22036c19e415781c2055a130c3a522790976195852084b7055406b8ff2847301f400b40e5853e443206ec0dd01ca005a112c33912890836434820d10b1086e2cf838d00a5085e2ad874c831f16d40c7420d875e07fe2768a2a832708a414587048177156c05d824a831f16dc445405d84520a2c264805c830b34847a88f8082a7324c12540bba0fe1bb202ec56f0156086a026c05d009a04ec02e804d10be229c0a9886f03f222cc54185b504961b9437980bb0bca159410b415380ba0134456885f114e054c44684ed1f39054e51b8de9116621fc2cf90f106cd03ce1748166809b210c02e804d01e6229c2598153111a400c37b86e71c7621fc0c2818f111a212c193884320061bec32486f90cb616dc1d881b305be0fe40b0836b041a09d20c7c1c110dd06160cc834d1bd641ac8d2916c82a7210c6f4887f1c761b943798df5115a15bc12d886e81e7229c02e885f071e156c2598151044a21fc2cf80f306ce1b9437586ed0de237bc37986570c86054c4258185111a0ea418e829d0472198a0c2c38f07663fb41a3837106e6342c3a680a904ce1594141886e82a70ccc0c6901f04720ca2079c59f06ce1b9437982610b3e0d9c37586570dca1bcc1c7855b096603cc1b5822910de1d347d085650b5e054c42583330e8903ce1b386ed0c860e3c2ad8245031a1b5c425405d914e2264026818f030a03cc1e383c30326223444c85ef0b6e07fc437822d077a07e426f826b0b8615cc6c2805d06b107fe0ff86f70dce41844584193896628dc0c988b2834b12fc21286c4832728ac37b86e7122a42f471d85590b2e21fc3698e1310de0a34425834309f503ce0c2818f114e12cc12e8899111a0e7c11b83890e4a17bc86585b7006e34ec079830f079237f41ae859b0b32199c45981db03321bcc0fc8ce90bce21bc0c9856d0ad2069212ec8a70966063c0c28a37116622641d283891bfa28ac01b83151da61bdc43f86e7053e42ac85e4185913201340c283c7031e02941cd81551162210c45382851d0a0fc4458847f0b3a36441658d66830b063c458889910860e8c45384b3030908362b788ac830b22640c28570831f229c42f818f0ab622641c484b3041a21bc0fc85e10dca1bcc06780ba841b156c1068898831f226442188a710be156c1c484b30bc21b94379825d05160a3c437884b031e0986801888c836306c4140418f8966178437286f31bde0ee40df874d1f4215942d7818f04fe02a41be90c302cd0976453885f0ab612cc44c83890bc21bc42fe884307460f2412e886f214a210c2ad84b311320e242f086e50de63e842d7874d0aca0c5447e8ed284bb156c106c4b30712178410686e483570254218418591324294769803702f221fa09ec5b510d904e619c8e1a81bf)))) (q (q (ReplayFast.packedGroup 6 0xac09c80af029e0e547138113029a04dc4d9414d895a05347af86f705ce1b9c16c414d92c616d40a6411393ea27bc4f491650225053e25689db05ce2982057c139002e00ac04784bb001a053c0ab80af07a616844d78a63071608a41ca8e270ab6259c1438289048902be25480ae82af04e40a7801700560ebc88c8fce829f005c015808f029e0f844f8414f802e00ac27389d9072a389c2da893d029b0ccc2524139802e00ac04784bb02720534256814f05ce26b20a7c3a1003d053625d89f522ca0a5a09cc08f029a04e400b802b09760b8c1e989ae829b04e41d084a9002e007c015413d8ade07c209cc0170056023c25d82e3032e27c209bc2dd09da29e200bc51f05ca02e4249849d020203ec095818302ae005a089c4b705ce27f44ba40af93d60b9c53a401f851600da006c00d095212ac00f80471145007e856800d826e047400f800d008e02bc41b882f035a20ea057c2ad026e046c0008047003e147c17280b909260e64089815901be11e482f806300d201ac2c18d27078a08342418da9189e14c413780ae826f02b409b8233003e0e3c09c88ff048e247209cc01f0213080c08441378466047400f88cd0712062208ec2ad056a046c11382b5003e37a40008239008e081a07bc38f09461332029ce9d22a5007e00680f702ee05d400f885311222254000838f05aa1674029401f801a03dc0bb84bd055a08cc08e801f033e133208ec0f7001a08cc0bb84bd029e047418a8137133e296c51884ed1f3504de119800d02ee12f409b8051145a080c51741379fa2262a08eca130136028411980e3073222741bb81b5016e01f40bf814c81ef00340ba815f055a0ad408d81370762000423c8239023a170c2da8c6d01ee21440ff8884801b0ab4006801f096e12b426786ab0de63d7c155408586a20a7c0df8d511f6e021400b80b30cc9003600682c5002604e41e084ad0466053c45b84bb099e07ac35a85fd079e0a3c0e988d482730034162801315520862006c0130466382425384bd029e00341d1813d02c604e45f486ad0d6a1b9c2fe82df21e60a3c830894c8273293409c894e82c70e8c0098e09094e12f40b1813d0026382425384cf0d5a1ad437385fd09ea0ba209ec01301fe0c541fb400d802608cc70484a7155212f4006813d099e1aac3568def0dce061209ec13d0025003625e80131c12129c26786ad0dce2aa4006824b05a5053e0718351010e03fc23a814e830b41f40c242e9a0c226ca16fd061132508ce1a28232801b004c25683b11ae200345f241fb8bde35e20f5c8bb118622d445c839f03d5075e20881fb03ad018e031910282ff43e41b990f902fe0322162c0ad002507be6878bf303de35620aec3b9045a0572103c207192620d2158c001058622940e7885c84df0004452820310b9086646682f5121d081e41d824b105d07ee2a1846e83cf079c10390e683cf356c0fd8bf480b343840f391371ab5004e009845300b219b2106c4530b8616d4868405980b237a42f740598026114c02c417f86fa34aa08fc37d023d004e009821902fd004e009817f8002011c83888968237007c083802b02fe046a04ec09d02a905fe023817f041a114c23c8de9023a170c137888906c62212137c0f720d108361d78a2b0dfa1a2c25b8e87107d05fe0bf817711220d8c44a417f906e015441f411b82fe37a4023801f020e00ac106845308f2046c1378c8e841b20d41d3820c82c703dc0b1411b896e046a0bfc107003e011c0bf82b1095612a445142b187420ac20bfc107008e00ac41b801f075a225425482b0803f007c0bf82c51fd237a41c880a5008e055444588af0c2e15647ec42c5856a37a411cc04710ba222c02888ae843337a41e580471a72222a0c4c8cb048e23520bfc01f00020d3c07fc17f01c6284c04d80a1025603fc03e814c8213234c4808051124502560408238805f0624372401f8212041c01582c505be007c04a8177095608647f4802e812b3fa4509809511ad007e255801f108205dc10c88aa85bf042416282d51fd226841018a62827b3fa409e89a085ab007c44b42c5821200ac48f8a5d097a05dc1c481c914f102ee02388a4812b025405d426f83421aaa084c26f058a042408341d99c960762084c00101c605dc1d684bd02fe0e242568a1302560cfc03e8109062a0532162c26f097a00ac16280010732038c0aa82d3014a0e6400080e302aa12b40bf812b00fa0424066814d062a0d444fe84cd1262267c357854b0b3a3e1a169c3990002038c0aa84ad02fe296c2ce8fe90256266c03e810914a6454c0a686eb062a0d442fc85d50a962552162c10704de12b40008fe9075a12f480e80ab05a509be1378107005612b4000839901c6055416a80a50732038c0aa83a102fe04ac03e8109029a0c541a881df058a15c446a42d58732038c0aa817f123a41847f4812b0de2234403e81090bfa053418a82b284df00ac08384bb121e0f4c486415184520a2413740f382a2348437b86fb0dfa192431180f285a72984181899c85a3011c44b413d871e07245334107855600ac46d82d102ee26ec09e9165204a041a168c2ab095a00ac46d82d305a204f41c98f5513720ea405280cb019202a480e42d3855641c44dd42d1855625bc01588db097a0c0c4e142cb810e254a119c29f0732038c50980fd81fa08ca155c13d0556) (q (ReplayFast.packedGroup 6 0x4769432980022942193c00110bd0c960008978863b00044754317800221ba186c00114ed0c2e0008a84860f00044e943038002281a180c00114890bfe0008a3c85f7000451a42f5800229c2179c00114f50bc6000892885db000452742eb800229a2174c00113ed0b9e00089b685bf000453942dd800224aa16cc00114f90b560008a6a82fb00040be42d380022462168c00112410b2e00088f8858f000448942c580022262161c00114bd0b060008a56857700043e842b98002262215ac00114390ac6000887e855f000451342ab800228a2153c00114210a6600088b2852f000444642958002265a149c00111b10a4600089b0850f00044d542758002268a137c001136909ae000877684d300044b6424980022512123c001127d0916000893484830004462423980022542119c00112ad08c6000896a844f00044b242218002258210cc001150108360008a4a840f00044b44203800227b20ffc00113f107f600089f283d700044ef41d38002249a0e7c001144507260008a6e8387000453641ad800228520cfc00113c900b600089a8800b001400786508037029489683b903860674016801b054e08c20cec5610339003625f85ed0df21bec71f85fb001a116a00dc5d70bb2006a0cbc36f1ec106460ca80cc831334846f38196830b20e4690417b800226247e789b482c305840b441778002262429089b482d700042d4816a82eb00044d19141142105a6000827482b300041128a110666255a0abc00114ae0cbc50a41378b6e226a08ec001213503960008290810b021407241078aca018a07bc00112a2054c4b24039877206fc1a585ef1ac610ec01c85930aa2169a05dc1bf223d02be64985de80db000403640738002438a036c26b132d011e0008a6480730d2c0df8ed7061610ec0858cd28057398477b806702d1007e7668e6100ce0322009c49302b5003624684388003007c023815900260004006802b10fa02bc160811c8057004c00f8001072a011c05d81591c7605ec1c6859f0dd61bb444586570c860ecc7f68e3710920c54015886d038221742ad901f031a0f441b58248805700ac00f8001008e00e2006c01f008e00ac0098073038200340364073803e011c01580af00db03dc0ac821b10ed00e605d83e91155004e01c801f00da004c000804700e6055c43b4073803e011c0ac810700da004c015800102ea21f4858838910e201cc09b8295109d05d600f804702b2041c0368175056200ac00f8001008e015c0c3888b0ab206220bac06d0a8d04de7bd8315026d01ce083806d030e156403941578a8e2292083c02b003e01b4000804704d2007c036802b008e041c27c8866820f00ac1d882bb00db00ac0bb80398056007c02388910956055c0c2402b803e011c01c802b107e067c00f81070057007c023815900da05d40154039803e011c01c883f0322067e00f8047000221040cf8833001a057441e82931069067e00f804707c220f20c8c01f020f011c2774039803e041c28f80b905ca124c25a80eb04123f2400680390002011c43d887d055e21c20bac001008e0b0c7f04107803e02bc023802b000211e42f785a90b3e3732036c01f0002064201cc01f008e000401c88a51122044c4424039803e011c00089fd10ba214c0898850805702bc0158832803f05d425e806d003e3f2425382671fd200e408382e7141a285c26d9011140100e60ba84bd00da007c14c803914c205ec8088a4682eb007c06580a5019202a41338fe9012612ec0cf829902e901b600f80cb014a03240548fc9094e10641cd815501ae3fa4049806c833f23cc47a8221020d01b60cf84b900da23d20cfc4cd0d5a1b9c8308a3911ed065e1c2828d201106562dd81fd078e115a0c4c38902ee0da2036c06d1245053e258814e830b000416841838962401a05dc001017505fe1a882ca82a30e9c0a840cf802e033a05ec2c10179058e7f4823281bb13c406e4159895a013208dc107138d02be156811a808f048c02340518926120200fc051015e00344c2801f204a05ec4c940af815e12f414c801f00a2003481284a906fe25ea057c051015e007c00688c9071a40940c44157897a0b1a036c06d053105360a68c21048219320a6ccf70b1e353a028c4ad00a212f47f08051003e003481281090dca1bcc7d08a09090e080c5004109871e092c7da8a1880a3007c81280af001a0144084817e81ef12f425582c680a323dc02888ec803f007c00680f712fa267c1f0899c81ef055c00f80af095a03dc0a684bd032905360a6890882af007c05780f7019a053612586ed0d121bbc345855b02ae27f425e890e81ef12b400f80af121612f407b8a5a803f053400f800d02b2058c25583fa82c700341c48177097a07244c24159880a26020a6c0af003e00340a6401f803e056425e816282eb00e4491415789560fc47438489085504de25d8470803f0034057801f02ee12f41c384ad026e072450c401f91e624740ab85a30dd6195c2fc8175117e021c00f832f0baa15247cf817f82f623fa0bac5a3070e0a3c0c6832b05720d94290416382ee073a00fc437095a23cc00f88e2826f0e8c0bb813682b302bc25d800d095a133435686e702af092c178840111e5053e2d18fcf1d4a11420a6c8c911a60f8446a4139810e3e7a09bc4bd0941044e14e831705e502be04784bb002e) (ReplayFast.packedGroup 6 0x16740d084290dca176a017c0390582000c16980cd005a08a401781ad0b3e092c37285a903423252017c02d071e156c25980390582000c16980cd1bd20bfc017824b0bb616744d34039807203d417f40398782044402a82d3074603440cf803901f10346088805501fa00b41e0825f0516034202ac05509e20374084819e822303f40168055019a13c444f8e050392067c05484b5032503f602a80fd0126033207ec05501fa099c0cf40fd81fa04261d083c102ae03e207ecfe900ab015406683a5078204c407cce1b05e9015607a82ff146e0b7c02a82f481eb16dc19183891f260bd2078c0f1066e0cc415340f184660cb412440ef846605cc12040bb877202ea057c01302e211d408740a78b3e0e3415680a703d603bc19780f9060e03d404780f1015e07fa07cca3703fe2a0c17182e881eb17bc18383590b6e1642053c003063a057c07780a7062e080c2598e3b0dd61a5c17482c9033d03be18e81eb01de0c5c0b980f1073903be0f5832f0bde13242cf82ad01e238ec88a821b01de1b9418381ff064a1bcc0858fc9014a0e6c2d48f81092a124c0aa8d830b5e052423640f189620ba2077c2ad03d60cbc1d8859f222a0c3c183813501b70d2c07e40a7a04a0ba489c8306812b074c690831c80530254221802881330fac1c98003014e032c13380a52022055406480db01de0d4c0a4848b20460264033858b07fe0882077c0a507d616247b140ed804611e42f780d980e6063a05ec389071e09d2036c06d060502de0cb827c816b097c14681d12139025e26580b50229023617d826d05a901a60a682c4807f03d420a402980fa0a12009c029007e004c2d78de9017a000c03482cb02d20a4c16881d3071a167c259824b0ab613141e886e506ca38d2034c4c907623e8437b86e700d2167c44d406982120ae2014d0bf068e06fc0098de9076a0f5c7a78f0f06e63ddc80b80b30a7615fc10e8029035e1174788403f876a38e2019c0f903c207740784013859e05f41ea834706920c546f4801301d60b9403480bd054601341ad85a9016e0e3c01982bb05960ad4157810901da03bc2ad84b31f261b9437586ef0e9a16cc2d88def0d2e410c0e78125084a159c0dd803f0456025c0464033871e013407582e5022209ac12082270462156c2598f9301b2053c3a680330b6616c427e83f10a9a081c15086be8223063461b8c7b025204945ec81bd0182195c1218e94816f16a41ad831507720ae4122817b04de0e34375912b01b2195c2fc85d505360afc0fa8313187e2d6c13b406982fa03ac1728347069237a405e82a306b616a423f8cf902c232d2009c0cf00d202a40be801305fa0b32009c17d06920d1c05e8de9054602a41ea83b9016e05b417c835b0b522c1c6308c6704f231cc0098245040e089c11e8435085d004e0f98bc700260222034c17d068e37a403480bd05460d6c08840b782fa0d246f48917016e05b2088c11902d2059c30f86e702f6044415a818d044d04662d48c608223156c1b386e51bde059c0b48c5f03963182034c349009a0d1c05e83d5062a37a40d1804f05960a4c168859f00d20d9c16e86eb0232044432b812b203206f20d1c1670c3e1b9c1ad817b22a6092c25882f282fb0ee471b416d877209fa0b5c321065a0c0a0a6c2a705d60c6c17d413b874a0ebc0f5413388fe043e2f7835b07b5008618b802105d103e607c8d1281fb17bc0b540d583d607f418e83070712131c139402785ae009c23940d385f60354175406589620192068c2d30582067c09981c8804f009c467400d8b7a003204dc2b9064e0b9c136829480f7147c2498fc880f30ff42334069898216d4154404f80060902024c049009e3122001c003076e132c0b6810f21ba3c6451b907b072a07e4011830902563924009815502b6010424a858b093611fc0ec821e80673e242ed4021860e0c6c08d4013806a00cc78a4003872a0084001815b092638140094021804201a479140218042026c05080790027004c8974069818600861db839502aa068c0ad40038476033c1ca8fed076e028409580a5013601ec00182a5046a13ac27185bf03a9004e09d83b7072a162c2c4847d00d201cc0108f2302da030c0094069860a0e547f68341041216b406180c506b616a40a68d531b76301c1008244804300847708f150926030c78b40218b860084182858302be0f0482f8f0300d205f423e8625181234946aa8dc71bfe0842001c3b7072a034478b816d01a6000c1c184991dc103461db83950926127c0688ee081c70a7c50980e31fd20e6407e417180ae021201cc13102e20f1c02b8085044a0d6c01c41718262015c04285ef0b520d6c666413180b60132072c5ef0239016e091833f0666039451b805b06760c54091833f01ca0ccc51b8335054e0a7c70683bb01d63d5c86f81c71dfe06da02dc33b05aa2a0c02385b506da38fc37c86a31a42159402d81ea81cb0cec19a82a702460ccc19f80e5026205e416182eb04ea167487686eb0d2e0af416040e5858e05c4072436d9c2a0baa1b5d15b1dc50da60f581b305f508865fe80cd084e0882142c13f05090d8e1c48ffe86170b7c1f8830a86c302a40a3400180024282112c001044904d6000813486bf0004483404d80020132010c00100410d7600090928633000418c435b8002441a19fc00121950cf600090a28667))) (q (q (ReplayFast.packedGroup 6 0x8dc0ed80a7017e00442c580251afe3bc41408117012d00962c58587046e076c05380bf002201bc06d8d4b1b5e3f7468e820f041635d41ec825719e6016c0618049004900462c185811b7e356c6d5841302423bc46d68c6f1bae34a4628801104c63caa056c09908fd028601c855b04dd026e1188039044d025e101803905d1024e23b840300a901ee1dd802100f608ec058809301be06e408681a88127000c51b80930b5217bc1ad84791b99024e0818021010e0d2c070406d9a42073a014c087005101ae2ce823080d306ec22380d7091a06ac0aa404f9c360ba2021c11b05160ae2015cbf71aca02e46b44021801200840158399002e010400180e4805700240108043009a005c001806900560cf419b807b048e0d84103402b8086013400180170056013c03480df094e04ec0208017000603b41b1807b0ab602a41018147061901a600b8041048a0c9419b837b0521013e09d80410b5a03c4035804f02ee063415a81df0235013e113824503be091a021c0170082000c056808f0b5a01ac0218245048e081c114813d009d010e00b813b0082010c15c825d04dd010e00b818d039e046c2b7822906f607c418c402b802e0104001823b012e04ec05e802b015a16b418c806b00da09840bb8269031a0aaa015c003017a03b42d6835500d601b402682830136013c89382aa804300240018017004202b4076823b00f6037c0588493011a02840c04021846609d40f58289054e05d40358f751f163d6c7b681ef0b460baa004c39b00063f9c7e480a50126035c24984a7009a039c07883cd2262002401082490472060c1184009877628dc0c08009006a010c227858708ee00ac02a402181ce005c0498fe700060f34078843f06aa01a4010828d016a0c3c18185a305d903766ce80db9b62029c60940d3982e367c0538db4811736446d380a7180d0096012862b011503461919000819b0e648248e8522b9030623f81fa816f0bac01c82c2816735146a580a717e900de01b82c2810335fc2c0828080fb118411680b680eb01d45e68bd101462f3a03ac075194a029c6564075817202fc650406b99c211fc03a8bd7029601ac671807d19ba028c66f83111e8901f623f807517ae052c66d806b19c63bbc2e78ce480eb01ac67180b9017e337c66e904919ca01ac67185c90242339a035c58b19d100de1438037060201ac03a82f3034a0b647f48023009a05cc168407586020c8c1cf8e1b05e501ae15a859f06460e6c7e480a5094e096a01bc28700ea00dc035815d02f2080c146822680d701f41688075006e0f0415a832f00d601341338203051a036c113406b8b3e0cbc052838902e60fbc1ce8669094e1954373812f2026035c035407d8126071451b804d05e60ad422a82d880eb0e8c1d082d100cb005c101403780ca0b4401b908f05e501ae0c582be806f0e6c052817302b601342538fe9006e0ad2032c39b014a0f0404981c502b604c41ad84a7061d0036035800c809f03dc134403b85d2348410c4031860e3484106402980520d241a2814b021d00a60a5804f005202641a78f5b0b520d6c04e8dbb006233e469181dd1aa500a60658075002e013c01483a500760a4c147806505e100ee027809d00ea0d5c01d813f02963e140188df3050215fc17b403b8182284a014c35700ea005c03e8081009e04fc0a582fb04ea0b1c04e803b019a02a405981b500520b5413882ea819b0bec00b82c707520a040238565098e17ac37b86e721da0baa01dcf070062075c208803b05a901d6027831500de421c06682fb04ea07ac1b48289013a081431f864702a201d40548565019f17bc08b40cd809e0c5403783a50082034406780cc81a3019417440cf808206cc1d28389079219ac320809d0409033603282ec809f04fc027835700fa3824509812b092a457a027c34f049208e40a28ee1009e129c88a402d884600b205fc421005902e620f802c814f107401640a3883600b204ec54b005900ee01d8da0800b0e6c00240799ee201e2046c399013901ee44f820880e3029c08d4041826a0c941468244805f00bc0b9804c807731ac22c8dbc802b0104038803a801f005400780be80e3028c737800680d7101c0164063805a069c73581e6807b01c40164017800600f40568016807b01ec06783bd01720b940fc8017019a00f40b7849f09260e6483a80df0706417c257806b00c616040ca802c80f7033c00b83bd017205bc24981f905ca0b1416a80df020e034a00bc0cf002e0b9407581f901ea07e404680b903f2048c03d809b02d60e941de816f096a0b9407580f8807b0ef405c816f096a0b9407581f9062a034401e80dd01c601ec026808d074a026c07cc0f906060ca422a82ec81f303e416c82ab04960a7437286f30cb217ac1778565036103e61368153056903d615882c5052e044c14c408d811a0a9a071c1f901a200f406e90e900e6170c86840dd81a20b9405c80fb020204ac7c840d183f20b942f780cf02860362066c29f023d01565fe802c80730fc4016402f807200bc1494039858e000418e828b05e212c42b8831506be038c098402f872e0b1c05282f105a205542ce906101ae1bac34b82bd005b00e416081c300060334169802f033e0ed40e08013005a0bfc1c7823e805f00e4160800305a603340e184b3005e0264052847f05ea01e46478ca31832) (ReplayFast.packedGroup 6 0x6414780d08033000420b826e801700040058017000a02f400c8275052a011414940198016005c0028001017a006400e801b008a004616180b70966004200dc2f100360b4200ec2ed0602006e258803900210066023820d008a074a005c001001601ec01084b30032156c12586e50dda1bcc344803b012a00e47fd81fd008e05cc0a0401984ea0a44192829302e60072005c001017a006400d800b04ea0a4414a826f064a0114190831b05260dec01180428017002c12580390051006e101828705860c04186828b06420dea00cc0010276006c006800b05b20bcc7fa830080130004004813b0032006c00f800d0016009c101400b8966156c005400d85220a54192800d05cd007e00480190036000400f401b800204ec05b8097004a006c013c2d906020c34006c56f0019006e185803904de054c1764019800202f400d8027003212cc05080390bc200a6715803a804f025c05b802580f6008401c82f104320174137401b8036007e03d80210966007a010c203050e0b0c186805d05a1007e2f7807b0276007c148832507ce0a4a00fc55b04961bb43448ffb02c607f4023828b0239006e00c84b30029006605e813b04060a1c1618301061a131414580d0802b04ec005855b05220c94212856f0d2202a4055880f0525002e05e813b0bc21b9437686f10de61a242fe80311ff610ac0fe80470522122424785e904520acc17086628013002c00440118496156c207400b810e17bc0058ef10102088c10f83511cd616a41ad8dd51b3e02fc60b400b8bde021c0058e7f0021002e04385ef000a002c008c01906a203fa005c08707fa39ac7b8858d043e09ec0644009800a17bc23a80d8800b002400980010bde02bc08580050b0e160473f80bb0016004405b8339002a0a3c143803904dd005669d83450239004673f8587000235146cd801104de16741b58d9e80230a3c2ad82c2800b002400080050272001e0358245040e08c404d822706ce1094258855b1f19001600985ef001200040ed8007018a00fc0258029000a02140ac4009802600242f7847f026203046df810f06860a7c0668d95013a026a004c0130002161c2c58e7f0011002e113809b081a0912004c47f026203046ca810f1b86355c05b83430142026c1478286800f17bc00840059af635b40518d74800300241168007000a0004778800b0736061c0b2826700ae009412a8587067a04b403a802b032202da004c00100160024063805f0736032c79481548013002c00080091f7a3fba004c00b0002001c77880a507363f240aa80c9092a124c24c8015219e40f4048848b08f6009c049400780160082002c0010016001403d801a800b00241c98099001602940e08155000e001479480c880130e4c000800b00121624354401b802e0932004cde909ba408c8438fee80030004063801b00160e6c2e2802101963f2401a8f1b011201e424a849300c20014004847f0bde36546ab809701360a3405b4009815a37a423585c300e60d7463640018036002c00f8009009a00f40528021000202b478a80c9000e2fbc5f185870c2d00060058021003e0024026801b005a0c740f58337000205cc027402d803e0024026803d005a2f741468079016e2f82016c0a52096007c004804d001600840168033007a006c01b807917962fac01780b6805b0a34023802d058d00de0058021009a00f40e78007059600b45e2403380160084052800900360ab40648007873602940038050805b131c14682c3084a02ac01e81e904ca10f43478681016e00b2004c0990bde002200fc00b044e081c212801b048e0ebc2b7869101560084120401b8016005c00d84dd0066002400f804d040e090407782330712131413990c7077208e2019c0c5018e01f200fc01f001600940f2401b8b06162400d4025814a0e6c0b281cd15a2055200fc5870b02006e71882810186065a008c0631de20162004c2670016002404c813b046e00dc0058011040e09041f38246802302640058fe900e20044778803300b2144430a401180c6161c2c080111cd63c8412b401181660374146800e8017002c2c1857d00220e4c1ee80a5032d0046005857d0022029485c81328023002c2c08583010e00440bf821f1cd6029406485a906b636b406940119de2021c00585830021003e023856f03d5002e00785ef001602940088087018a01fc23f809f011a043a008c079002211fc7f480198b520d6c06940119b2a01540088c0a801f002c00c834d07260264052800303820554056819d00e23bf400a80e90b520d6c007808b00ee30e200cc3df0b123f8a005cef10016006400d8953044635fc140811700e1006e00c8ef1003642240cc858703c5006e00f801900163bc4012807b00360d2c03880490a6e37ec2c680cf0336093c1288051801e1942024cef105b6033a012c01f06b2099c038801900163bc412f80cf1afe0b6c0f6858d043e139404783bf001e085200fc01900160e4c1a38f1f072602640528fc902aa02b400f80c9056e014200cc00b018a031c00c839304a60f7a00ccecd010e013401f80830dc63bc406780710332385c10e8379045e0d0c08280d48017162400580c704ae065c1098e290bdd002e778858b2112087c0cd85ef1de200647f780990726030c03381ed0016162478f800f0701002e1c98259001608bc093800e8023)) (q (ReplayFast.packedGroup 3 0x1bcc80180948013000400280130006001c1c7800905e60c340c282028013000400280130006001c259855b04961b9437586ed0de61a5c344803b007237a41ca835b00d1001e143829105260fa419240058002002c0268009001a01ec002813b0042001c007804100220a44192818902c60ae2008c4b30ab6092c1b186e506561bcc0b1806d0235003e25980bd04ea0b1c0078216801b00040068047002209d2006c001003a002c0268009000e02f41d2831f0032007c143826f052612cc01c8017002a003200fc28f079219a4373824b061a0b441bd8064803b083400e8294803313241d28001001601340048007017a) (ReplayFast.packedGroup 2 0x20014004801d000e0a1c179830d09620e3c00182d101e6080c72283150b3a16dc02940078002002400e8007002e002c14881f703a5002e003800900020074002800b04de13141d58e450b3a0c5409b400b800e005c0048001003a092c802801a800f0014001800900020074003824b0dca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25812 : (runProg 6 (evenMask 217) (s25812,get4 s25812 0) p25812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h44 h60 h62 h63 h64 h72 h78 h80 h88 h103 h104 h106 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s25812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4535 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1008,(R Z5590 u103 103),Z1008,Z1008⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6849 u44 44),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3352⟩,⟨⟨(R u72 Z178 72),Z4991,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1197 u88 88),(R (R (R Z5818 u103 103) u106 106) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2297 45),(R (R Z7411 u80 80) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3654⟩,⟨⟨Z543,(R Z5250 u103 103),Z543,Z543⟩,⟨Z1396,Z6272,Z1396,Z1396⟩,⟨(R u49 Z2528 49),Z7559,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4054⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5434 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1497 93),Z6560,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7730,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4623 u103 103) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1039,(R Z5626 u103 103),Z1039,Z1039⟩,⟨Z1834,(R (R Z6975 u44 44) u88 88),Z1834,Z1834⟩,Z3463⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z5021 u102 102) u103 103),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u93 Z1286 93),(R Z6004 u44 44),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2323 109),(R Z7444 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3722⟩,⟨⟨Z563,(R (R Z5280 u102 102) u112 112),Z563,Z563⟩,⟨Z1419,(R Z6344 u80 80),Z1419,Z1419⟩,⟨(R u49 Z2576 49),(R Z7614 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4096 u106 106)⟩,⟨⟨Z924,Z5458,Z924,Z924⟩,⟨(R u29 Z1555 29),(R Z6648 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2962 60),(R Z7776 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4931,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5673 u102 102) u106 106),Z1111,Z1111⟩,⟨(R u45 Z2084 45),(R Z7116 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3512⟩,⟨⟨(R u72 Z380 72),(R Z5200 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1335,Z6080,Z1335,Z1335⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7480 u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3795⟩,⟨⟨Z600,(R Z5342 u100 100),Z600,Z600⟩,⟨Z1440,Z6428,Z1440,Z1440⟩,⟨(R u113 Z2615 113),(R Z7646 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4211⟩,⟨⟨Z968,(R Z5513 u103 103),Z968,Z968⟩,⟨Z1606,(R Z6708 u64 64),Z1606,Z1606⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7825 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4966,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,(R (R Z5725 u103 103) u106 106),Z1149,Z1149⟩,⟨Z2223,Z7317,Z2223,Z2223⟩,Z3591⟩,⟨⟨(R u78 Z496 78),(R Z5225 u100 100),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1364,Z6184,Z1364,Z1364⟩,⟨(R u113 Z2510 113),(R (R Z7505 u44 44) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3866⟩,⟨⟨Z729,(R (R Z5377 u100 100) u112 112),Z729,Z729⟩,⟨(R u29 Z1468 29),(R (R Z6492 u64 64) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u120 Z2773 120),(R Z7685 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z4262⟩,⟨⟨Z992,(R (R Z5543 u100 100) u103 103),Z992,Z992⟩,⟨(R (R Z1658 u80 80) u88 88),Z6808,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7849,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,(R Z4486 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4568 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z5598 u100 100),Z1018,Z1018⟩,⟨Z1788,(R Z6867 u44 44),Z1788,Z1788⟩,Z3372⟩,⟨⟨(R Z191 u100 100),(R Z4995 u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1202,Z5956,Z1202,Z1202⟩,⟨(R u45 Z2303 45),(R Z7419 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3675⟩,⟨⟨Z547,(R Z5258 u100 100),Z547,Z547⟩,⟨Z1407,Z6288,Z1407,Z1407⟩,⟨(R u49 Z2532 49),(R Z7567 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4062⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5438 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6573 u44 44),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z7740 u64 64),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4655 u106 106) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R Z5638 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z7016 u44 44),Z1943,Z1943⟩,Z3488⟩,⟨⟨Z300,(R (R Z5029 u103 103) u106 106),Z300,Z300⟩,⟨(R u93 Z1299 93),Z6017,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2330 45),(R (R Z7452 u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3756⟩,⟨⟨Z570,(R (R Z5293 u106 106) u112 112),Z570,Z570⟩,⟨(R u60 Z1423 60),Z6364,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u49 Z2587 49),(R Z7622 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z4103 u112 112)⟩,⟨⟨Z931,(R (R Z5468 u100 100) u112 112),Z931,Z931⟩,⟨(R u29 Z1565 29),Z6664,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7781 u44 44) u64 64),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,Z4378⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4946,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1120,(R Z5681 u103 103),Z1120,Z1120⟩,⟨(R Z2158 u44 44),(R Z7144 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3540⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5209,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1348,(R Z6100 u64 64),Z1348,Z1348⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7485 u64 64) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3816⟩,⟨⟨Z607,(R Z5354 u102 102),Z607,Z607⟩,⟨Z1445,Z6444,Z1445,Z1445⟩,⟨Z2628,(R Z7654 u88 88),Z2628,Z2628⟩,(R Z4218 u102 102)⟩,⟨⟨Z972,Z5521,Z972,Z972⟩,⟨(R Z1628 u64 64),(R Z6780 u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u60 Z3054 60),(R (R Z7829 u44 44) u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4439 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4971 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1160,(R (R Z5733 u106 106) u112 112),Z1160,Z1160⟩,⟨Z2236,(R Z7341 u88 88),Z2236,Z2236⟩,Z3615⟩,⟨⟨(R Z509 u106 106),Z5229,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1374,(R Z6208 u44 44),Z1374,Z1374⟩,⟨(R u113 Z2514 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3875⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5392 u103 103) u112 112),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1475 29),Z6512,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u63 Z2802 63),Z7691,(R u63 Z2802 63),(R u63 Z2802 63)⟩,(R Z4273 u100 100)⟩,⟨⟨Z996,(R (R Z5552 u102 102) u106 106),Z996,Z996⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6818 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4496 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4572 u100 100) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,(R Z5603 u112 112),Z1025,Z1025⟩,⟨(R (R Z1812 u100 100) u103 103),Z6876,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3382⟩,⟨⟨(R u65 Z232 65),(R Z5003 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1223 u56 56),(R Z5972 u80 80),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7428 u80 80) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3684⟩,⟨⟨Z554,Z5262,Z554,Z554⟩,⟨Z1411,(R (R Z6304 u80 80) u88 88),Z1411,Z1411⟩,⟨(R u113 Z2552 113),(R Z7576 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4072⟩,⟨⟨Z904,(R Z5446 u103 103),Z904,Z904⟩,⟨(R u93 Z1527 93),Z6588,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2921 113),(R Z7751 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4335 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4923,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R Z5656 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,(R (R Z7070 u80 80) u88 88),Z1949,Z1949⟩,Z3496⟩,⟨⟨(R u72 Z328 72),(R (R Z5037 u106 106) u112 112),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1321,Z6036,Z1321,Z1321⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7460 u64 64) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3762⟩,⟨⟨Z577,Z5316,Z577,Z577⟩,⟨Z1427,Z6384,Z1427,Z1427⟩,⟨(R u49 Z2591 49),Z7630,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4195⟩,⟨⟨Z936,(R (R Z5483 u103 103) u112 112),Z936,Z936⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6680,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7793 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,(R Z4395 u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4954,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R Z5693 u112 112),Z1140,Z1140⟩,⟨(R Z2162 u44 44),(R Z7162 u64 64),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3550⟩,⟨⟨(R u65 Z440 65),(R Z5213 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,Z6128,Z1354,Z1354⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z7489 u88 88),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3823⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5358 u112 112),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1453,(R Z6460 u88 88),Z1453,Z1453⟩,⟨(R u120 Z2667 120),(R (R Z7669 u44 44) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(R Z4226 u106 106)⟩,⟨⟨Z983,Z5526,Z983,Z983⟩,⟨(R Z1632 u64 64),(R Z6787 u80 80),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7835,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4449 u112 112)⟩⟩,⟨⟨⟨Z161,Z4979,Z161,Z161⟩,⟨Z1170,(R (R (R Z5769 u100 100) u106 106) u112 112),Z1170,Z1170⟩,⟨Z2240,Z7390,Z2240,Z2240⟩,Z3620⟩,⟨⟨Z518,(R Z5237 u100 100),Z518,Z518⟩,⟨Z1382,(R Z6232 u64 64),Z1382,Z1382⟩,⟨(R u113 Z2518 113),(R Z7532 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3879⟩,⟨⟨(R Z776 u77 77),Z5419,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1485 93),Z6528,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2810 u56 56),Z7699,(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4280 u102 102)⟩,⟨⟨Z1000,(R Z5560 u103 103),Z1000,Z1000⟩,⟨Z1723,(R Z6823 u88 88),Z1723,Z1723⟩,Z3317,(R Z4522 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4599 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,(R (R Z5618 u102 102) u106 106),Z1035,Z1035⟩,⟨(R Z1817 u103 103),(R (R Z6939 u44 44) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3433⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z5007 u112 112),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5988,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z2316 109),(R (R (R Z7433 u64 64) u80 80) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3712⟩,⟨⟨Z558,(R (R Z5272 u100 100) u112 112),Z558,Z558⟩,⟨Z1415,(R (R Z6324 u44 44) u80 80),Z1415,Z1415⟩,⟨(R u113 Z2556 113),(R Z7590 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4084 u100 100)⟩,⟨⟨Z920,(R Z5454 u100 100),Z920,Z920⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6632 u44 44),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7761,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩,Z4346⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4927 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1096,(R (R Z5664 u100 100) u103 103),Z1096,Z1096⟩,⟨(R Z1998 u40 40),(R Z7100 u44 44),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3503⟩,⟨⟨(R u72 Z334 72),Z5196,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1329,Z6052,Z1329,Z1329⟩,⟨(R u45 Z2384 45),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3773⟩,⟨⟨Z593,Z5329,Z593,Z593⟩,⟨(R u60 Z1431 60),Z6408,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u113 Z2605 113),(R Z7641 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4203⟩,⟨⟨Z959,Z5509,Z959,Z959⟩,⟨(R u93 Z1590 93),Z6693,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u60 Z3009 60),(R Z7819 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4958 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1145 u88 88),(R (R Z5717 u102 102) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2209,(R Z7272 u44 44),Z2209,Z2209⟩,Z3572⟩,⟨⟨Z475,(R Z5217 u112 112),Z475,Z475⟩,⟨Z1358,Z6148,Z1358,Z1358⟩,⟨(R u49 Z2505 49),(R Z7500 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3858⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z5373 u100 100) u102 102),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1462 u124 124),(R Z6480 u88 88),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2734,(R Z7675 u88 88),Z2734,Z2734⟩,(R Z4235 u112 112)⟩,⟨⟨Z988,(R Z5534 u103 103),Z988,Z988⟩,⟨(R Z1654 u88 88),Z6803,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7844,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4470⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4983 u103 103),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1187,(R (R Z5796 u102 102) u106 106),Z1187,Z1187⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z7405 u80 80),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,Z3642⟩,⟨⟨Z536,(R Z5242 u112 112),Z536,Z536⟩,⟨Z1388,Z6252,Z1388,Z1388⟩,⟨(R u49 Z2523 49),(R Z7549 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3883⟩,⟨⟨Z796,(R Z5426 u112 112),Z796,Z796⟩,⟨(R u93 Z1490 93),(R Z6544 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u120 Z2867 120),(R (R Z7717 u44 44) u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4294 u112 112)⟩,⟨⟨Z1004,(R Z5572 u112 112),Z1004,Z1004⟩,⟨Z1735,Z6830,Z1735,Z1735⟩,Z3333,(R Z4528 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4536 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R Z5591 u106 106),Z1009,Z1009⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6855 u64 64),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3357⟩,⟨⟨(R u72 Z179 72),(R Z4992 u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1198 u88 88),(R (R Z5823 u103 103) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2298 45),(R Z7412 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3671⟩,⟨⟨Z544,(R Z5251 u106 106),Z544,Z544⟩,⟨Z1400,Z6276,Z1400,Z1400⟩,⟨(R u49 Z2529 49),Z7564,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4055⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6564,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z7731 u64 64),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,Z4319⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4628 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),(R (R Z5627 u103 103) u112 112),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6979 u88 88),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,Z3465⟩,⟨⟨(R u72 Z285 72),(R (R Z5022 u102 102) u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2325 109),(R (R Z7446 u44 44) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3733⟩,⟨⟨Z565,(R (R Z5285 u103 103) u106 106),Z565,Z565⟩,⟨(R u60 Z1420 60),(R (R Z6348 u64 64) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u49 Z2577 49),(R Z7615 u44 44),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4099⟩,⟨⟨Z926,(R Z5459 u112 112),Z926,Z926⟩,⟨(R u29 Z1556 29),(R (R Z6652 u44 44) u64 64),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u62 Z2965 62),(R Z7777 u44 44),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4370⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4932 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5674 u102 102),Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3531⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z5201 u106 106),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1341,Z6084,Z1341,Z1341⟩,⟨(R u45 Z2395 45),(R Z7481 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3799⟩,⟨⟨Z601,(R Z5345 u106 106),Z601,Z601⟩,⟨Z1441,Z6432,Z1441,Z1441⟩,⟨(R u113 Z2616 113),(R Z7649 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4212⟩,⟨⟨Z969,(R Z5514 u106 106),Z969,Z969⟩,⟨Z1614,(R Z6712 u64 64),Z1614,Z1614⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7826 u44 44) u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4967,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R Z5726 u103 103),Z1154,Z1154⟩,⟨Z2224,Z7318,Z2224,Z2224⟩,Z3596⟩,⟨⟨(R u78 Z497 78),(R Z5226 u102 102),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1368,(R Z6188 u88 88),Z1368,Z1368⟩,⟨(R u113 Z2511 113),(R Z7506 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3868⟩,⟨⟨Z747,(R (R Z5383 u102 102) u106 106),Z747,Z747⟩,⟨(R u29 Z1471 29),Z6496,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z7686 u64 64) u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4266⟩,⟨⟨Z993,(R (R Z5544 u100 100) u106 106),Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6811 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7850 u64 64),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩,(R Z4487 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4569 u100 100) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,(R Z5599 u102 102),Z1019,Z1019⟩,⟨Z1789,(R (R Z6868 u44 44) u64 64),Z1789,Z1789⟩,Z3375⟩,⟨⟨(R u1 Z195 1),Z4996,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,Z5960,Z1203,Z1203⟩,⟨(R u45 Z2305 45),(R Z7421 u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3677⟩,⟨⟨Z548,(R Z5259 u102 102),Z548,Z548⟩,⟨Z1408,(R Z6292 u64 64),Z1408,Z1408⟩,⟨(R u113 Z2549 113),(R (R Z7571 u44 44) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4063⟩,⟨⟨Z883,Z5443,Z883,Z883⟩,⟨(R u29 Z1505 29),(R Z6576 u44 44),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7748 u44 44),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,Z4327⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4656 u106 106) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1050 29),(R Z5653 u100 100),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1945 u40 40),(R Z7017 u44 44),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3489⟩,⟨⟨Z320,(R Z5030 u103 103),Z320,Z320⟩,⟨Z1304,Z6020,Z1304,Z1304⟩,⟨(R u45 Z2331 45),(R (R Z7454 u44 44) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3758⟩,⟨⟨Z571,(R Z5298 u112 112),Z571,Z571⟩,⟨Z1424,Z6368,Z1424,Z1424⟩,⟨(R u49 Z2588 49),Z7625,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4104 u112 112)⟩,⟨⟨Z932,(R (R Z5476 u102 102) u112 112),Z932,Z932⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6668,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7786 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4947 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1121,(R (R Z5682 u103 103) u112 112),Z1121,Z1121⟩,⟨(R Z2159 u44 44),(R Z7152 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3545⟩,⟨⟨(R u1 Z408 1),Z5210,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z6108,Z1349,Z1349⟩,⟨(R u109 Z2421 109),(R Z7486 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3818⟩,⟨⟨Z611,(R Z5355 u103 103),Z611,Z611⟩,⟨Z1447,(R Z6448 u64 64),Z1447,Z1447⟩,⟨(R u60 Z2648 60),(R (R Z7659 u64 64) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩,(R Z4219 u102 102)⟩,⟨⟨Z979,(R Z5522 u100 100),Z979,Z979⟩,⟨(R Z1629 u64 64),(R (R Z6781 u80 80) u88 88),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u60 Z3056 60),(R Z7830 u44 44),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4972 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1161,(R Z5738 u112 112),Z1161,Z1161⟩,⟨Z2237,(R Z7377 u44 44),Z2237,Z2237⟩,Z3617⟩,⟨⟨Z512,(R Z5230 u112 112),Z512,Z512⟩,⟨Z1376,Z6212,Z1376,Z1376⟩,⟨(R u113 Z2515 113),Z7516,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3876⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z5398 u106 106) u112 112),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1477 29),Z6516,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 Z2804 63),Z7694,(R u63 Z2804 63),(R u63 Z2804 63)⟩,(R Z4274 u100 100)⟩,⟨⟨Z997,(R Z5553 u102 102),Z997,Z997⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6819 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4516 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4591 u102 102) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R Z5610 u100 100) u106 106),Z1029,Z1029⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6880 u64 64),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3385⟩,⟨⟨(R Z244 u77 77),(R Z5004 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5976,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2313 109),(R (R Z7430 u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3707⟩,⟨⟨Z555,(R Z5263 u112 112),Z555,Z555⟩,⟨Z1412,(R Z6312 u80 80),Z1412,Z1412⟩,⟨(R u113 Z2553 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4074⟩,⟨⟨Z905,(R Z5447 u106 106),Z905,Z905⟩,⟨(R u93 Z1528 93),Z6592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2928 113),(R Z7752 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4924,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z5657,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1989,(R Z7078 u80 80),Z1989,Z1989⟩,Z3498⟩,⟨⟨(R u72 Z329 72),(R Z5042 u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1322,Z6040,Z1322,Z1322⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7468 u44 44) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3763⟩,⟨⟨Z579,Z5321,Z579,Z579⟩,⟨(R u60 Z1428 60),Z6388,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u113 Z2602 113),(R Z7631 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4196⟩,⟨⟨Z941,(R Z5488 u106 106),Z941,Z941⟩,⟨(R u93 Z1580 93),Z6684,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7794,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,Z4400⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4955,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),(R (R Z5708 u100 100) u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2189,Z7165,Z2189,Z2189⟩,Z3563⟩,⟨⟨(R u65 Z446 65),(R Z5214 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z6132,Z1355,Z1355⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),Z7490,(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3825⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5363 u100 100),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1456,(R (R Z6468 u44 44) u88 88),Z1456,Z1456⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7670 u44 44) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(R Z4227 u106 106)⟩,⟨⟨Z984,(R Z5527 u112 112),Z984,Z984⟩,⟨Z1639,(R Z6791 u80 80),Z1639,Z1639⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7840,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,(R Z4450 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4980,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1172,(R (R Z5774 u100 100) u112 112),Z1172,Z1172⟩,⟨Z2241,Z7392,Z2241,Z2241⟩,Z3632⟩,⟨⟨Z519,(R Z5238 u102 102),Z519,Z519⟩,⟨Z1383,(R Z6236 u80 80),Z1383,Z1383⟩,⟨(R u113 Z2519 113),(R Z7538 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3880⟩,⟨⟨Z783,Z5420,Z783,Z783⟩,⟨(R u93 Z1486 93),(R Z6532 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u120 Z2817 120),Z7702,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4282 u103 103)⟩,⟨⟨Z1001,(R (R Z5561 u103 103) u112 112),Z1001,Z1001⟩,⟨Z1725,(R Z6826 u88 88),Z1725,Z1725⟩,Z3325,(R Z4524 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4602 u102 102) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1036 u88 88),(R Z5619 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,(R Z6944 u80 80),Z1821,Z1821⟩,Z3434⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R (R Z5012 u100 100) u102 102),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1254,Z5992,Z1254,Z1254⟩,⟨(R u109 Z2318 109),(R Z7440 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3716⟩,⟨⟨Z559,(R (R Z5277 u102 102) u103 103),Z559,Z559⟩,⟨Z1416,(R Z6328 u80 80),Z1416,Z1416⟩,⟨(R u113 Z2557 113),(R Z7598 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4087 u102 102)⟩,⟨⟨Z921,(R Z5455 u102 102),Z921,Z921⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z6636 u44 44),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7762 u64 64),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4928 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,(R Z5666 u100 100),Z1102,Z1102⟩,⟨(R Z1999 u40 40),(R Z7106 u64 64),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z3505⟩,⟨⟨Z340,Z5197,Z340,Z340⟩,⟨Z1330,Z6060,Z1330,Z1330⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7475 u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3774⟩,⟨⟨Z594,(R Z5330 u100 100),Z594,Z594⟩,⟨(R u60 Z1432 60),Z6412,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u113 Z2612 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4204⟩,⟨⟨Z960,Z5510,Z960,Z960⟩,⟨(R u93 Z1591 93),Z6696,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u63 Z3011 63),(R Z7820 u44 44),(R u63 Z3011 63),(R u63 Z3011 63)⟩,Z4424⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4959 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,(R (R Z5718 u102 102) u106 106),Z1146,Z1146⟩,⟨(R Z2210 u44 44),Z7285,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3575⟩,⟨⟨(R u78 Z486 78),Z5222,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1359,Z6156,Z1359,Z1359⟩,⟨(R u113 Z2506 113),(R Z7501 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3859⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z5374 u100 100) u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1463 u124 124),(R Z6484 u88 88),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u62 Z2754 62),(R (R Z7677 u64 64) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z4254⟩,⟨⟨Z989,(R Z5535 u106 106),Z989,Z989⟩,⟨(R Z1655 u80 80),(R Z6805 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7846,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,Z4472⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4984 u106 106),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1193,(R (R (R Z5797 u102 102) u106 106) u112 112),Z1193,Z1193⟩,⟨(R (R (R Z2292 u100 100) u106 106) u124 124),(R Z7408 u80 80),(R (R (R Z2292 u100 100) u106 106) u124 124),(R (R (R Z2292 u100 100) u106 106) u124 124)⟩,Z3644⟩,⟨⟨Z539,Z5247,Z539,Z539⟩,⟨Z1391,Z6256,Z1391,Z1391⟩,⟨(R u49 Z2524 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3884⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5431,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u93 Z1492 93),Z6548,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u120 Z2868 120),(R Z7722 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4296 u112 112)⟩,⟨⟨Z1005,Z5587,Z1005,Z1005⟩,⟨Z1736,Z6833,Z1736,Z1736⟩,Z3335,Z4531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4556 u100 100) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1014,Z5592,Z1014,Z1014⟩,⟨Z1765,(R Z6863 u44 44),Z1765,Z1765⟩,Z3359⟩,⟨⟨Z181,(R Z4993 u102 102),Z181,Z181⟩,⟨(R Z1199 u88 88),(R (R Z5838 u106 106) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2301 45),(R (R Z7416 u44 44) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3672⟩,⟨⟨Z545,Z5252,Z545,Z545⟩,⟨Z1403,Z6280,Z1403,Z1403⟩,⟨(R u49 Z2530 49),(R Z7565 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4056⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R Z6565 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u120 Z2877 120),(R Z7732 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4631 u103 103) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R Z5632 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1873 45),(R Z6994 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3469⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5023 u102 102),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u93 Z1292 93),Z6012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7447 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3735⟩,⟨⟨Z566,(R Z5286 u103 103),Z566,Z566⟩,⟨Z1421,Z6352,Z1421,Z1421⟩,⟨(R u49 Z2578 49),(R Z7616 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,(R Z4101 u112 112)⟩,⟨⟨Z927,(R (R Z5464 u100 100) u102 102),Z927,Z927⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6656,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7778 u44 44),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,Z4371⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4942 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,(R (R Z5675 u102 102) u112 112),Z1117,Z1117⟩,⟨Z2156,(R Z7130 u44 44),Z2156,Z2156⟩,Z3533⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5203 u112 112),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1344,Z6088,Z1344,Z1344⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z7482 u64 64) u80 80),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3800⟩,⟨⟨Z605,(R Z5347 u112 112),Z605,Z605⟩,⟨Z1442,Z6436,Z1442,Z1442⟩,⟨(R u113 Z2617 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4214 u100 100)⟩,⟨⟨Z970,Z5515,Z970,Z970⟩,⟨Z1620,(R Z6736 u88 88),Z1620,Z1620⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7827 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4968,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z5727 u103 103) u112 112),Z1155,Z1155⟩,⟨Z2225,Z7330,Z2225,Z2225⟩,Z3613⟩,⟨⟨Z499,(R Z5227 u103 103),Z499,Z499⟩,⟨Z1369,Z6196,Z1369,Z1369⟩,⟨(R u113 Z2512 113),(R Z7509 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3873⟩,⟨⟨Z748,(R (R Z5385 u102 102) u112 112),Z748,Z748⟩,⟨(R u29 Z1473 29),Z6500,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2787,Z7688,Z2787,Z2787⟩,Z4268⟩,⟨⟨Z994,(R (R Z5546 u100 100) u112 112),Z994,Z994⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6812,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7852 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4570 u100 100) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5600 u103 103),Z1023,Z1023⟩,⟨Z1791,(R Z6873 u64 64),Z1791,Z1791⟩,Z3376⟩,⟨⟨Z218,(R Z4997 u112 112),Z218,Z218⟩,⟨Z1206,Z5964,Z1206,Z1206⟩,⟨(R u45 Z2306 45),(R (R Z7422 u64 64) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3680⟩,⟨⟨Z550,(R Z5260 u103 103),Z550,Z550⟩,⟨Z1409,(R Z6296 u80 80),Z1409,Z1409⟩,⟨(R u113 Z2550 113),(R Z7572 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4066⟩,⟨⟨Z894,(R Z5444 u100 100),Z894,Z894⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6580,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7749 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4675 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R Z5654 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),(R Z7020 u44 44),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z3491⟩,⟨⟨(R Z321 u8 8),(R (R Z5031 u103 103) u112 112),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7455 u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3759⟩,⟨⟨Z573,Z5313,Z573,Z573⟩,⟨Z1425,(R Z6376 u44 44),Z1425,Z1425⟩,⟨(R u49 Z2589 49),Z7628,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z4190⟩,⟨⟨Z933,(R (R Z5481 u103 103) u106 106),Z933,Z933⟩,⟨(R u29 Z1567 29),(R Z6672 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7789,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R Z4384 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4952,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,(R Z5687 u106 106),Z1128,Z1128⟩,⟨(R Z2160 u44 44),(R Z7154 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3546⟩,⟨⟨(R u1 Z421 1),Z5211,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1350,(R Z6112 u80 80),Z1350,Z1350⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7487 u64 64) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3820⟩,⟨⟨(R Z612 u80 80),(R Z5356 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1450,(R Z6452 u88 88),Z1450,Z1450⟩,⟨(R Z2651 u56 56),(R (R Z7667 u44 44) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4220 u102 102)⟩,⟨⟨Z980,(R Z5523 u102 102),Z980,Z980⟩,⟨(R Z1630 u64 64),(R Z6783 u80 80),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u60 Z3061 60),(R (R Z7831 u44 44) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4973,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R (R (R Z5756 u100 100) u102 102) u112 112),Z1167,Z1167⟩,⟨Z2238,(R Z7381 u44 44),Z2238,Z2238⟩,Z3618⟩,⟨⟨Z513,Z5235,Z513,Z513⟩,⟨Z1380,Z6216,Z1380,Z1380⟩,⟨(R u113 Z2516 113),Z7519,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3877⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5403 u112 112),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6520,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 Z2805 63),(R Z7696 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩,(R Z4276 u100 100)⟩,⟨⟨Z998,(R (R Z5554 u102 102) u112 112),Z998,Z998⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6820 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u63 (R Z3237 u61 61) 63),(R Z4519 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4595 u102 102) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5612 u100 100) u112 112),Z1030,Z1030⟩,⟨(R (R Z1814 u100 100) u103 103),Z6881,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3388⟩,⟨⟨Z247,(R Z5005 u106 106),Z247,Z247⟩,⟨(R (R Z1225 u8 8) u56 56),Z5980,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2314 109),(R (R Z7431 u80 80) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3708⟩,⟨⟨Z556,(R (R Z5268 u100 100) u102 102),Z556,Z556⟩,⟨Z1413,(R Z6316 u80 80),Z1413,Z1413⟩,⟨(R u113 Z2554 113),(R Z7581 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4078⟩,⟨⟨Z906,Z5448,Z906,Z906⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6596,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2933 113),(R (R Z7753 u44 44) u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4339 u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4925,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,(R Z5658 u112 112),Z1091,Z1091⟩,⟨Z1993,(R Z7080 u80 80),Z1993,Z1993⟩,Z3500⟩,⟨⟨(R u72 Z331 72),Z5193,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1323,(R Z6044 u80 80),Z1323,Z1323⟩,⟨Z2382,(R (R Z7471 u44 44) u80 80),Z2382,Z2382⟩,Z3764⟩,⟨⟨Z582,(R Z5322 u112 112),Z582,Z582⟩,⟨(R u60 Z1429 60),(R Z6400 u64 64),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u113 Z2603 113),(R Z7637 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4198⟩,⟨⟨Z957,(R (R Z5489 u106 106) u112 112),Z957,Z957⟩,⟨(R u93 Z1581 93),(R Z6688 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7795 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R Z4402 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4956 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1143 u88 88),(R (R Z5710 u100 100) u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2203,(R Z7169 u64 64),Z2203,Z2203⟩,Z3564⟩,⟨⟨(R Z455 u77 77),(R Z5215 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1356,Z6136,Z1356,Z1356⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),Z7495,(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3830⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z5364 u102 102),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1460,(R Z6472 u88 88),Z1460,Z1460⟩,⟨(R u49 Z2682 49),(R (R Z7671 u44 44) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4228 u106 106)⟩,⟨⟨Z985,(R Z5532 u100 100),Z985,Z985⟩,⟨Z1645,(R (R Z6792 u64 64) u80 80),Z1645,Z1645⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7841 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,(R Z4451 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4981 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1174,(R (R Z5790 u102 102) u103 103),Z1174,Z1174⟩,⟨(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R Z7398 u80 80),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2289 u100 100) u106 106) u112 112) u124 124)⟩,Z3633⟩,⟨⟨Z522,(R Z5239 u103 103),Z522,Z522⟩,⟨Z1384,Z6244,Z1384,Z1384⟩,⟨(R u113 Z2521 113),(R Z7546 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3881⟩,⟨⟨Z784,(R Z5424 u106 106),Z784,Z784⟩,⟨(R u93 Z1488 93),Z6536,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u120 Z2820 120),(R Z7704 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4290⟩,⟨⟨Z1002,(R Z5566 u106 106),Z1002,Z1002⟩,⟨Z1729,(R (R Z6828 u64 64) u88 88),Z1729,Z1729⟩,Z3327,(R Z4526 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4603 u102 102) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1037 u88 88),(R (R Z5620 u102 102) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,(R Z6952 u44 44),Z1822,Z1822⟩,Z3460⟩,⟨⟨(R u72 Z276 72),(R (R Z5014 u100 100) u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1255 29),Z5996,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2319 109),(R Z7442 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3718⟩,⟨⟨Z561,(R (R Z5278 u102 102) u106 106),Z561,Z561⟩,⟨(R u60 Z1417 60),(R Z6336 u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u113 Z2558 113),(R Z7604 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4091 u103 103)⟩,⟨⟨Z922,(R Z5456 u103 103),Z922,Z922⟩,⟨Z1553,(R Z6640 u44 44),Z1553,Z1553⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7765 u64 64),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4929 u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5667 u100 100) u112 112),Z1107,Z1107⟩,⟨(R Z2001 u40 40),(R (R Z7111 u44 44) u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3506⟩,⟨⟨Z343,(R Z5198 u100 100),Z343,Z343⟩,⟨Z1332,Z6068,Z1332,Z1332⟩,⟨(R u45 Z2386 45),(R Z7477 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3793⟩,⟨⟨Z595,(R Z5332 u103 103),Z595,Z595⟩,⟨(R u60 Z1433 60),Z6416,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u113 Z2613 113),(R Z7643 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4206⟩,⟨⟨Z962,(R Z5511 u100 100),Z962,Z962⟩,⟨(R u93 Z1593 93),(R Z6700 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u63 Z3018 63),(R Z7821 u44 44),(R u63 Z3018 63),(R u63 Z3018 63)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4960,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),(R Z5719 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2211 u44 44),(R Z7305 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3585⟩,⟨⟨Z488,Z5223,Z488,Z488⟩,⟨Z1360,Z6164,Z1360,Z1360⟩,⟨(R u113 Z2508 113),(R Z7502 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3860⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z5375 u100 100) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z1464 u124 124),(R Z6485 u88 88),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2757 u56 56),(R Z7680 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4256⟩,⟨⟨Z990,Z5536,Z990,Z990⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6806 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7847 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4985,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1195 u88 88),(R (R Z5802 u102 102) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2293 u100 100) u112 112) u124 124),(R Z7409 u80 80),(R (R (R Z2293 u100 100) u112 112) u124 124),(R (R (R Z2293 u100 100) u112 112) u124 124)⟩,Z3649⟩,⟨⟨Z541,(R Z5248 u100 100),Z541,Z541⟩,⟨Z1394,Z6260,Z1394,Z1394⟩,⟨(R u49 Z2525 49),Z7554,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3885⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z5432,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u93 Z1493 93),Z6552,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7724,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z4314⟩,⟨⟨Z1006,(R Z5588 u100 100),Z1006,Z1006⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6841 u44 44),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,Z3339,Z4532⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4564 u100 100) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1017,(R Z5593 u112 112),Z1017,Z1017⟩,⟨Z1770,(R Z6866 u44 44),Z1770,Z1770⟩,Z3368⟩,⟨⟨(R u72 Z184 72),(R Z4994 u103 103),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1200,Z5942,Z1200,Z1200⟩,⟨(R u45 Z2302 45),(R Z7417 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3674⟩,⟨⟨Z546,(R Z5253 u112 112),Z546,Z546⟩,⟨Z1406,Z6284,Z1406,Z1406⟩,⟨(R u49 Z2531 49),(R Z7566 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4058⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5437,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z6568 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7734 u44 44),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4651 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1042,(R (R Z5633 u106 106) u112 112),Z1042,Z1042⟩,⟨Z1930,(R Z7002 u44 44),Z1930,Z1930⟩,Z3472⟩,⟨⟨(R u78 Z290 78),(R (R Z5024 u102 102) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1293 93),Z6016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2329,(R Z7451 u80 80),Z2329,Z2329⟩,Z3737⟩,⟨⟨Z567,(R (R Z5287 u103 103) u112 112),Z567,Z567⟩,⟨(R u60 Z1422 60),(R Z6356 u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u49 Z2579 49),(R (R Z7617 u44 44) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4102 u112 112)⟩,⟨⟨Z930,(R (R Z5466 u100 100) u106 106),Z930,Z930⟩,⟨(R u29 Z1564 29),Z6660,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7779 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,Z4374⟩⟩,⟨⟨⟨Z88,(R Z4944 u103 103),Z88,Z88⟩,⟨Z1119,(R (R Z5680 u103 103) u106 106),Z1119,Z1119⟩,⟨(R Z2157 u44 44),(R Z7138 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3536⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z5208,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1347,Z6092,Z1347,Z1347⟩,⟨(R u45 Z2397 45),(R Z7484 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3811⟩,⟨⟨Z606,(R Z5353 u100 100),Z606,Z606⟩,⟨Z1444,Z6440,Z1444,Z1444⟩,⟨Z2626,(R (R Z7653 u44 44) u88 88),Z2626,Z2626⟩,(R Z4216 u100 100)⟩,⟨⟨Z971,(R Z5516 u112 112),Z971,Z971⟩,⟨Z1623,Z6776,Z1623,Z1623⟩,⟨(R Z3051 u127 127),(R Z7828 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩,(R Z4435 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4970 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,(R Z5732 u106 106),Z1158,Z1158⟩,⟨Z2235,(R Z7340 u88 88),Z2235,Z2235⟩,Z3614⟩,⟨⟨(R u78 Z502 78),(R Z5228 u106 106),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1370,Z6200,Z1370,Z1370⟩,⟨(R u113 Z2513 113),(R Z7510 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3874⟩,⟨⟨Z750,(R Z5391 u103 103),Z750,Z750⟩,⟨(R u29 Z1474 29),(R Z6508 u44 44),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 Z2801 63),(R Z7690 u44 44),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4270⟩,⟨⟨Z995,(R (R Z5551 u102 102) u103 103),Z995,Z995⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6817 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4495 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4571 u100 100) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1024,(R Z5601 u106 106),Z1024,Z1024⟩,⟨Z1811,Z6875,Z1811,Z1811⟩,Z3378⟩,⟨⟨(R u65 Z221 65),(R Z5002 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1212,Z5968,Z1212,Z1212⟩,⟨(R u45 Z2310 45),(R (R (R Z7427 u44 44) u80 80) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3683⟩,⟨⟨Z551,(R Z5261 u106 106),Z551,Z551⟩,⟨Z1410,(R Z6300 u80 80),Z1410,Z1410⟩,⟨(R u113 Z2551 113),(R Z7575 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4067⟩,⟨⟨Z901,(R Z5445 u102 102),Z901,Z901⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6584,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2895 49),(R Z7750 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4922,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R Z5655 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1948 u40 40),Z7029,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3495⟩,⟨⟨(R Z325 u8 8),(R Z5036 u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1315,(R Z6028 u64 64),Z1315,Z1315⟩,⟨(R u45 Z2334 45),(R Z7459 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3760⟩,⟨⟨Z576,Z5314,Z576,Z576⟩,⟨(R u60 Z1426 60),Z6380,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u49 Z2590 49),(R Z7629 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4194⟩,⟨⟨Z934,(R Z5482 u103 103),Z934,Z934⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6676,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2999,(R Z7790 u64 64),Z2999,Z2999⟩,(R Z4387 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4953,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1139,(R (R Z5688 u106 106) u112 112),Z1139,Z1139⟩,⟨Z2161,(R (R Z7157 u44 44) u64 64),Z2161,Z2161⟩,Z3547⟩,⟨⟨(R u65 Z434 65),(R Z5212 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z6120,Z1353,Z1353⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z7488 u64 64) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3821⟩,⟨⟨(R Z617 u80 80),Z5357,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1451,(R Z6456 u88 88),Z1451,Z1451⟩,⟨(R u120 Z2661 120),(R (R Z7668 u44 44) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(R Z4224 u103 103)⟩,⟨⟨Z982,(R Z5524 u103 103),Z982,Z982⟩,⟨(R Z1631 u64 64),(R Z6784 u80 80),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u60 Z3067 60),(R (R Z7832 u44 44) u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4447⟩⟩,⟨⟨⟨Z141,(R Z4974 u112 112),Z141,Z141⟩,⟨Z1169,(R (R (R Z5763 u100 100) u103 103) u112 112),Z1169,Z1169⟩,⟨Z2239,(R Z7387 u64 64),Z2239,Z2239⟩,Z3619⟩,⟨⟨Z517,Z5236,Z517,Z517⟩,⟨Z1381,Z6220,Z1381,Z1381⟩,⟨(R u113 Z2517 113),(R Z7524 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3878⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5418,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1484 93),Z6524,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u63 Z2807 63),(R Z7698 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4278 u102 102)⟩,⟨⟨Z999,(R (R Z5559 u103 103) u106 106),Z999,Z999⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6822 u44 44) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R (R (R Z3313 u112 112) u124 124) u126 126) u127 127),(R Z4520 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4596 u102 102) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z5617 u102 102) u103 103),Z1031,Z1031⟩,⟨(R Z1815 u100 100),(R Z6882 u64 64),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3427⟩,⟨⟨Z257,Z5006,Z257,Z257⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5984 u88 88),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z2315 109),(R (R Z7432 u80 80) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3710⟩,⟨⟨Z557,(R (R Z5270 u100 100) u106 106),Z557,Z557⟩,⟨Z1414,(R (R Z6321 u44 44) u80 80),Z1414,Z1414⟩,⟨(R u113 Z2555 113),Z7582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4080⟩,⟨⟨Z907,(R Z5449 u112 112),Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z6600 u64 64),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2946,(R Z7758 u64 64),Z2946,Z2946⟩,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4926,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5663 u100 100) u102 102),Z1095,Z1095⟩,⟨Z1996,Z7092,Z1996,Z1996⟩,Z3501⟩,⟨⟨(R u72 Z332 72),Z5194,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1327,Z6048,Z1327,Z1327⟩,⟨(R u45 Z2383 45),(R (R Z7472 u44 44) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3767⟩,⟨⟨(R Z588 u44 44),Z5328,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1430,(R Z6404 u88 88),Z1430,Z1430⟩,⟨(R u113 Z2604 113),(R Z7640 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4202⟩,⟨⟨Z958,(R Z5494 u112 112),Z958,Z958⟩,⟨(R u93 Z1582 93),Z6692,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7818 u44 44),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,(R Z4403 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4957 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1144 u88 88),(R (R Z5712 u100 100) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2204,(R Z7200 u80 80),Z2204,Z2204⟩,Z3566⟩,⟨⟨Z459,Z5216,Z459,Z459⟩,⟨Z1357,(R Z6144 u44 44),Z1357,Z1357⟩,⟨(R u49 Z2493 49),Z7498,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3854⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5368 u112 112),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R Z1461 u124 124),(R Z6476 u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u113 Z2708 113),(R (R (R Z7672 u44 44) u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4234 u112 112)⟩,⟨⟨Z986,(R Z5533 u102 102),Z986,Z986⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6794 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7842 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4452 u112 112)⟩⟩,⟨⟨⟨Z165,(R Z4982 u102 102),Z165,Z165⟩,⟨Z1186,(R (R (R Z5791 u102 102) u103 103) u112 112),Z1186,Z1186⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R Z7399 u80 80) u88 88),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,Z3639⟩,⟨⟨Z531,(R Z5240 u106 106),Z531,Z531⟩,⟨Z1385,(R Z6248 u88 88),Z1385,Z1385⟩,⟨Z2522,(R Z7547 u44 44),Z2522,Z2522⟩,Z3882⟩,⟨⟨Z787,Z5425,Z787,Z787⟩,⟨(R u93 Z1489 93),(R Z6541 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7712 u44 44),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4293 u112 112)⟩,⟨⟨Z1003,(R (R Z5567 u106 106) u112 112),Z1003,Z1003⟩,⟨Z1730,Z6829,Z1730,Z1730⟩,Z3328,(R Z4527 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4604 u102 102) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R (R Z5625 u103 103) u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,Z6956,Z1828,Z1828⟩,Z3462⟩,⟨⟨(R u78 Z281 78),(R (R Z5016 u100 100) u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u93 Z1281 93),(R Z6001 u44 44),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),(R (R Z7443 u64 64) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3719⟩,⟨⟨Z562,(R Z5279 u102 102),Z562,Z562⟩,⟨Z1418,(R Z6340 u80 80),Z1418,Z1418⟩,⟨Z2575,(R Z7612 u44 44),Z2575,Z2575⟩,(R Z4095 u106 106)⟩,⟨⟨Z923,(R Z5457 u106 106),Z923,Z923⟩,⟨(R u29 Z1554 29),(R Z6644 u44 44),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u62 (R u60 Z2959 60) 62),(R Z7767 u64 64),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4930 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5672 u102 102) u103 103),Z1108,Z1108⟩,⟨Z2003,(R Z7115 u88 88),Z2003,Z2003⟩,Z3508⟩,⟨⟨(R Z352 u103 103),(R Z5199 u102 102),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1333,(R Z6076 u44 44),Z1333,Z1333⟩,⟨(R u45 Z2393 45),(R (R Z7478 u64 64) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3794⟩,⟨⟨Z599,(R Z5335 u112 112),Z599,Z599⟩,⟨Z1434,(R Z6424 u44 44),Z1434,Z1434⟩,⟨(R u113 Z2614 113),(R (R Z7645 u44 44) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4210⟩,⟨⟨Z967,(R Z5512 u102 102),Z967,Z967⟩,⟨(R Z1604 u127 127),Z6704,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7822 u44 44) u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4961 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,(R (R Z5720 u102 102) u112 112),Z1148,Z1148⟩,⟨(R Z2212 u44 44),Z7315,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3589⟩,⟨⟨(R u78 Z491 78),Z5224,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1362,(R Z6168 u64 64),Z1362,Z1362⟩,⟨(R u113 Z2509 113),(R Z7503 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3861⟩,⟨⟨Z724,(R Z5376 u100 100),Z724,Z724⟩,⟨(R Z1465 u124 124),(R Z6488 u88 88),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u120 Z2764 120),(R (R Z7684 u64 64) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z4258⟩,⟨⟨Z991,(R Z5537 u112 112),Z991,Z991⟩,⟨(R (R Z1657 u80 80) u88 88),Z6807,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z7848 u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,(R Z4479 u102 102)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4986 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1196 u88 88),(R (R Z5817 u103 103) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R Z7410 u64 64) u80 80),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124),(R (R (R (R Z2294 u100 100) u106 106) u112 112) u124 124)⟩,Z3651⟩,⟨⟨Z542,(R Z5249 u102 102),Z542,Z542⟩,⟨Z1395,(R Z6268 u44 44),Z1395,Z1395⟩,⟨(R u49 Z2526 49),(R Z7556 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3886⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5433 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),Z6556,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u120 Z2871 120),Z7725,(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4315⟩,⟨⟨Z1007,(R Z5589 u102 102),Z1007,Z1007⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6847 u64 64),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,Z3351,(R Z4534 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25812 ok25812)
