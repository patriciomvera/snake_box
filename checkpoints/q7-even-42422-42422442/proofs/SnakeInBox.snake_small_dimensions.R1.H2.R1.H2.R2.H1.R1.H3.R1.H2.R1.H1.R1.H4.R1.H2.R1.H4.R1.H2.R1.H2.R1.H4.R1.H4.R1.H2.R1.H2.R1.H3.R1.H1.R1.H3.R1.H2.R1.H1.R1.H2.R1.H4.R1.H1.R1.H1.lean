import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s41037 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 7181033515) (lf 1080981565829988419) (lf 7181033515) (lf 7181033515)) (node (lf 112713566560397) (lf 1144026463994478656) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 134149814779916) (lf 15906726091) (lf 15906726091))) (node (node (lf 4899282953) (lf 3457359) (lf 4899282953) (lf 4899282953)) (node (lf 3691421747) (lf 138546787123216) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 891787497707888648) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773452463) (lf 118758262374436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 172051) (lf 3473791) (lf 172051) (lf 172051)) (node (lf 136351858475176) (lf 783720899605282860) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 12349472891) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 16510287990) (lf 2023543) (lf 2023543))) (node (node (lf 125906229502117) (lf 98966986031156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 1080959575597514798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 792716006916276232) (lf 16443547845) (lf 16443547845)) (lf 1040507))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 139646433230915) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449665551) (lf 963880277863219272) (lf 7449665551) (lf 7449665551)) (node (lf 68726792429613) (lf 972891878251495438) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 11363716799950764785700) (lf 139646433230864) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798002144061472918) (lf 1130494775330652172) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192074417) (lf 118758396592166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159239) (lf 13087014928) (lf 12282159239) (lf 12282159239)) (node (lf 16778674346) (lf 963864884029161516) (lf 16778674346) (lf 16778674346)) (node (lf 1040479) (lf 138004280049768) (lf 1040479) (lf 1040479)) (node (lf 113038991888536552793096246) (lf 8560262136579375169606) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 96218610196615) (lf 109964249595968) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101460469257547055112) (lf 1135006070465888308) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16577798375) (lf 114361021562888) (lf 16577798375) (lf 16577798375)) (lf 1139548161054703836))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 92363272028176) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 1080976068271931468) (lf 5839151123) (lf 5839151123)) (node (lf 132507057627309) (lf 134150351650836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098977826827436180) (lf 819747497601056808) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 16845488142) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443662515) (lf 972886382975057990) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220749) (lf 1135014319756378152) (lf 1220749) (lf 1220749)) (node (lf 175926223028284) (lf 1135001672419639340) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 13154345028) (lf 1990885) (lf 1990885)) (node (lf 135805189939383) (lf 129756868477016) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 57727112241161) (lf 136352529055808) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 963870381587300406) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 9076689871766028861448) (lf 66527500509225) (lf 66527500509225)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 98962489376784) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308436063285182484) (lf 1135043453861691488) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7584211047) (lf 135249997512726) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224988445433233416) (lf 3449251) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 9298059825442386935848) (lf 135802102669479) (lf 135802102669479)) (node (lf 778267) (lf 1130522263792844822) (lf 778267) (lf 778267)) (node (lf 8389566517) (lf 16510222454) (lf 8389566517) (lf 8389566517))) (node (node (lf 1466531) (lf 95668450885678) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 918829986595995694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 1071984262045827099) (lf 7852597349) (lf 7852597349)) (lf 136905775554745)) (node (node (lf 101716168319113) (lf 1135017070347386952) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 1116992771199860790) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899593) (lf 828744804203675660) (lf 136904835899593) (lf 136904835899593)) (lf 3457291)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 131952334995552) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301325) (lf 1135024762163740736) (lf 121510062301325) (lf 121510062301325)) (node (lf 15772246187) (lf 828753600431046670) (lf 15772246187) (lf 15772246187))) (node (node (lf 92368171745412) (lf 3424597) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282405043) (lf 1135017065582231568) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 1130522262853320712) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144046262788374702) (lf 101166882275366) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12147925139) (lf 112161125400643) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 810742495222071340) (lf 499755) (lf 499755)) (node (lf 761933) (lf 118759067680795) (lf 761933) (lf 761933)) (node (lf 69827109511271) (lf 108864805060676) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 8412490009117514285188) (lf 1144013272338382900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 9298276001523035996206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 82472499068936) (lf 1892455) (lf 1892455)) (lf 2089211))) (node (node (node (lf 4630585349) (lf 3522861) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1135039058432458864) (lf 95119232770189) (lf 95119232770189)) (node (lf 1504262754990080014) (lf 9371909869724328706120) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 110016382146554406048989228) (lf 135249460641806) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740152582155) (lf 3514795) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716973740181) (lf 1144052852273938448) (lf 101716973740181) (lf 101716973740181)) (node (lf 8120901719) (lf 972854491231772684) (lf 8120901719) (lf 8120901719)) (node (lf 132507057660081) (lf 13960151216) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 139648916504592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 1135001672419377196) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 1507355) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672231) (lf 130855172161606) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 100617059360903) (lf 117653516083264) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 918833286473154612) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 114361558433800) (lf 16040911047) (lf 16040911047)) (lf 14093884496544902529118))) (node (node (node (lf 7231862348606289805445) (lf 3506487) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328850567594852390) (lf 1144006672784883728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7852417093) (lf 9298239989218691383372) (lf 7852417093) (lf 7852417093)) (node (lf 139104127393965) (lf 101166882144278) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 25839664226315) (lf 3285391) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633258023) (lf 900812289283194920) (lf 65424633258023) (lf 65424633258023)) (node (lf 136903762043081) (lf 138001058529300) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056519836713138) (lf 127557308907624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237135) (lf 918841537910636588) (lf 1237135) (lf 1237135)) (node (lf 565315) (lf 810743594733699118) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130538759688732742) (lf 1990887) (lf 1990887)) (lf 9150697582724241866934)) (node (node (lf 1333122667058069512) (lf 138551552344128) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 128107668906121) (lf 1135007169977516086) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751456828358694338600) (lf 1062963870396416008) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3211591) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082866318) (lf 100059853537296) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 65426915254343) (lf 137998641618964) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584210991) (lf 91270471270436) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 9150548923247225389096) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584825608356753915930) (lf 16845553686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641320629) (lf 13289062470) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 55528894341157) (lf 95668451147822) (lf 55528894341157) (lf 55528894341157)) (node (lf 918844288368394372) (lf 1116988373153087534) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 16846258284) (lf 7315693637) (lf 7315693637)) (lf 136905641238745)) (node (node (lf 128105521160329) (lf 112161125564492) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 918844280247222336) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 972874285931233292) (lf 136905372803241) (lf 136905372803241)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 136347495694403) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 138546787385408) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 114361021612046) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109962438189188) (lf 3490135) (lf 109962438189188) (lf 109962438189188)) (node (lf 16308953267) (lf 1135019264605519888) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 1130534357481406472) (lf 118211661586583) (lf 118211661586583)) (node (lf 62129856946281) (lf 1044931881714122790) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 10939269136) (lf 3691175955) (lf 3691175955)) (node (lf 516139) (lf 9371756731943835041836) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 138005085290612) (lf 1810637) (lf 1810637)) (node (lf 66528440279095) (lf 8560262135479863541828) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 30239724216359) (lf 107214598045750) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 819754094670823476) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 90169080578056) (lf 7047274535) (lf 7047274535)) (lf 14020088513050675347548))) (node (node (node (lf 2483200005) (lf 3506479) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 1135043458626453624) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422757064) (lf 1144024264971386952) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127639757) (lf 114361021661204) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217707533) (lf 3260771) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 783718698434543656) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882121) (lf 16845471756) (lf 66526426882121) (lf 66526426882121)) (node (lf 8892402629997261095088) (lf 130854233178222) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972860937) (lf 900812289283219496) (lf 5972860937) (lf 5972860937)) (node (lf 4362592303) (lf 7896125292435443646508) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818520) (lf 972885277557686299) (lf 193520556818520) (lf 193520556818520)) (node (lf 136905775440055) (lf 14497218648) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 6715398561535624495238) (lf 6442999872) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906183) (lf 1080962874132398132) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 12349145096) (lf 15503777959) (lf 15503777959)) (lf 115457101795695841518534718))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 94564442800144) (lf 97318524510375) (lf 97318524510375)) (node (lf 7852466245) (lf 1117010363385905238) (lf 7852466245) (lf 7852466245)) (node (lf 9298240007368015970476) (lf 12349259798) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3154255887) (lf 3482023) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544503578662) (lf 1080956277062369320) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136354006221000) (lf 1130522263658627092) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329415221) (lf 1044953872617767000) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1335331) (lf 107213927219244) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 9371756733043346669614) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1704059) (lf 1925315) (lf 1925315)) (lf 66528440393833)) (node (node (lf 101716705222823) (lf 139651063988288) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262138234951729288) (lf 8855337975369133785142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 9002983960264349253640) (lf 132506789404873) (lf 132506789404873)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849709) (lf 1135007169977434128) (lf 132503030849709) (lf 132503030849709)) (node (lf 47834326425623) (lf 1130484879457419272) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523735087) (lf 1071953479344177188) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1144006672785342504) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056413) (lf 138001058676774) (lf 2056413) (lf 2056413)) (node (lf 136905641205941) (lf 1704120) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414891845003001860) (lf 1116999921649516590) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8855337970971087274030) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 16846323828) (lf 6778560549) (lf 6778560549)) (lf 1121531563521933528)) (node (node (lf 8560118005452542083208) (lf 1117004870861127756) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601153092) (lf 1117002666804314176) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855486620552901755048) (lf 1107986672799105036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457297)))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 138546787385411) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 1135043453861691456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 114361558482958) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3440987) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1144031961552699408) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061571270) (lf 16845438984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192107241) (lf 936857585284857894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5838921751) (lf 117653516083216) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 9297978762848117375020) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 794719) (lf 138001864130628) (lf 794719) (lf 794719)) (node (lf 69826975162455) (lf 129755526299716) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 88859811084653856798556166) (lf 1116999922186387510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 963869282075672628) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 91268592222216) (lf 7986798663) (lf 7986798663)) (lf 114852565098911132447113276))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907620) (lf 1144052852273938499) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 963882476886474828) (lf 1728595) (lf 1728595)) (node (lf 132507057823949) (lf 972891878654148628) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 134702322458773) (lf 810740298346299432) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120967257) (lf 1130511268139532302) (lf 8120967257) (lf 8120967257)) (node (lf 7986913395) (lf 891820490170613828) (lf 7986913395) (lf 7986913395))) (node (node (lf 153937533648904) (lf 107213658783784) (lf 153937533648904) (lf 153937533648904)) (node (lf 8523341871) (lf 963864884700430380) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1130534361507938372) (lf 942183) (lf 942183)) (node (lf 135805995245751) (lf 16376266868) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8486322024707295297670) (lf 131948912074816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 9298239976024551850036) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 9076680864566774104072) (lf 66528037642341) (lf 66528037642341)) (lf 140204511707358))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 95663954444304) (lf 131403519221927) (lf 131403519221927)) (node (lf 7852302357) (lf 9372062999808240975958) (lf 7852302357) (lf 7852302357)) (node (lf 69826572574827) (lf 13959872534) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11745222791) (lf 3252619) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 7896107275837910876200) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 1130537656821645332) (lf 761931) (lf 761931)) (node (lf 8121131109) (lf 15570698344) (lf 8121131109) (lf 8121131109))) (node (node (lf 417827) (lf 1135014320024813612) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 819750796135940142) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1130534362850115672) (lf 1597603) (lf 1597603)) (lf 1693419988264484952)) (node (node (lf 128105521160359) (lf 109957605818435) (lf 128105521160359) (lf 128105521160359)) (node (lf 630859) (lf 9298077847537477845046) (lf 630859) (lf 630859)) (node (lf 128108608430249) (lf 130851011411976) (lf 128108608430249) (lf 128108608430249)) (lf 3211529))) (node (node (node (lf 1140924421) (lf 3490125) (lf 1140924421) (lf 1140924421)) (node (lf 131953275027628) (lf 117653516058640) (lf 131953275027628) (lf 131953275027628)) (node (lf 103366625961301253300994070) (lf 138000521560072) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203907735783) (lf 108862657576996) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161436819) (lf 3359103) (lf 14161436819) (lf 14161436819)) (node (lf 136901614280873) (lf 6641611587432091074604) (lf 136901614280873) (lf 136901614280873)) (node (lf 1728715) (lf 1130531060959739942) (lf 1728715) (lf 1728715)) (node (lf 1135043461982863540) (lf 15570763880) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 125905692598437) (lf 98960341893155) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 9150503890549486485550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 8781289765007005958152) (lf 15638241445) (lf 15638241445)) (lf 1121531562716496056)) (node (node (lf 3154485291) (lf 1144026468625399884) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601103884) (lf 112156629106752) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1925227) (lf 13959790604) (lf 1925227) (lf 1925227)) (lf 3522835))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490073) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1080981571400237142) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871693) (lf 117654187327552) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 7305586271203111387150) (lf 15906726059) (lf 15906726059))) (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3557187603) (lf 139646432968720) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 1130512367248523272) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144046262788374758) (lf 127554355527716) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3556941829) (lf 3506559) (lf 3556941829) (lf 3556941829)) (node (lf 136351858458792) (lf 9150368781461153497132) (lf 136351858458792) (lf 136351858458792)) (node (lf 794717) (lf 16845832368) (lf 794717) (lf 794717)) (node (lf 69827109511283) (lf 936857587298123844) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229436549) (lf 98962489499700) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 1116988373153349678) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 828744803935240200) (lf 16443547813) (lf 16443547813)) (lf 1007731))) (node (node (node (lf 1089541) (lf 3440941) (lf 1089541) (lf 1089541)) (node (lf 11068532865973856010252) (lf 139651063988320) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1504262754990112838) (lf 8855401035659521736776) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 59930162339885) (lf 13959806990) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 11363716799950764785684) (lf 1117024657037197328) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798001593970114710) (lf 138001058463756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507191877809) (lf 127554489745446) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642887) (lf 131954482479120) (lf 14429642887) (lf 14429642887)) (node (lf 4362575925) (lf 94564442964012) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 138004548485228) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672243) (lf 118760544075846) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 127005338443943) (lf 112155286831139) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098123517960) (lf 1144013269854847028) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15638257863) (lf 972874285662797832) (lf 15638257863) (lf 15638257863)) (lf 2089087))) (node (node (node (lf 11074183301) (lf 3408183) (lf 11074183301) (lf 11074183301)) (node (lf 61026049810471) (lf 92365419511824) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 1117004865827766348) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590605) (lf 90170020102166) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758734477) (lf 3244397) (lf 13758734477) (lf 13758734477)) (node (lf 1098979476296204436) (lf 8855256902879259574312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288969) (lf 1130485979774369812) (lf 6510288969) (lf 6510288969)) (node (lf 16577880275) (lf 1044943977013116998) (lf 16577880275) (lf 16577880275))) (node (node (lf 1810581) (lf 94562295316515) (lf 1810581) (lf 1810581)) (node (lf 21475369022) (lf 1144008871808598060) (lf 21475369022) (lf 21475369022)) (node (lf 1876163) (lf 16845930564) (lf 1876163) (lf 1876163)) (node (lf 9372063017957968363734) (lf 130856380121176) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57727112224777) (lf 138546787123235) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668971721) (lf 100062001102902) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751488355205487820872) (lf 108860778528776) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 1116991671687872528) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262711091220) (lf 1144050653250650208) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 62129856897071) (lf 792724804888477732) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 149534722342924) (lf 3506553) (lf 149534722342924) (lf 149534722342924)) (node (lf 135802102669463) (lf 9371846801737359360040) (lf 135802102669463) (lf 135802102669463)) (node (lf 680011) (lf 1130531059885998102) (lf 680011) (lf 680011)) (node (lf 7852564533) (lf 114362364133444) (lf 7852564533) (lf 7852564533))) (node (node (lf 1351717) (lf 107214061174830) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 963865983540789294) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 16846225512) (lf 7047258181) (lf 7047258181)) (lf 136905775456473)) (node (node (lf 101716705222793) (lf 1144024269602144328) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758980235) (lf 1135007169977778230) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899561) (lf 792724803277864972) (lf 136904835899561) (lf 136904835899561)) (lf 3178765)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 131948912312387) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1144031961552699456) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023324234301610) (lf 936839991487938574) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 109960357789828) (lf 3490133) (lf 109960357789828) (lf 109960357789828)) (node (lf 12148170899) (lf 1144024264971190288) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1130531058946473992) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144046262788341934) (lf 882802295128490022) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12147925125) (lf 131954482479139) (lf 12147925125) (lf 12147925125)) (node (lf 499739) (lf 7896017206044386557996) (lf 499739) (lf 499739)) (node (lf 1024093) (lf 118759067967576) (lf 1024093) (lf 1024093)) (node (lf 69827109511255) (lf 972891881875374148) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8412526037914533249156) (lf 1144013269854871604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 9372080992216517935150) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 792723703497785352) (lf 7449944167) (lf 7449944167)) (lf 2056435))) (node (node (node (lf 1409392645) (lf 3359023) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 1135039060579942512) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879004368910) (lf 1080973869248675912) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104396091627) (lf 936831195797438484) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42332338626571) (lf 3539297) (lf 42332338626571) (lf 42332338626571)) (node (lf 134702591025331) (lf 6715389554328785485864) (lf 134702591025331) (lf 134702591025331)) (node (lf 729175) (lf 1130531059214909452) (lf 729175) (lf 729175)) (node (lf 132506789224625) (lf 118759605272664) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1543675913) (lf 92369916002344) (lf 1543675913) (lf 1543675913)) (node (lf 8389107765) (lf 1144008871808335916) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 2056376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672215) (lf 1044953874765250648) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 127005875364007) (lf 117660831105088) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 9298077846437966217268) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 972878683709308936) (lf 16040911015) (lf 16040911015)) (lf 14093884496544902529086))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 11142328842320922066958) (lf 94562295316496) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5570600981) (lf 9298276018015710412876) (lf 5570600981) (lf 5570600981)) (node (lf 9298240007368016167116) (lf 1107982275423682582) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1140973579) (lf 3375473) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258007) (lf 918826688061112360) (lf 65424633258007) (lf 65424633258007)) (node (lf 14564376776) (lf 1130511268542185492) (lf 14564376776) (lf 14564376776)) (node (lf 2007157) (lf 129756332163180) (lf 2007157) (lf 2007157))) (node (node (lf 1826967) (lf 94564442800163) (lf 1826967) (lf 1826967)) (node (lf 581699) (lf 7527082325669036064814) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 16845946950) (lf 1892547) (lf 1892547)) (lf 9372063017957162926262)) (node (node (lf 97318121824421) (lf 139646432968739) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 1144014369366474806) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205487591464) (lf 1107999866670202888) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 1071953480082833550) (lf 100062001020944) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106488855) (lf 138005084799003) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523735147) (lf 101166882258980) (lf 8523735147) (lf 8523735147))) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277862) (lf 1080956277062631464) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1827037) (lf 1071946878649925659) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 118761215950936) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88253503491431971867082756) (lf 95663954616366) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 1135002771931004974) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1130537662861443182) (lf 7315693605) (lf 7315693605)) (lf 136905641238713)) (node (node (lf 6789194545579406164104) (lf 112163273048140) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 963880277192015936) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 11812306956) (lf 132506789159081) (lf 132506789159081)) (lf 3326221)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 136352529055840) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 139646433230912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792478765) (lf 972874286065451022) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 16308920467) (lf 117654187327504) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 1130537656016338952) (lf 135804116164759) (lf 135804116164759)) (node (lf 202317723713644) (lf 11812519974) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 5838659603) (lf 4496818192) (lf 5838659603) (lf 5838659603)) (node (lf 516123) (lf 819749694476828716) (lf 516123) (lf 516123)) (node (lf 2072797) (lf 1441819) (lf 2072797) (lf 2072797)) (node (lf 66528440148023) (lf 9002983993249698086980) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 30239724199943) (lf 100066497658934) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745223) (lf 9297978767246163886132) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986864231) (lf 792724803009429512) (lf 7986864231) (lf 7986864231)) (lf 14020088513050675347516))) (node (node (node (lf 4630814725) (lf 3522863) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1144050653250650179) (lf 130304007577741) (lf 130304007577741)) (node (lf 16107839692) (lf 9298239987019668127816) (lf 16107839692) (lf 16107839692)) (node (lf 139104127639725) (lf 11812372500) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797105876965343236) (lf 3309923) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101716973625493) (lf 783718700582027304) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 1130494775464869902) (lf 5973401673) (lf 5973401673)) (node (lf 1085498367919390896) (lf 134152768061556) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 153933104447496) (lf 900827139132686376) (lf 153933104447496) (lf 153933104447496)) (node (lf 8523358271) (lf 918828888426643500) (lf 8523358271) (lf 8523358271)) (node (lf 193520556802136) (lf 1130522266879852612) (lf 193520556802136) (lf 193520556802136)) (node (lf 136905775308983) (lf 15570960488) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8486322024707362447522) (lf 13087014976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119310502125705) (lf 1116991671688233012) (lf 119310502125705) (lf 119310502125705)) (node (lf 9076870068535266164902) (lf 7305793433487435923464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 140204310388959))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510351) (lf 810743593928343568) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973254165) (lf 1135024762163822678) (lf 5973254165) (lf 5973254165)) (node (lf 9298226494919463764140) (lf 7969876227838769135638) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3154239499) (lf 3359091) (lf 3154239499) (lf 3154239499)) (node (lf 11437512784544503578646) (lf 1116985074618204200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644776136) (lf 1130531059751780372) (lf 16644776136) (lf 16644776136)) (node (lf 7852679221) (lf 1062968271127281752) (lf 7852679221) (lf 7852679221))) (node (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 819750793988456494) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 2056400) (lf 1925283) (lf 1925283)) (lf 66528440295513)) (node (node (lf 97318121824393) (lf 918844288233209928) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769480) (lf 9298059833138968330294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 118756383326216) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 132503030849705) (lf 1144014369366392848) (lf 132503030849705) (lf 132503030849705)) (node (lf 65427317907527) (lf 1130485978969063432) (lf 65427317907527) (lf 65427317907527)) (node (lf 110621361578709332567834670) (lf 11812503588) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14161191059) (lf 3473789) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974313) (lf 9372026945722454507560) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827027) (lf 1130511269750145062) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 1098997068683182168) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88255274414894044026257412) (lf 1135002774548742190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5839069255) (lf 9298059828740921819182) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 16846340214) (lf 15906709733) (lf 15906709733)) (lf 1121531563521933496)) (node (node (lf 8560118009301034123400) (lf 1135019267223158860) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249052438445024641036) (lf 1135017065582231616) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9150634525732254580904) (lf 12349177868) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490065)))) (node (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 11068316684945203691532) (lf 138551552344160) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854107422429315212) (lf 1144050653250650176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 972878684111962126) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3473755) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412501) (lf 131948912312336) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 1130481581190922252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107217) (lf 972891879862108198) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10256777044238822162438) (lf 6442737680) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 9371765739143089799212) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 138001998348358) (lf 8523620447) (lf 8523620447)) (node (lf 69826975162423) (lf 972891882009591878) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88859811120682653817520134) (lf 1135014320695902262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166948361) (lf 98962489475124) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 101166882029576) (lf 7986798631) (lf 7986798631)) (lf 139105000128748))) (node (node (node (lf 13221568645) (lf 3473717) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 1144052856904466556) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 712787) (lf 9150548943038434689100) (lf 712787) (lf 712787)) (node (lf 132507057823917) (lf 13959856148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 112711552835723) (lf 3309929) (lf 112711552835723) (lf 112711552835723)) (node (lf 828761849185206420) (lf 819747495453573160) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794713) (lf 1130533258372415502) (lf 794713) (lf 794713)) (node (lf 111830139851395719213236274) (lf 972885283463430212) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 153937533632520) (lf 1080971124227833896) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028284) (lf 9371909854331165917228) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1130537660042870852) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204310323415) (lf 16510484598) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1384489) (lf 131954482479168) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 107761266884616) (lf 66528037642313) (lf 66528037642313)) (lf 1148555360443678942))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221903) (lf 1144009971319816208) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262711205956) (lf 1117024657037197408) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 7584211051) (lf 118757322850326) (lf 7584211051) (lf 7584211051))) (node (node (lf 95667109314694) (lf 3277175) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957911) (lf 900812290893873192) (lf 101717107957911) (lf 101717107957911)) (node (lf 761883) (lf 16845537300) (lf 761883) (lf 761883)) (node (lf 8121131061) (lf 15839133804) (lf 8121131061) (lf 8121131061))) (node (node (lf 1351843) (lf 810743593928343587) (lf 1351843) (lf 1351843)) (node (lf 5167980613) (lf 9297978763947629002798) (lf 5167980613) (lf 5167980613)) (node (lf 8929278100447367282850) (lf 1130537661385048152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 1693419988130267224)) (node (node (lf 101716705222821) (lf 109964249792584) (lf 101716705222821) (lf 101716705222821)) (node (lf 7181279307) (lf 963870382258569270) (lf 7181279307) (lf 7181279307)) (node (lf 136905372803301) (lf 134149546344456) (lf 136905372803301) (lf 136905372803301)) (lf 3227913))) (node (node (node (lf 2751602697) (lf 3539277) (lf 2751602697) (lf 2751602697)) (node (lf 131953275027624) (lf 6442975248) (lf 131953275027624) (lf 131953275027624)) (node (lf 103367511432038939215151126) (lf 138001058430984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192058031) (lf 13959987236) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 945853788350218387) (lf 3383707) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717040857256) (lf 6715398563727063498796) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056403) (lf 1130537658029604902) (lf 2056403) (lf 2056403)) (node (lf 1117027414004498612) (lf 15839199340) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 99517145063557) (lf 98960543318068) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 9298077843139431333934) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 78074452492296) (lf 16443613413) (lf 16443613413)) (lf 1121530463204868280)) (node (node (lf 3020251147) (lf 117658683703382) (lf 3020251147) (lf 3020251147)) (node (lf 130306155323595) (lf 1080976068271767616) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976939) (lf 9002983962463372509196) (lf 7449976939) (lf 7449976939)) (lf 3277079))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 11611234443) (lf 1135024762163740739) (lf 11611234443) (lf 11611234443)) (node (lf 130306155323589) (lf 1080981565829988416) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 828752500919402510) (lf 16040943819) (lf 16040943819))) (node (node (lf 110512261111943) (lf 3375445) (lf 110512261111943) (lf 110512261111943)) (node (lf 7717953587) (lf 109957605818384) (lf 7717953587) (lf 7717953587)) (node (lf 122610110881991) (lf 138002669043720) (lf 122610110881991) (lf 122610110881991)) (node (lf 9372026984762366017710) (lf 129753378816036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 516157) (lf 9297942734051098345516) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 138001864065092) (lf 6510321741) (lf 6510321741)) (node (lf 66528440377431) (lf 7969885260326791331908) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 6641602578041397330052) (lf 107214464090164) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 1135002771931267118) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 936831194992132104) (lf 15369543845) (lf 15369543845)) (lf 1007723))) (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1117024657037197347) (lf 97318390292645) (lf 97318390292645)) (node (lf 1504253957554880526) (lf 9150548940839411433544) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 68726792233005) (lf 118756785979406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 909820592747806859) (lf 3473761) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 11363716799950764670996) (lf 1135043453861691408) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 882782497342185484) (lf 1777753) (lf 1777753)) (node (lf 132507057856721) (lf 130853024677926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905047) (lf 138549404860432) (lf 14429905047) (lf 14429905047)) (node (lf 4362575917) (lf 1080958476085624876) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 138004682702958) (lf 1827031) (lf 1827031)) (node (lf 136905775538391) (lf 127556637229126) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 100616656707719) (lf 112161125400640) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455614661) (lf 7896107282434980642868) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1044931879700856840) (lf 15638257831) (lf 15638257831)) (lf 69826975227999))) (node (node (node (lf 13221666949) (lf 3424567) (lf 13221666949) (lf 13221666949)) (node (lf 61026049777679) (lf 1080956277062172688) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 1135019264605683788) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590573) (lf 9076545764274534137878) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918828891447050372) (lf 3342701) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 9297978760649094119464) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1130494775867523092) (lf 8120967257) (lf 8120967257)) (node (lf 16577880243) (lf 13288996934) (lf 16577880243) (lf 16577880243))) (node (node (lf 1810573) (lf 94568939257900) (lf 1810573) (lf 1810573)) (node (lf 21475369020) (lf 9298276000423524368428) (lf 21475369020) (lf 21475369020)) (node (lf 1876131) (lf 972886377069330459) (lf 1876131) (lf 1876131)) (node (lf 9372063017957968363702) (lf 134154915053656) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1333088032240467976) (lf 138549404860480) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311039013001) (lf 1080963973643763766) (lf 119311039013001) (lf 119311039013001)) (node (lf 108807751488355205487820840) (lf 972891877848842248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 792729753094504590) (lf 1135006070465789968) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1761367) (lf 1144052852273938528) (lf 1761367) (lf 1761367)) (node (lf 8523751535) (lf 828753601907441700) (lf 8523751535) (lf 8523751535))) (node (node (lf 149534722342920) (lf 3539321) (lf 149534722342920) (lf 149534722342920)) (node (lf 135801968418967) (lf 918826689403387944) (lf 135801968418967) (lf 135801968418967)) (node (lf 679963) (lf 1130533258909286422) (lf 679963) (lf 679963)) (node (lf 112434676557187077582389300) (lf 972885284000301124) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 29140078370853) (lf 918829992434565166) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 95663954591790) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1130534364192292972) (lf 7047258149) (lf 7047258149)) (lf 136905775456441)) (node (node (lf 128105521225897) (lf 963882476215304259) (lf 128105521225897) (lf 128105521225897)) (node (lf 15772246155) (lf 1144014369366736950) (lf 15772246155) (lf 15772246155)) (node (lf 128108474212521) (lf 101166882062348) (lf 128108474212521) (lf 128108474212521)) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1597573) (lf 1597573)) (node (lf 15771984011) (lf 131954482479200) (lf 15771984011) (lf 15771984011)) (node (lf 130306960629957) (lf 131948912312384) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 101166882078734) (lf 1941613) (lf 1941613))) (node (node (lf 900812293645844612) (lf 3539285) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16308936883) (lf 963882476215304208) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 1130533257969762312) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144045712696983726) (lf 114361021808678) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 98966046916740) (lf 107214463729680) (lf 98966046916740) (lf 98966046916740)) (node (lf 1007677) (lf 810742497369554988) (lf 1007677) (lf 1007677)) (node (lf 8389369933) (lf 138003206242392) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511223) (lf 1044949475913433156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8412526040113556504708) (lf 100059853537315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 819754092523339828) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 828752500516749320) (lf 7986815079) (lf 7986815079)) (lf 2056427))) (node (node (node (lf 2483134469) (lf 3408175) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 1144046257687216240) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178579145) (lf 1117002666804510792) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057873101) (lf 792724803814735892) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740152582149) (lf 3162467) (lf 24740152582149) (lf 24740152582149)) (node (lf 99517816152213) (lf 774711499179786280) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769431) (lf 1130537656284774412) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085498367919587536) (lf 127555698294888) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972877333) (lf 107213658521640) (lf 5972877333) (lf 5972877333)) (node (lf 8389107757) (lf 7527172396562072010796) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 891820483057057819) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204444672183) (lf 1062968273274765400) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 127005338427527) (lf 6442975267) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013063) (lf 963869282746941492) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781959) (lf 1071957875511640072) (lf 16577781959) (lf 16577781959)) (lf 14093884496544902398014))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 918828887084204048) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241853509) (lf 9372062994310682837068) (lf 6241853509) (lf 6241853509)) (node (lf 9298240007368016167084) (lf 11812388886) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25839664226311) (lf 3408241) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424633159703) (lf 963862685005905960) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644776150) (lf 1130512368053829652) (lf 16644776150) (lf 16644776150)) (node (lf 8121131123) (lf 130855843790958) (lf 8121131123) (lf 8121131123))) (node (node (lf 1826959) (lf 94568939520044) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 810743596881182766) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 118761215164443) (lf 1892515) (lf 1892515)) (lf 9372058511608756486326)) (node (node (lf 101716168335525) (lf 139648916504640) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 7896107283534492270646) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205353373736) (lf 13959757832) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 1080963973643681808) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254295) (lf 1130480481410842632) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826438324271) (lf 972874287541846052) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986675685277846) (lf 1116985074618466344) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810643) (lf 16845668388) (lf 1810643) (lf 1810643)) (node (lf 139104933028069) (lf 127557308973160) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274414894044227608610) (lf 107214061436974) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 1144009971319963694) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564549) (lf 16846274670) (lf 7852564549) (lf 7852564549)) (lf 136905641107641)) (node (node (lf 8560118009301034123428) (lf 1080976068271767619) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 109957605818432) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 114361558466572) (lf 136904835670185) (lf 136904835670185)) (lf 3375377)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 138546787385379) (lf 59926403964965) (lf 59926403964965)) (node (lf 8117504253868195217548) (lf 1135039055815114816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 59930564993069) (lf 1044931880103510030) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1080981565829988368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 1130538755527983112) (lf 135804653068487) (lf 135804653068487)) (node (lf 202317723713640) (lf 114361558679590) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 3691175943) (lf 13086752784) (lf 3691175943) (lf 3691175943)) (node (lf 1007679) (lf 7379517379178834346028) (lf 1007679) (lf 1007679)) (node (lf 1826911) (lf 1441915) (lf 1826911) (lf 1826911)) (node (lf 69826975260759) (lf 9076770969544670511172) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 56628540203047) (lf 107214598307894) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 900818886352961588) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927751) (lf 828753600028393480) (lf 7449927751) (lf 7449927751)) (lf 14020088513050675216444))) (node (node (node (lf 9463472261) (lf 3375413) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1144050657881211000) (lf 130303739076749) (lf 130303739076749)) (node (lf 16107839688) (lf 9372026963314640552008) (lf 16107839688) (lf 16107839688)) (node (lf 130307900154029) (lf 114361558532116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 3342691) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025317) (lf 810740296198815784) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120901719) (lf 96766552924174) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367650955440) (lf 135252279689334) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1261056275651919880) (lf 918841537642201128) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4228309039) (lf 9298077842039919706156) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130531062973005892) (lf 843877) (lf 843877)) (node (lf 140204310421719) (lf 15839395948) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8486285992611741450374) (lf 131948912050211) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128106595147913) (lf 1135006070466150452) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 936856483759947784) (lf 1908841) (lf 1908841)) (lf 140204511772910))) (node (node (node (lf 1543626759) (lf 3408193) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221931) (lf 819750793317302288) (lf 131403519221931) (lf 131403519221931)) (node (lf 7852466197) (lf 1144031961552781398) (lf 7852466197) (lf 7852466197)) (node (lf 9298240007367613317292) (lf 972891878788366358) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3154239495) (lf 3195253) (lf 3154239495) (lf 3154239495)) (node (lf 11437512780695877238806) (lf 1134999473396121640) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 778333) (lf 1130533258775068692) (lf 778333) (lf 778333)) (node (lf 8389599349) (lf 1098997068146311256) (lf 8389599349) (lf 8389599349))) (node (node (lf 319523) (lf 1116999921515298860) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7527091332868290822190) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130531064315183192) (lf 1990851) (lf 1990851)) (lf 66528306077785)) (node (node (lf 128104984289447) (lf 963880284506996808) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 9371846809433940754486) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 132503030833321) (lf 109955995140112) (lf 132503030833321) (lf 132503030833321)) (node (lf 65426780905495) (lf 1130494775062216712) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735787) (lf 12349374500) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 9372062974519473537064) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 1130512369261789222) (lf 1827019) (lf 1827019)) (node (lf 1135043461982863588) (lf 1108004267937939544) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 99517413531813) (lf 1135014320159031342) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 9371846805035894243374) (lf 6912925767) (lf 6912925767)) (node (lf 16443580645) (lf 76974940848136) (lf 16443580645) (lf 16443580645)) (lf 1121531563521802424)) (node (node (lf 8560118009301034107016) (lf 1135019269370642508) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249124496039062568972) (lf 1144024264971190336) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9150666052579047833768) (lf 7969876222341210996748) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522833)))) (node (node (node (node (lf 1335443) (lf 3457321) (lf 1335443) (lf 1335443)) (node (lf 11068532865973856059428) (lf 139646433230883) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898083468) (lf 1144052852273938496) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 1098979473678565390) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 136347495694352) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 666609712476880908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107185) (lf 13960003622) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12282159251) (lf 10939531280) (lf 12282159251) (lf 12282159251)) (node (lf 2056371) (lf 900814488306450476) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 13960151067) (lf 778327) (lf 778327)) (node (lf 69826975031351) (lf 1044949476047650886) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88859811120685952352403462) (lf 1144014369366499382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 1080962874132135988) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 882802293115224072) (lf 6912794663) (lf 6912794663)) (lf 139105000128732))) (node (node (node (lf 10000375941) (lf 3506485) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 783718697226534928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 942163) (lf 9298122895628379537484) (lf 942163) (lf 942163)) (node (lf 139104396091597) (lf 9002983966861419020308) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988677) (lf 3342697) (lf 11610988677) (lf 11610988677)) (node (lf 1098979476296319140) (lf 7379517376979811090472) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729161) (lf 1130537656418992142) (lf 729161) (lf 729161)) (node (lf 16577896691) (lf 1044942877501489220) (lf 16577896691) (lf 16577896691))) (node (node (lf 221203) (lf 1116985074618228776) (lf 221203) (lf 221203)) (node (lf 175926223028284) (lf 1080958476085887020) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 1130538759554515012) (lf 1892581) (lf 1892581)) (node (lf 140204310323383) (lf 127557845188696) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 22542605918217) (lf 136347495432227) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 900819985864589366) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 936857583271591944) (lf 66528037642281) (lf 66528037642281)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 819754091852234768) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200349672228290580) (lf 1135039055815114848) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 62129856929839) (lf 127553416003606) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9346855575561) (lf 3375481) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 8855337967672552390696) (lf 135802102669491) (lf 135802102669491)) (node (lf 778323) (lf 138001058545686) (lf 778323) (lf 778323)) (node (lf 8389566565) (lf 15973351534) (lf 8389566565) (lf 8389566565))) (node (node (lf 1368227) (lf 810743601377476654) (lf 1368227) (lf 1368227)) (node (lf 6778626117) (lf 9371765740242601426990) (lf 6778626117) (lf 6778626117)) (node (lf 1876069) (lf 16846094424) (lf 1876069) (lf 1876069)) (lf 136905775554793)) (node (node (lf 97318121808009) (lf 1080973874818842696) (lf 97318121808009) (lf 97318121808009)) (node (lf 5167996939) (lf 9150548930943806783542) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388489) (lf 135249057988616) (lf 132506789388489) (lf 132506789388489)) (lf 3293449))) (node (node (node (lf 4899086345) (lf 3359055) (lf 4899086345) (lf 4899086345)) (node (lf 131953275011240) (lf 131948912050192) (lf 131953275011240) (lf 131953275011240)) (node (lf 103367511432038939215052822) (lf 882780298318929928) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140203907735727) (lf 8560262117887677497380) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 783720897457799212) (lf 136351858475188) (lf 136351858475188)) (node (lf 2056395) (lf 16845684774) (lf 2056395) (lf 2056395)) (node (lf 1135041812513980596) (lf 15973417070) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 125906229469349) (lf 107214463828020) (lf 125906229469349) (lf 125906229469349)) (node (lf 118210990497927) (lf 9371864819434403758126) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 936830095480487944) (lf 15906676933) (lf 15906676933)) (lf 2056315)) (node (node (lf 7181017131) (lf 117654187327555) (lf 7181017131) (lf 7181017131)) (node (lf 114912724082829) (lf 1117004865827602496) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261412394) (lf 118756651761676) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375385))))) (node (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 131948912312355) (lf 15772000427) (lf 15772000427)) (node (lf 114912724033677) (lf 1117010363385823296) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943787) (lf 792724803412082702) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (node (lf 7717937171) (lf 1117002666804314128) (lf 7717937171) (lf 7717937171)) (node (lf 122610110881943) (lf 972852292208517128) (lf 122610110881943) (lf 122610110881943)) (node (lf 1080995317913796782) (lf 130852890460196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 434197) (lf 13086752803) (lf 434197) (lf 434197)) (node (lf 499763) (lf 9371729710346070769708) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 138001998282822) (lf 8389402717) (lf 8389402717)) (node (lf 66528440377399) (lf 8560181070686570725444) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 8412526040113757855906) (lf 1116999922052169780) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 1144009971320225838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 9076473698983914684424) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 2072827))) (node (node (node (lf 2483101701) (lf 3506477) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577771) (lf 1117024662070427760) (lf 130304007577771) (lf 130304007577771)) (node (lf 1504262754990112782) (lf 9298122893429356281928) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 110016824881924623630630956) (lf 130851414065166) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 101716973740197) (lf 1144050653250650128) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288983) (lf 1130512367516958732) (lf 6510288983) (lf 6510288983)) (node (lf 132507057856689) (lf 108864000622662) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145159) (lf 138551552344080) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 1116987273641459756) (lf 8389140541) (lf 8389140541)) (node (lf 2089183) (lf 138005085356148) (lf 2089183) (lf 2089183)) (node (lf 136905775538359) (lf 129755660517446) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005875314855) (lf 112163272884288) (lf 127005875314855) (lf 127005875314855)) (node (lf 119310502125765) (lf 900818887963639860) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577847527) (lf 11812274184) (lf 16577847527) (lf 16577847527)) (lf 69826975227967))) (node (node (node (lf 13221798021) (lf 3473719) (lf 13221798021) (lf 13221798021)) (node (lf 11142112669538808283150) (lf 1134999473395925008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 1144026463994642508) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 130307497500845) (lf 91269531746326) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 9371765736944066543656) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 138000521658388) (lf 8120901705) (lf 8120901705)) (node (lf 16309182643) (lf 118761215885400) (lf 16309182643) (lf 16309182643))) (node (node (lf 14765162636) (lf 107213926957100) (lf 14765162636) (lf 14765162636)) (node (lf 1597507) (lf 9372062976718496792620) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 1130537660177088582) (lf 1925351) (lf 1925351)) (node (lf 9372063017957968232630) (lf 135254426697816) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1333122667058085896) (lf 138546787147840) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128107132035209) (lf 1116992771199598646) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 1044949471886901256) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3162439) (lf 10134610055) (lf 10134610055)) (node (lf 1071953480082866342) (lf 1144013269854748688) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 65426915254355) (lf 9298276037806919712880) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826572574767) (lf 7969741127546529169444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 149534722326536) (lf 3187075) (lf 149534722326536) (lf 149534722326536)) (node (lf 135801968320663) (lf 963862685677174824) (lf 135801968320663) (lf 135801968320663)) (node (lf 614427) (lf 1130537656955863062) (lf 614427) (lf 614427)) (node (lf 139104933028083) (lf 13154844740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29140078338053) (lf 95663954444323) (lf 29140078338053) (lf 29140078338053)) (node (lf 1026932878649893058) (lf 1080959575597252654) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 1130537662727225452) (lf 7852630117) (lf 7852630117)) (lf 136905775325369)) (node (node (lf 128104984289417) (lf 112156629106723) (lf 128104984289417) (lf 128104984289417)) (node (lf 1053954476615417994) (lf 9298276005921082507318) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136905372803273) (lf 114361021595660) (lf 136905372803273) (lf 136905372803273)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 8633859947400709554314) (lf 136350381572192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121509793800333) (lf 136347495694400) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722712109) (lf 882802293517877262) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 109962438189190) (lf 3359063) (lf 109962438189190) (lf 109962438189190)) (node (lf 12282388627) (lf 112156629106704) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 1071931485487063048) (lf 135804116164807) (lf 135804116164807)) (node (lf 1974385) (lf 972874287676063782) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 4295254032) (lf 1237015) (lf 1237015)) (node (lf 516147) (lf 9297969755648862617644) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 138004279984232) (lf 16980353229) (lf 16980353229)) (node (lf 66528440279127) (lf 13960249412) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1368103) (lf 100060054945846) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7527091336166825705524) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 7969732104954111623176) (lf 7047274567) (lf 7047274567)) (lf 2072701))) (node (node (node (lf 4630618117) (lf 3457327) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1144046259834699888) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027423944) (lf 1135017065582428232) (lf 14027423944) (lf 14027423944)) (node (lf 132507057873069) (lf 101166882127892) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42332338626565) (lf 3195235) (lf 42332338626565) (lf 42332338626565)) (node (lf 134702322573477) (lf 774711501327269928) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288983) (lf 1130538755796418572) (lf 6510288983) (lf 6510288983)) (node (lf 1085498367919587504) (lf 129754721550444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972877321) (lf 900812295390167080) (lf 5972877321) (lf 5972877321)) (node (lf 4362592311) (lf 900814489917128748) (lf 4362592311) (lf 4362592311)) (node (lf 193520556818524) (lf 1130512371275055172) (lf 193520556818524) (lf 193520556818524)) (node (lf 136905775440087) (lf 1108004269548552280) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 127005875298439) (lf 10939531328) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 9371909858729212428340) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 1107986672530669576) (lf 16577781927) (lf 16577781927)) (lf 14093884496544365527102))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 963864884028997648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7852499033) (lf 1080981565830070358) (lf 7852499033) (lf 7852499033)) (node (lf 8855504637150434525356) (lf 114361558548502) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973575) (lf 3457393) (lf 1140973575) (lf 1140973575)) (node (lf 11437260579116744491030) (lf 92365419708456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136354006221000) (lf 972858889278283796) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389566579) (lf 1704112) (lf 8389566579) (lf 8389566579))) (node (node (lf 14899396750) (lf 94564442988588) (lf 14899396750) (lf 14899396750)) (node (lf 680003) (lf 9297969756748374245422) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1703963) (lf 1990891) (lf 1990891)) (lf 2039929)) (node (node (lf 92919941079177) (lf 139646432993344) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 900819987475267638) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803303) (lf 8560262102494514708488) (lf 136905372803303) (lf 136905372803303)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 97318524526761) (lf 1116992771199516688) (lf 97318524526761) (lf 97318524526761)) (node (lf 65426781003847) (lf 1130481580922486792) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523735143) (lf 1044931881579905060) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685179542) (lf 1134999473396383784) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810635) (lf 138000521805862) (lf 1810635) (lf 1810635)) (node (lf 139104933028021) (lf 135253890367606) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274378863047984037892) (lf 1116988376039227438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026932878448541828) (lf 900815589428756526) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517)) (lf 136904835801273)) (node (node (lf 8560081976655523119240) (lf 1080976073842098252) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551661581) (lf 1080973869248479296) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 972878683977744396) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408145)))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 138549404860512) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 1144046255204073536) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129722662957) (lf 11812323342) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 80396297311661228071944203) (lf 3391835) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1482805) (lf 1135024762163740688) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 9127026696) (lf 135804116066455) (lf 135804116066455)) (node (lf 202317723697256) (lf 12349390886) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 5838659591) (lf 112163272884240) (lf 5838659591) (lf 5838659591)) (node (lf 417835) (lf 819749696624312364) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 2056368) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260727) (lf 118760409858116) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88859811120685952419553314) (lf 1080971125167358006) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259986953) (lf 918833285130879028) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 7969741112153366380552) (lf 7449927719) (lf 7449927719)) (lf 14020088513050138345532))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 792728653582860428) (lf 1144052854756982908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131955422757064) (lf 9372081006510169096264) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104396091621) (lf 12349243412) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025301) (lf 7379508369780556333096) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 101164599435278) (lf 6510288969) (lf 6510288969)) (node (lf 1085497268139327664) (lf 1507504) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 153937533648916) (lf 92369916264488) (lf 153937533648916) (lf 153937533648916)) (node (lf 8523341879) (lf 9371864818334892130348) (lf 8523341879) (lf 8523341879)) (node (lf 876647) (lf 1130533261996294212) (lf 876647) (lf 876647)) (node (lf 140204310421687) (lf 15973613678) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8486322021408760414342) (lf 131952334995520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013061) (lf 1144013269855109172) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642343) (lf 8560172030501967134728) (lf 66528037642343) (lf 66528037642343)) (lf 140204511772894))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 97318524477583) (lf 95661806960656) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852499013) (lf 9298276023513268551766) (lf 7852499013) (lf 7852499013)) (node (lf 1957999) (lf 1044949472826425366) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3277173) (lf 11745222795) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 1144006672785080360) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761939) (lf 1130534358286712852) (lf 761939) (lf 761939)) (node (lf 68727597867061) (lf 14496956504) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 352291) (lf 1135001675037114412) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 7896026214343152943150) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130533263338471512) (lf 1990819) (lf 1990819)) (lf 1693419988264583256)) (node (node (lf 101716168335497) (lf 109962102308936) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 918834385984782390) (lf 1663051) (lf 1663051)) (node (lf 136904835915945) (lf 129751499767816) (lf 136904835915945) (lf 136904835915945)) (lf 3178761))) (node (node (node (lf 1140924423) (lf 3457357) (lf 1140924423) (lf 1140924423)) (node (lf 97318457409704) (lf 112155286831120) (lf 97318457409704) (lf 97318457409704)) (node (lf 103367511432038939215151174) (lf 96766150270984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192090799) (lf 107763145932836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 9372080988917983051816) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056415) (lf 1130522264866586662) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513076) (lf 14497022040) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 95119098552453) (lf 1144009973803499566) (lf 95119098552453) (lf 95119098552453)) (node (lf 5839052807) (lf 918829987938271278) (lf 5839052807) (lf 5839052807)) (node (lf 15638241477) (lf 792711608869699592) (lf 15638241477) (lf 15638241477)) (lf 9187586568371679461560)) (node (node (lf 1400875) (lf 1144026466477916236) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 963882476215304256) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9150666052578913616040) (lf 972891878117277708) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3391763)))) (node (node (node (node (lf 1597587) (lf 3375405) (lf 1597587) (lf 1597587)) (node (lf 11068532857727317475340) (lf 139648916504672) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449698375) (lf 918844281589432392) (lf 7449698375) (lf 7449698375)) (node (lf 68726792429645) (lf 12349194254) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 11363464594523139899412) (lf 138546787385360) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 1130485979237498892) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192074449) (lf 8560262118987189125158) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429642899) (lf 6442999824) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 918828887084367916) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 138003206307928) (lf 8523604055) (lf 8523604055)) (node (lf 65427854778423) (lf 13960265798) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 100617059377319) (lf 109955995164736) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1116991671687970868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 891809492369981448) (lf 16040927463) (lf 16040927463)) (lf 139105000063196))) (node (node (node (lf 11074117765) (lf 3522869) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 819747494782369808) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 679955) (lf 9371909871923351961676) (lf 679955) (lf 679955)) (node (lf 139104396091565) (lf 118757188632596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472325) (lf 3391851) (lf 13758472325) (lf 13758472325)) (node (lf 1098979476296319124) (lf 7896026211044618059816) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 991321) (lf 1130538755930636302) (lf 991321) (lf 991321)) (node (lf 16443662547) (lf 13154779204) (lf 16443662547) (lf 16443662547))) (node (node (lf 221195) (lf 1134999476013858856) (lf 221195) (lf 221195)) (node (lf 175926223028284) (lf 1116987273641721900) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 13153894427) (lf 1925349) (lf 1925349)) (node (lf 140204310192311) (lf 9003074076237361938520) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727112241189) (lf 136347495456832) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 918834384642506806) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 7969885227341442498568) (lf 62129453998121) (lf 62129453998121)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 98960341893136) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262711205908) (lf 1144046255204073568) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 69826572574823) (lf 130851950936086) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1224988445433233416) (lf 3424633) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 9150485872852442087464) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 1130511268676403222) (lf 778315) (lf 778315)) (node (lf 68727329300533) (lf 16376004724) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1400995) (lf 819750793317302307) (lf 1400995) (lf 1400995)) (node (lf 5167947781) (lf 900815587818078254) (lf 5167947781) (lf 5167947781)) (node (lf 7315726437) (lf 1130533264412213352) (lf 7315726437) (lf 7315726437)) (lf 136905775554777)) (node (node (lf 128104984289445) (lf 1117002671837872200) (lf 128104984289445) (lf 128104984289445)) (node (lf 614411) (lf 1080963973644025910) (lf 614411) (lf 614411)) (node (lf 132506789388457) (lf 7969660049559096819724) (lf 132506789388457) (lf 132506789388457)) (lf 3326217))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 40134926016521) (lf 40134926016521)) (node (lf 1466419) (lf 136347495432208) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1130511267736879112) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203773485231) (lf 9002983975657512042532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3556941843) (lf 3441023) (lf 3556941843) (lf 3556941843)) (node (lf 1116994424628740264) (lf 7527055302971760164908) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1126021967398977738) (lf 12349472795) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1135043461982748852) (lf 16376070260) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 99517413499013) (lf 98962489376803) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023044231) (lf 963865984212058158) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676901) (lf 81372987424776) (lf 15906676901) (lf 15906676901)) (lf 1024123)) (node (node (lf 3154468875) (lf 117660831187030) (lf 3154468875) (lf 3154468875)) (node (lf 130305886871749) (lf 1135019264605519936) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235)) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p41037 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a642cf8686a17b119485dc2c5025142ce1a890b2a143428432550b984160c8285bc1550b360b340cd50b3808a42ca85ac1550b3a066a803c5a5200d42ce1de836ca1630d2c0aa859d03360de416284650e9142be1a5859908d20de2856c1e3011d42ae44e8818a15313d420950a784aa1ab2243c54f0d09120e243848309fd42962e490a3a08622da850c54f0de9414e3a2867f0ab52a8e5518665154d12861a983ab20a5127e24f84f309413f760388fdca13f1af42c0855a9ed30d447b45093859a424a84ec59908ea0de23eec89d0fb9426e030808ca13300d43a5476b8aea1dac2f9509382aa424a84bc7b70d1942562458386a127164402c819aa1231af43b0874887030d4c1c047fb91921fea847c1e90792023a1c2c06b07093f160388fc4a11b2c3c5d0832d16112c3e1938323064a2c3a845c4f109d61eda844c0350112003c06246ff8e5a1ed237cc15b007e061232ac6ff0a821be2328c6550a7e1942843c77f0a1a02c4811862504424216479882591a22092414c85f1051420e2c785c8a10307e4126507f8b0a063283ec5810ded41ee08e80f505820bf283cc2dd064141de3fa83f510be21ea7b2c24d0f023d9283ac85111793a662c785911d3105be0a9802d043205ba839c0ef02191d2e04c80c48e8f1d1c2a4874a9d933b2c76686911d9141c60ae81b98b5e06e2837c0db040a026411e506d8c323cd2835c2d311fe21164708844a0d31d143a182e70935235647488d4a0cf057c1028020a0cb004c2ad5063869601741bc48d79192235a830c2890641417e0ae85ab0ab5417634587d6a0b71b6c36a8a649013020c40488e90fb1416634588b6a0af116c82ac8f1111323844444f5d8efe3d72829c03b06d941462ad878b0d8613fa827c59f0bdd413618c885311f6212a825c331067923b647687cb8f96228429648df91e21d5c3e6c7cd11bd41261938792a08f141c3c8436186920d82822c8072087239c433504182a605ba3c9c77f0f2540fe030808aa07b07b40fa81a1011540ee3bf832b0f251afe3c586bea0731f9c40550379ef21a1a81ac22706411afe35f84fea067158c1cc85c8a0630f6428283f2a05f149c3dc502da03e14b2815c7890a461cfc3db50298bce10b435b502786623fe2812c7810e161ea2811c32d0c4a1e5a810c52f203f0d041fcc8a71152216a1fac3f509b20fe280ec503096e14a280dc50d0c323d723cfc50f0f3d40663328f36a02f1e1c3ce879f0d7a15ec2ad409182b600e42c182b503c2062a047c091000a023a80ac061011d1f0e02283688f83000c3e187c0a02718141f35011802e0274094849309fd0e260378388a01f1e2439187b709e61b22806c52f0f5e402e7ac889ea013228c400c8e110010e261a984970b5a0e22803c15d05be07640db50058aca05ba801c15d03a20b7c0db50018d0e17fc11e4fff85220c827fec28905d53fee022810c9ff30c9c1a04ff791ce22da7fac0ef02511eee3c487ba87070d4c1c148c791ce231a7f9cff11171219644e88649fe323a4404438389160eb41c14fef8b463f9a7f6c0f10641204602182b902191f263e488109fd709441904fe986a60e0a7f3c35307093f8e0ae8fe29fbb0d4c7ee4fe5855e160c36086fc9fc706dc2d285b107a13f8632b82689ec715fc32747918efe1e42440cf6311013f7e3c481b90b5616bc3dd4fdd8b620e127edc5af036d3f660ae81b89faf080c137826890fb21f447d889e9fab153c37b4fd3840609a27e8c35307113f3e7e0852e9f9b0d4c2d8838891b305742d881b88fcf23643f34fb98ac63ee27e5c8fb10f9230e46c88c29f931af437a483f907e31743208b40907f18f43248b3c8fa71f4c41f4fc78f0e1e7a431c8e910c53f162d881b69f87227c447c8fb111d1f3e3e78880904323bc4104fc19eb622827dfc5eb07a9224645488909f7b224445488489f77219444e880e9f7315a434b47b58f121ed27dbc86311d222e27a9c53b1ea623027dac6d706561e527d9c5ff0c993e8e7d186929f6320e447088f091f323e447d88349f5f080c1334fad8406191c0bc82388bef14f43a245f58bea14f42fb4fab8a92153c3414fa98a7a14fc3414fa78b4e1d127d2c6651f421a547d1c8f911f6232a467c7cf119d3e863c085210cca1ea27cfc30705a53e76178831b04d93e6e0af816106413e66101823a9f2f031c1364f518f0219947a84f9587c613fa7c9c7870c921e827c8c5bd0d293e3e1978f6a9f1b3dcc19e47f390b6038c3e8c7d10fe53e2e0ba82369f130a8c7c3c855106f23bc41b4f8586aa0d5c27f4f83887611ea7c0c2a71ef13dfe30d82209efb0a247bc4f7b91da23bc3ff4f7984060c827bbc0fd026d3dd63bf86d7067a1e4c7b9cf5b10a93d5e21c84fe8fab1dfc196861b0d26232c46687d50f9621f4476879709aa3d5a7b8c23d1edf08ec7b6c17504f53dae14082d29ed316041b64f67900e1a2e47388128d131a242a3868a915b0cf442ec7d310b920ce3e988328f7f1efc456853a9ecb3d7c3d74f6391a224027b0c24d1ebf2404417c8d1105d20ae47d882a9ebb1a4c3cb88cd1eb723bc4764f5991f623e27abc4d9084d3d5629d88b71ea7239c4564f51866614843d78f4f86823d3647c88fb10a50d1628c852e86870d1418283429e9719a434a453387c2104a298c53309aa14c27a4c32f0685) (ReplayFast.packedGroup 6 0xb7c86451958086160c15c818aa3270e9c1b651918b0a011c1b7518f813a404a3efc58f072e009c2b287dea31b083c190518b8c0e083a87fc54f0a7e1bea026c025009a43fa8c4c0ef056604327e2c1cd1f89461e023836c8fbf1f7c0414485890a11fc27f518584ae43128c1c245083923262bb83b911913da60228f689193010446451818566062a8bfc06f1fdd45f62b88360a0bb165c01280dd20b945ee35583b90be145e61f0860a836f01c40db505d848a020c82e8198a2ef1dbc1e185f4a2eb08941905173a226022a8b8c46509a145be1b08fb70b8d45b62c1818aa2d700cc1c781711fe73fcc841516985120bb28b3c4eb0939459629e8fe6a2c700e404651618a7a06228afc5790311457601c9120a2b70f1404751598d5617c28abc585031145561178188a2a700e40c25151807202228a7c0170219433e12d80daa17b00cc85e8170883b16440e08198882f105c277841ca1771a2c86790b5002e42ea867c59d00ba1a2c8678198a29b1904358426384c616ac7ec501b84c6406a8a5d0610219434602d90d0a2931b9c2ad51478876451289cc6032271451629687f71141450e0778ffaa28316bc0da513f82820b0a89ec20b0ab544ee30391398136083a89bc59f0ae61a642f751358482084413b512d9f561d32886c57d0c9543f645c85c8a1a7079c04750b18076019404545cd851603ea2e5c28f01f514d62e685350b9542ae45b85c2a00b0194802509f8e864276293814ea10f0f8c052507b86360bc2834c7c51031414e2b185c6a06b42ac85a50258ef61af43bc502384b2406e2d581b4a02316c41c350058b460e1a7efc05d21613ed62bd90349f5b03bc83d4f7f801e404207bcf8501ed23ee2d3905291df16bc83448e98b4e44320dbc1d1036d239e3bf901a91c30cb484348db82ba3f7a469c78d09fd23461968f7e91930d4489648bf80be445a45ac39321f922ce1a8909e9163017486948a986964272453c153200922763bf90229137147c81247998efe1e620b6c15302d905ce0a9817282d7054c0b5417182a605c20cec15503390de61a58378833305540cc419782aa065a3d5c7810f551ec63c087b08f5b1e043d647a98f021ea244cc26f1f59217e3bf8fb48f2b1dfc3ca47978efe1e5a3d7c7810f5d03b642f80ec900b217c40247f590be1fd2445c8a9114d21e6454888a90a322a443c48039152200a3e3c8510f8d1fae42887ea8f8b22743e2486d913a21b23f4c89d0fd1025e468809690ef234443b487191a221c240ec8d110391fc646887f09073238441c45fd91de17f23fbc8ef0fed1f8647787e08f7b23bc3de487591de21d235dc8fb0d751fe647d87f8908323ec42048979192236a3f2c8e90fc9000e47380028d77234c35d45fd917e17f229dc8b50a752256459853a909f22c429d44e9913213a2426c89b09d11fe644a84e88fef225c2744319909e0c623f0c84d063103b63fc80ec8f7b1fdc07640978fc2025a001c7bd00051f163e280028f8f1f1c00151338a9e1932898c5a9070144be03090dea16b017485a50cb872a432a1c2c353070941fe0ad907e82df15ac0b7501386aa404a3cfc7870f3d1f0e1a887c2870701bc1c1500380da400a364c78b0d91083e0af820e8f6f1e243db47b98f121ee20dac15d036906ce0ae81b287cf0d541f3418d82b606320c5c15b0315061e0ad81868313056c0c441b182ba06c21b4c35106d10dbe1a8836e8c171e34305479d8f0e1e723cdc7870f350e1e1a98386852b058414a444786ae111a0c2c15b03091e863c387a086d70d441b5436786a20d9a173c06d05cd43e62d690f8a00f01b4803502f8f1240ba46cc07111b13e4e2878f92a25b101c1b5512b86360baa80ac1e320293f6e0eb8fc4833716440aa8fdb033544a634885c2a24f01947f351258b523f9a88cc5ff0c953fde03191189027163c4098ff72105448e13d8f7904f944860308088a17b0a5c086486780c6075c861481b90a2206a409c1550696204c433819b217a0de288fc037207d44761f18418a2370b64190511983a6022288bc1e3011144560449113800e036a82cd0590b8d444609480090111443e29187baa21b0d4435e909f0cfe1d327edd0590b910b9e0ae82e71fb5442e3e08868a213057417085af036506de0ae81b7036a0b647f550c382ba430a883c45b220b2284443c8ef110d43461a590d081ef1afc27f80f7088d440e3b684cea20305540cd50ff81ba020a0dcc06d02ba0b9c0dc50fd8ac21d548414fc582ba3f12868c46b06f13f1616f8fc48f971f2c44350c38b5e430a83ac22d06413f360388fcc8fbf1f7c83a85c6892b125486850fb903614ec42888b4a12b01bc84a50f986a601bc24b8386a01b146c80650f7806e0232859c577216543d601d808a909723ec4258318a1e7095419050f18ae617fc34c864ea1df153c34350ed806e022a875c15d1f8943a639982eea1cf1ccc24f436d86a20db2872c0370111438e27c84f50931438618d8264a1bf00d404450dd806a022a863c3c1218d436e1298320a1b30b8c18050d785520c8286ac5fb0c5142562d1835307624252869c34b059a427485a90aba15621b2868c48f09fd433e12080daa19b1c8c2ad50cb80a642ba457c8e9115e14ea81ad0350c9d43260ae81b6a18f15dc2f950c58132036a861c2e1036d43062ff8686a17f)) (q (ReplayFast.packedGroup 6 0x1c2c9378342a67b0c9419d46158c3a185294cc3670a224a6299dc51b0a594ce61018237047202f405b8021034207b40f5869900be09aa99bd3310ab61e2c1468f78a66b080c3c4867d1ef24cce14591e6a663068c33d8faea65f13c40a3532d8cfa40ba7b6c2891efa3db415d42c99eb21ebc3d584e10592212a995c4af0a614ca62969327a0161eb2992c4a71f054c8e29387b6a6431bbc3cd531f86364c760ba8238a3cf099c134809923cd474617c817523a247b298dc327239d4c660349070a413011490453178c921e7a98ac67d0f694c4e23787f6a19b1ca486653118a4e40bc3db867921994c3e15d930d8212419a985c03903ba1f6a206c03f046a06321ffc3ff081a13fa984c57b25a94c1e2c78563260e12fc8415307916e410c16bc4ab25ad0b5616b830f05a919ce2fd8672a60b03c48cd441d80a2107285ecff121794c0e022836ea253157c8944ff580c23fd2980cd771c2a070470352ff898e131425a8c20a5fb17fc2d48682a14315ec85052fb8b1a1d442e452f9853a05c297bc4c90ef14bd60ed82bea0b341640cc4fbb8ae200cc7dd52f3806615c48205065802a41927ddc3611f764102978c64b01821932977c56306c13f3e7e78796a5db3f043cb52eb807e15fc11a8188a18f168486352e98b4e1a1a3edc23124bd077e2bc86ab03be17c2059c0b30fce1f6a96cc58125b13d9e7b39040a2ef1aac0f29176901315c4019880920814b9e2af81c10b8d4b9642a833a904b209442c52e385e20c02970c72b09310dae2be803b07760daa96fcfbb06c14a3e083928ea17f17fc85f52dd8dce1b2296dc6e70f394b661db83669fab3f5432652b780864ada3efc0530fbd4b5e0298378a5ab17fc82f52d386a20d4c1e852d18b1a1d4c2e452cf82fe08da1b5c40506d54b363e4853a8be70ef43b785f2a5970fbc1ce8360a59318b431c855aa58f141c90152c58a4a1ccc092849ca587144c3ce8fc70dce4aba960c5e70e5e0dec33d81a30b654afe19f884510ad4af63c6860509fd4aee08f812300414ae6269849ea56f0ae494052b5841209a2959c35106aa104a958c50524714abe31b862b0ab54ab637586f30ab54aae28d91c12553402c296528d8e0e1b343ab462380f6039a30ac6230c2a4a327b2c1f901a23d92953c5170a36302a952c5490a7a1bea7b2c3390ce23d92951c0b90041470619b91c0a54314c4071929f8fea22aa94ec07f01cd4a6e2e8837b07954a662c08f6906da4a5e05f8146844713e427a849c843f088c184821ea52309cc9485295886a105a949cf0d1b8e0e4478e5291833e09aa947c50b0dc21e6482a928aa51b3d542e3528b887612ac22f5289a31e13fa943c50d23664912942c5131f8d4a0e19292469f633ec415252818b06063293fc72b0a461eda44ec50511da227293ec19f05dd49ee33e87b8a4f3195476f5277a256099a93ac61b245d49ce338824ca4e30cf4937cf4d0f5949b613481d104d93d863388f610f6149ae283885ea4d307e44705267888a03ea932c0690361489691288f0a4c716f476c5227a44e1d6a930c32902ca0a9292fc57f031149761268833084d46862bd91a10c9d121e2a48486a4b714343cb52598d8a469a92bc75723961eb27f0c0c71fc148fe194828102ca0a7c91f8222a4ab39cc76d92538afe061a928c72d0f6d493e33387aaa49b140c25c8528a497160c2bf87a0a383146c8e052498972117a923c1f904414916312850d0f31490e286889ca4830c9491a8855067a0c441878221054648fe41c8822a46b208441b9234a47b19f437f523b861e0a8a91cc3d907ed48de2858794a46b0884919c317054548c6377879ca45f0ccc916c6650a424782915c70105e148a626e845ea44f1f4c47252259112117a911c1a905d148863e28894a43f19547a2521d8e6e1cf490dc63b0c5e156a8f9c51f23e5486619987ac9c4f19c471351f58a4247d290bc32b0dc21e528ddd1bb08f5477e8f0869309be477c46648e39116238a90ac60d0479484e33387aea4230a2415f520f89ea1062906c6551de5482e7b98794a41315f41b652079f1a1e52902c1a505d146f62858757237a1e52901c33d1ee61e5a7decfbd05a5475e19591d70f2948062d581b2a3ff19f4133806904d147f64578868a3f73d643d751f9837a3a428fbc85d11c947d633287aea3e71c2c3d651f18b7a1a5a8f7c60d0f2d47b60ba82bca3d7064416851e987b2109a8f3c0690041479631f8fc6a3c73d6c82351e19f461eba8efc87507ed44b62d3912ca3bb16b41c051db8a420f648e951d98ce21eba8ebcfb10545475647e8f5b10bd474e3d78881084d474618d8238a39f142c36a8794a39b14848e151cb8f9a23fa8e4c88908b5471e38e87aca38b046416951c3866e470638687aca37f20e415148839f52167c2f848339066220a8dec7cd11e146ee448890290a3214447a51b98b06061a8dbc8f10f9a1d6a8dac3e709fd46ce479887707ed46c62bd86f70a9e192a0c2c043030946be0cf8264a35b15e40c34fe980de3fa2802c03903110ed61da9004a35716740cc51a9a0c21bea8d3c0f1052946968c5832084c701a41314319849a20bc18c51a380d6449280dc069203546862a786faa33f212c40f8220a1df1524877519d807e06228c3c585230d42f62b890bca3371b0414a5199836a3df4864519780da) (q (ReplayFast.packedGroup 6 0x4e4e9ca8bb2a6fb1eec32b8692a6cf030c11d53638cfe45e29adc0c31f314d663969322a69b4d3481753578cae40ba9a6c657273547be33e82710d5d4746198932d169937fe6098c65176e0c9c6ff939318c537fe63291ef0a02304c1938dff0c1a4d726ffcc6523de4d346098dff23a22d0c9ab9351864e490c47088f7062222b28e8cc1326fa179c8e8936715e137fe6098c6518be4d445a1861b028a14449ad8dfea6a313c41939351068221547ad924526af1444623534d8a02304c193834310aa3d6c3cb8511188e186462f931b269a318a9aac27502ea4c7c15d535186620cbc5c38f7d17c94d36609832705f20bd45788be500f60cbc19d885510b2215c7ad87f110024d341938511188e4d5c2f393550272046462a84c926a14d5625284ab26a231529a6cc13064e0bd45f2832f0676216440e87f110aa3d6c429882b05f24d54578807b0a22311c9ab807b269a2e1c0c881c502c64d640a182c0a6b30c6c0a2823ca6ab0be457882f517ca179c36586f10dd20ad49b19359170e06442888c470c4a2d0c0a2823d03ee4d528f7cc6523de4e5a8aac03f22a94e6e068824ca73305d413a931f05814e5e6098c63272b0c9c9c9c343272321547ad91cea48b186492d51ef98ca304c19391ef248a4e2e306850b26bb4ddc3cb5245a48a4d729c4c17d03e9474613a91d0a6cf304c1a188571002216440e87f110a6210403d936717ca0cbc9c48191269a2e1a9c4c1c502c60b0c15e80fd04fe04ec16884a50e021dda9b3c289057e0af407e8163027604cc0e284ab021e063c8748c54a6bb304c9be85e70d1e1d3c1938a21143a0e2c3b9877b0e02132462a935d16864e249b38be51e9204644298ef91dfe3bec420855f0a6a1b3c30982d51172164445753678bce4df43b9872705121dec9c48af1064e132462a935d1686288c50f82bd02fa4dbc9c58b8703f24d9c47086ad085a311a9c5c273264a1aba9c4c4a500f60d0c6d88eff10ae0efc4008ee708b204ea9aec4a526ba0cc45c382711d6d4df62f383270d961bc4374923711ee21748139359170d4dee1b18586a69b09c49988f98a48b304c17a8be5065e49149a651ef98ca304c19391ef26f618349c5937d27220a2415e857f271219329bec60d18260c9c9be939197ca4e3e7a488551eb64e362858796a7170c9c5118a1f0de21ba491b88f710ba409c1a08b87065e2f94144938527131e343018320a70b156c9b781ab05d54dee62f937b270a2d0c9c3c61b1df54e1662f8d2b1df63adc30c8c470186051c9c0827b23da05d49c1c31b04794e061018f7926ff0ab411e537d851247b46958eb71efa09ea9bdcc1326f30c9c91b937791ee21741a153758c363b6a8f7cc13064e0be41a188551eb6142c8f78c5f18260c9c28593750f2e186c5a1537598be304c193850b0f2e186462380c3028e0acc9b9c23f047a080c13d52378d9648da9b8c07b02714dbe39387310ab54db608c8138a6d702c4110536980ea039a9b3c78d0512181c190535da6ba2bc403d833b10ae200409d813901fa046415f828917c94d960a082baa6bb09d40ba86b7078a07d29acca23143e4c949ae534d8bce304c1938a23143e0be417a8af117ca01ec197833b10aa216442b8f5b0fe2200409c811918aa13249a6860d26c61dc4392872f26b14d8e3658792a6a318345118a1f0c5e18ec3208c470a1a1e6436587710e4a1cbc2ad534d8992304c19382f517ca0cbc19d88590fe2214c420882b05f2179c9a687710e021c943979350a69b304c19382f517ca0cbc19d88590fe24d329b0c16303e94d7e0ba81f4a6bb1abc3568271085a2d0c62380b10c4a0f649435245894a179c60983271446287c922877b0ee20be417a833b0e022bc45f2885310b201ec41588410fe212ac62a87250e5e4d449acd2c9188e4d6431d9356a6b3288c50f92c9188e156c3179357968602c4073535195e24d445c3819105a20c5c9aac0d1048d4d462f38a23143e4d442ad935526a62d0a9aacaf10bce4d5c9ac86ad085a4d529adc0b1188d4d6657886a326aa0d8c1e5841707aa0df486f5357a0524d569a78c46a6a709c40c0931d840608e2922c4a50bce304c1938a23143e1b2c37886e90956142c62a833b10a6215442c882b1eb61fc43cc860d269a1de439787330ab62f949a88b87263a1abc356842d188e49140688b4301ca09d403d8af0a63b195c30380d1049e09340c881f915e22d0c13a931ca6a319dc10586af22f209cc1388c4715e22d0c9a7c0b10c454d3617c82b715e2051c9a5c07b2663029c07353258cee19ec2ad500d8f024032983c38f260d4b9e2c892e6a58f0c9c96352498a0649220dbc5b1036d45ae2b8916aa0bb015c82e52998b024a62909c33924254bee1389330a5f3145c99251298b1644a2947c56125f5460e2b792f8a2f70cac9474f658a423d922f9c5770be51f7e2bb917a8f0b070c3ef478380a2460a076c13d01d91aee3c186ba8bfb1e142fe47bd827a1ef204bc13f012d471e19b91c6a30b01a48c2517d806645f28d5c05d2355485e2859216a48b0cb49225193808a464a454c05b11513dd61938f74881b15fc206530585624c12981c5812605455e0239156a693144c3ce501180e2404283fc04720fd4d1e282852ea68b069402f81eea687067c17451c78a3e471a9a0c7270e624b2299fc51f0666) (ReplayFast.packedGroup 6 0x1fc428e8471109947be9918789278a0c6c988876103020b040a0823e9db73b6c8f7940b8d3a40baa04c5010f2d501e2f386b4a80b0cbc5ac51efa3de40baa01c01b01b54fe639e93f8a3df47bc7d6c6790cfa1a6c34c878926463e6ca01909d05c643641c481b902ea07bc0429405079612348488fad02515016171862f06a222cc90d8fad0e6a04a2a01d3230cf219f434c863b27f2098c180817503de021406d809f01323e2a9fdc28d064147be33c869b0d321e249918f9b0e461d9c90d835106a60f2a76dcedb27f647baa00d38305814ffe2d68f9b064208f4146828b017a02dc3a4837d00414fee81782751f021a8435193f18f12149c991917521b2053c9f58301205613328f7cf811db647bc9f885dd0bd617449fd53fd86423e6c103855aa7f7149c3dd90d9029e0c049fcc78905121cdc1908205040e4fde83280daa7e33e049fb82f302ea08fc05393f1204e21643f880e301ce031c03a909d03de149c03688daa7e34fc45c153f79f020d0c42c87f10a4e1eec18093f58a4e1e2414482e30e6e1cf4190814f040a081c06380db01c641940538181047d4fce068896ca79b01ec57653b39f0a419a8f7cf810cf219d43c48527264647bc2ee85eb278a4364102814f01b6419439b8300a3df1adc21683271f02195c8f793b305e64fc48138f7327994fc61938b5927df0cbc19f93ed90aa3d6c98d53b3a646149c9d9830106863b6481582e310a621640a78fcb0fe2031c9e181c101c947be3c48b830662034419d8853105609340fb93c49f031e2413882031f0208e276dc38b0bce0d0c42c87f11db640bc2f391ef05f21e24351932322ea1d9c9f5909d07120f4c1e5803b22414fae83793b700d60f4a9e1cab315ca2b9c1ec80d10a3a109a76dd1ef05f21d3c34787890d5e3b6c9d98ed90cea16442af85c31f3622e47f893c3038206fc6d380e51ce6031c0bf93e7a24242729e1c211127205b498881811ce54ede02f906ea2eb0a9c8ba53b580820dba9d4c01702514b4e96993a9181a2c8c196861b205e195c2858f5ca7534b4c9d493b5276e4f0c31a93d4a7cb0aa40a353c3a76e2d9460684330cd23cdc2ff92e926454ede4d789b30f123de414693b70c6a191c2ad8681205d4ede2198ecf04de4eda9dac2f905ea2b3c5e193e516ca09ec9e153a9a5a64ea49f393b502ea4f5a9dac27b27694fa60c88e92a7531e249d493e7981a47445fc53e5935e26cc3c48f79051a1e249f2843308164f7628893dca7cb4c8c81787290e561d943b385ff0ab615f49f1c3d5079601947e853e180c606c26e4c203181a1e249d48f7917f210cc15386191b9208f401a912101124e2e02f909ca5a70c9c9c592d2a7bf042c986538d8c1a4e329edc78927b64f760a382a91ef14f6e05380c30c462b929ecc0c318814f3e11b80c3278f10cc767534b828e13ac3dc87b704b61c040a7810f05a54b4e193934b278e0d0c42a8f5b25a609e49e752d3a7b20bcc9e3834310aa3d6c1938789279e078c0f28527264640bc12a825b029e23ee1c485a71f360c841468749091a0f4496983d311f60d8c21953cf9db64f3c30d91cf167d4f669e393d3a76e1e2418082890a4e4c8c817832121b2181c0a793cb813e083a9dbc78906020a242939323205e0c8486c93b6a78f0d0c42a8f5b278e4f2c0ba93d127a64f5e061823d040e4f5699192e9205d4f4e1939245239e310a9e8c327279f473c62d53cd82ea4c7c11f8141246e0b029e4c5a727914f2e3c4830105124c8c81783210e7a4f261038686a78f1e241018f7d278a09bc18053c584724ebe1538320a6974ebc9a553c383224eca9dfc6570f694d2e17c827d277e4d2a9e0c0fd021e04ca9dfcedb0c364c8c3958767167212ac76b53bda48a2ccc9ddc61b27194d2e17c827d0686215c40088590fe20bd459e934b17bd4ede130814ea6972bac03d93b70a224d2c0a380fd264604cc39593b98232313a9a5d34b15d54ede62084330c4a3b2a9d7c2f905ea0c9c1a1885510b23d6c3f893af04f64cc49dac5110186051c159823ea7673a4c8849322a6630d0c42c881d0fe24ecc5728bd716ee01ec0c881c502c64cc411f53b38686216440e88551eb60c9c28692450f2a2bac5ef8b810d9601ec0c881c502c608fc11c831b02820b029d7c789275e4ea49d553b18d02156a9d5c20305f21e24572807b27554ebe92282f915d601ec3c493aca753080c06193a8a75b080c9d5c0e7014e4ea67bc93a7854e08f29c9c7370ab51fae5cd8bb51bfe1fac9c953a581a203929d1c8cf205e195c34a51d1886641b23f5cbb5173647443f5539f816248e28e8c60d176a0c9c991872d271e2e423f5cb9b064e47443f5539d8c4a4daa8e8d32d169a2e6c8e8833b2646214c380872b0e5a20ac4208bad17220464169831726994df605880e28fd72e6c9be8b4d204e21547ad939f17362ec49be87eb169922f610391788fd70c9c81388551eb6491442c88cf0fe2214c415874f04220cc41c5866901a23d2c349824d01c60394127855f03fe01ec03c8591016a17243f588bca6fb2e6c5d88327273a2c3430d937d273f2ec4586861b17360c9c9c6539da73a4e7c5d453a18ef61dd42f090cca73f080c3c4851101860c8411e8147008603c4086539d864e1864922937d91e623dc467885d06820cbc5c885270e5a4df29cbc32f1f19)))) (q (q (ReplayFast.packedGroup 6 0xa3413d81750f123e6c19393f9068221547ad92450f12519c9eb85110bfe191ca2d5467a636310aa32c31b055a08daa31c32727f20d0442a8f5b27a15186991878928a60a24a2fd3c90641517615e82bf0302050ca2dcf850ab5515e62d8b8127db4fb481344099bfe102481748db8372236c034909ca8ab05d40f681f5010a236a204cdff0fd611c4247840884c7098c46d806d029d50ae08c8136a743034421344098812150c2a2853f0bc21bc4a1593a10e561cb4252945327f20c9c1c5818128720b0c07e9455068221547ad92451d6e09ec0dd9456a8b3191c9bd5457842239d40a08fbb047a15f477354559702313c5ef90270232510a204c40928a709e475b5451849a513e417942d90b24cf2204c4090bda3dbe13d8eb6881f064474444098a4e4c8c807840926461cac2d3900f0a4e1e248608687040e1814190828b088e13fc0a181451ede0b0a204c72b0b4e1e247cd83270d961d7c204855b12da3e148138501241510263c485ff040e1814190942d05160abc223823d09fe103c20493e2891f123c8178dfea8970d8c9f154418636430aa1ec1a1010a07c2a1cc31b05793e5606b8020891f37fc3f58471091e1a04a1c944126461ecca1e85410a861514a27944b0e9251442bf857305863adc13e825b04b207c40438789029e050c7ca54519d6e09f40be85e526f5512e14487892895513e2a285430a821ecc34087890b0615d475b827d04b6096412a81f1010e51343a4814f0a223e5695d84931f2951363c49060a87b19fc3408657091e1e24a1e828d289743cc75b46c9851a1b22a20cdff0fd611c4a205449857a0afc0218188a88f0cbc1a05445929a25442ad54418cfe123ca20864d0af615fc2b9877b058650ac264872d1d6e09f412d825903e23fd484e538f864e4e3c5ef5443826e200c42d5441a01e50e433f86810cae123ca1e85e10de24dec0be943f84fa3adaa1ec3270f12149ca1d8f9b0ab625447c2861b0a023d72a1dca09141a156aa1cc657091e19442198327286a239c79a94378c362ccaa1acc4126a22cf2807c28d0dd2403aa19c41b076e1062a18c0c701c9123e247902ea85f1cac887542d88664f8c959836e91d30a2c010448f891e1e244748647284923a628888e8a84b080c28880c31ef208f4156814691d319fc34087890a4e3e14a14448f8cfe5094137825b091e192c118857b0afa15cc16184330216149c991814f071244841e7448f8cae123c10188e9285a06042ba913f047950b633f86810f1250a2474d42504b609bc21988e8a8571bc43b954299ef23e6c146855a891f0c9c24748e98a4e4c8c0a787891ef20a2c14683891f363df433f8681040650a42a18181047a050489780bd016e0b0c1e792bb11d150a6832855b02520d4424683caa84b19fc340865704061e24a12864b0af606041618141046d509e3c487b709fe111c1be84810795509610183270472056c0c08f79051a156c247ca0d11ce27aa238c7eb1bfe4b4c238848f265a40bc5b28b230cf219d49348bf9085a26cc3c494070c7217741b184172276505aa03c789280d508e43b9238a83f1b543f7c4bf0ead194e43a87ee891f37fc3f592d308e2123ca05932d0ca6507c81754218a22051aa0fc6390c5a1e2433c94078a4e4c8c361c5111f363e142ad828d0d864e76190941b09fd194e996941f064e194ca03834310aa20847ad931b2739507605381468ca7507c34c85ff0ca615f4a0e93d305e64fc2a0ed3230e565072a0fc69b205d5076394876727c550664008138a7271cf49c9541584120082a07c1a101b209aa959d3e3000a00ec7e883d2a27b1f4442d4e0b84ce3e0413448d3851244f2247cdff0fd64b4c2388e0b265a5054216827705e6078c17c85eb2832144495987891f36149c3dd88d3281e0c84a0d8419091e02e4107541b87c20f8c107540f863645e4a0748d38b5a1cec26683d2891f151c2a787bb11a61d24240848f07a55066a0a842d0a224acc13b85eb0f1219d433c9411282f3e6ca078320a82b09dc17982f927e13dfe062874b1efe053aa06c20904d944f63c4873d0e6e430e7cd913d0641382e6ff87eb25a611c4861940d1c15504e1909411a276083c0518418a81f0aac153828d26f6156aa06c2f305f217ac35b842d27e14e765c18b3f188607e49ce4e0b9c1640ba9fac03f22bd4f0e03d93a49c174fd432b8301064e4fe419d88551042214c4208fcb20524c8c380872b2786382c063909d021e501416982d5062e0644580939d16ed50160688b58a7f30cc4a024e0b9c160cea9fac2f527a54fc68f7935106864fb462151ef864e2cfc9f78b16a18737fc3f5932d25a53eb603490c29f0301a48644edb8686382e42c87f11b0301ec0724c77955e4d4457244719db611c4a05902f135e26cc31d862f26223eb2238cedb08e240bc35186a11f022d940688275159e1e249f8932322ea0bd43b3910917864fac0c88e0a88e33b6c81789af136611c484e8789278a081433c8675264647bc17190d902ea08fc0a080bd27324aec84844718f124f141028f8101b601a45b2932308e21adc2ee85eb27f22b3c9f48bc288e326cc4d786751f0247bc3c493c5040a036c034805f0efe10b434f8bf90a1a11c4426c17503dd11c65fc83d9159e4c8c3c493c5040a036c035805f02920c0403d902b27ea31dc6cf8d811806) (q (ReplayFast.packedGroup 6 0x36c2a75c5e723b22d648e38b7f099253ac38094aca9d748dc3bb54e9a7f20c9ca73c33b10aa3d6c4298f5923b2538698d8b82a9b74fe4193833b10a63d641c094d5a3b22aca1c0c2970812023c9fc8327067621643f894d529ca0c04a6d807b29c201ec29387b90f6e19e43b287670e5636946d183812786367c1c98b6ea9cb023c6cd94e380f601f456d54d5852e102404793f9064e0cec42c87f129aa536c03d94df29c34e945c354df8f12524481791751b321a84a6ecd91037e3752a6dcab315b601f49d254d981a2093aa6ac2970812023ca6a94d780f636c2a6acadb00fa36c2a5dc28928aa3df43c594baa9a7080c0ba82f3033e08e47d7869903d9534608c871d05a9533e01b82baa99b532409454cb8a4e098aa64c28b01de0aeaa43d48717c5531e6ff807d186153161938794a9871cfc3dd54c18dde4d22a5fc63f264152f66f580dd1c2d493e386924ea9770a247be878d270952e605b8f8a9bbf112c6ef54b780ea07d2a5ac1a304cd509ea13821aa967169c3a65383a7060aeaa58c0dd1b6152be0ba8275047d52b629087aca9571a0433f9428a953187462254a7814e02c40a3851118895226415902f0cae5222a52c6f102fa0b0aa51c641047d4c46817867526215286941832510424b92a4fc0b1018e038aa4ec5bb0eb5526e38087baa9333e1480b53a398ca318462e8aef0b7a0d0c9d18858a92f05ec15d549582f60b0aa49c68104ce16bc3da48db8a4e3e142ad8cb70d0209b2131c8db04c61ed2a48c5272402236c3da420184021974126548f8f121e1c632548d8c7a1e7aa45cb41289e52265c28b4103f24e6aa43caef03222e12a42cf5117bd476629091d8a907067c17554818bda1dea999c31b266551fe8c3947d89da13e420d547b82c223a2a3cc2030cfa4c5470585af1f5d51c6575924515c951b67a88aeaa41f13ac907545fa862053aa2ec78d040e0c82a2ac1810de20af2164c51128cd09261648248a84344f407253d784ea05d49eb541381865082a08c7012645501e0c086f10585209e3e88826a7e717a413b53eb8d5e1ad4320842ea7af0aec161931f0d964f5a89fc8411056064489f53b78bd209d40ba81ec84870c5c12182d0a52f0a2c7bc51ff8bc21bc43bb4f958c8e10ca65bc0d91f291fae20484710fd637fc8ff8cb7265a2c8c5b2926917f210b41448789252e19d433c85110642504431c9406a52f2c8c5b2926917f210b49ac8289135e26cc3c487b50e7a1cdc96485110642506ca384cb7881237fc3f5847123fe4cb465b51bd8daa12fc8de4851a4862144247521d82164a5a65bcb2316ca49a45fc842d17860cd40fc832d0efe1e240688511243a40bc32b8675049a20b465b8e0d0fc21a7413f9412a43b2c8c5b2852717860524068921d066a07e4196877f205e195c131824d105a4edc67f8e491d120b1c3f053b78cf219d42f58b65164649a45fc842d0d3a501c9f9937b0b0207c420b8085218948765b28bc3159e09dc0c88e0d24ca3a228ffd1ff28be2d9406882890f120c849b2820726b2303c4d789b3205e4c8c39f921d2726300c2ee8181096a08fc26693eb1c3547fe8ff93b70a4e17ac13a9454a76f2f0c5b280d10a4e2b3c0c8807b205e098c7048e891b2a1a749db805f02fe0222a13c1630575500e03480daa4b710b432086aca29b4c6c576513fa3d60c5c1234f7f885a45323d9c60d24b5124e05e8020881337fc3f5847108121ecca36913f205e500c95185270f1219d47bf8321041e003c00b809f0146053c09484ff09264c8a951c51127e13dfe146852704c619e433a94030f124c8c7bf92a31d6e1a7435193f106c6105a951cf9b288a1b0c2ad935113d53dfe145828d1f3605147c2855b0bba4fcc75b827703e2021c04292a31efd500e3c4902f0cea500c00b828b2319500e293902f04c6403c2f387891f36500c378877b27e63adc13b869d03e20efc2c353f382fa09dc75b513fa27e4fcc81786790f120c849b28207040a3e6c293932328ee22cc35e945d0a8618ec2ee8181047e0aec35181090286042c20b802107ce509aa3bc2bd044a3adaa2ec6f528b94d961149364a7e740bc33c8675051a0c6c3c48f9b26461d24a3b947520ca156c00d93f301b6387aa3bc31b0cf219d414687891f36149c0a280bd016e4a247c292bb0902156c90d909d0bba060411c93eb8d464faa89fc7891f36149c807902f0cea19e489f945d0de24c4400f9402a27f403c3c48f9b06360a2ca0186f1030244fca3a5403a6461cac81786790cea149c83294030252053aa3ac63b030208f2a01d02f0cf219d4988906528054a260a280c3251151ce03681b4a8db51b481754718832104c0a0836328df1bd415f546da8da149c33c867526b20a243c48f9b0642083c00d809f029e049426693232726177475b82770d4605f49f18581287151b629386790cea0a2419387891f364c8c39b945d0d9622cc9bb873f0f123e6c29386790cea4d643ca85011f0a4e4c2ee8eb7099a1a8c9f1546b8212042c01054698dea0b0aa31c6cb0ead47fe138867d0f6a149c3c482031ef23ebc7cd91ff051a16bc8cc8f8b263e486c0a28f84a8c3008408581830575517e144945b8f123de29ebc60d0f251ece204932d1bfd123e2868625273d102623887eb1bfe123c204902f26465184a2987891d6e517c3d985a728c6) (ReplayFast.packedGroup 6 0x22e42e2924501ce039401680950169325e3a78e7503760e2c2f68c9703e23be446c85651dd23fcc0b65379864e0ccc9b2c34110aa3d6c99bcf5127a1325e1c58eb703760c9c199834110aa3d6c0f381d31df23a5c2b2859102da3fc445c931b0b91276e085906684c74cdc131828905e64de48f64381821e4272131d3f9064e0cec42a8f5b266e0a5c20482631d6e0be41c04263a7f20c9c19d88551eb64cdc14b840904c60be40f281e303a2515c0d98327067621547ad8857100221643f88853052e10243bf95091baa326464b8d9929f651e40fb884b058e536c4ebc4bd0271098e9fc81b3064e0cec42b880110aa3d6c99b8175052e10249b2950b28ee01d4a63807d0f1230ac4eb89db248a149c60f82630642030c0f8828d1ee2178c2eb86350ab551de0ba9476aa1748dca1c5477a46e36c416181e701fa51dc3bd550997be2f3c9228bd72662504aa69c0fd28ef129409d5365a7f20c9c19d88551eb60a5c204936528af01f4a6d536583664fe4193833b10aa3d6c99b8d2b10b21fc44298297081236c40f38ef929a653ec817932328f2169c7cd831b040e51dc9b2822728ae22cc922929528cd53ee62f8c630b7630c2a3cc84126461c04190827f28f1534e5ef8bcf0b762f82a3cc2d326a7043ca18909ca66f06cc1a18857100221547ad82970812023c13d8327266a01ec6d35335a8e22b6ca09807d266303f4a7d48d7836609ec1a188551eb60c9c29c938d266114e6a0980c3056608da0d9c1b3040609c429c8a1714363f8c46b817504724c2631793369fc718ec9a948d78a722bbc7f18333036609c4101834310a621647ac87f100f614843d7865711ad3f8e29c8a1b142e06cc138820318ca3f8c7c580bd26693f8e0d98539291e3df4138947918c914e60d9827104060a5c193853902ea3e2c05e930905f217a481e840906663e340ba8fe2a61306cc10182710a7205d411c860d1f16030ca69832726120ccc19f885310aa3d647ad93eb8f2e135428687ad17ae1c346215309836609c429c94d304063e2c05e817526120cbc1938f8d1fc54c26138899513264cd45f24f7f864e0d0c42a8f5b1fc5203626493ea8a7306cc1388539101a3df417a8d02901b06cc29c83270686214c42a88591eb23d6c3f8881d101a0ccc7bf807b04e2080ca84816302fe4c240e28d9b031e022406c8264aa1309c4a5cc2031fc54c26101816305660a9c0e28f79031e13c463c8265028e036486f4fe3a71a08e27bfc27104062b048e38ae729724c2413482671c1601d403e80d90a7a173c56d84c91efe3f8c8c8836f29d702f411b54b98cae14843d7530984e2080c46bd43104d120360d98271265a0a5c20494c70c4f023c6d3453984e214dc68b8f7c8a6f0c0475b41b38d1e084414b81b3143653aca5c81bb02ea09d417c85e9276e07d4031874f1cd63ab42b2816d101620347f888c311ae22e42e285370a7216242c6858b0c4e1b947ec8eb51d623abc75987272611541e174810f024a04e42558c529f0712ac7c15505822204043de54d98ce25362a81c73329f3049417654eb836631845c283310d1e084414b834310a621647ac87f1297206ec0ba827529f23adc1798be30e1a1eaca82807d29d60764a8155059b4e075c749824501c953e613a8c6529f20bcc75b54f984ea05d4293826329ce53ae03a807d03de17ac61754e7a74a2e12a5cc1b315de01ec5c2834327af21643f893a483670c9c0d9817504ea53ac19994e705f217a49db81f500c63e340ae827529f24f5c7ec810b0212152c01090672971539ea758333064e3e34a758333036609d40ba81bb064e1a3c108829729f2539c19f838b0bd6214c7ac95039ce63b642b2816d1fe222e42e3858d0b161eaaa75c1b304ea05d414b840929d60be42f493b703ea018c0459501817a00dc7c594ff86360aeaa75c297081206cca7582f302ea0a2415d80fd064e53e447888f7100221748138b6f29fb01f4a7dc4bd027553e617994f7851248dc8f654f5818652baa75c2970812539e0d993f9064e0cfc42a8f5b04ea0e0297fd2ff02710e0626994db097a3b5a0d9c1b3070253aca7382f5064e0ccc1a088571002216440e88551eb60a2491b82bd057e058c07e807b038a04cc0c7810f05d1539ea7583270666539aa79c32729e30ccca6a54ef851236c46958eb70642089415d810b1fee448417454eb870206cc14b8409011e53ac17a94d6a9d70d0c14b8409070206cc144885910ae207440087cd29d62dbc5c1807b0b82131c0e387590272063c380810f05e153ae42c87f127860e02a6dd31b18590e060d9832715660cc41c094d5868225ae4298f5923b10e0649b893905122bc43c48321040e0e0417a86ff28aa19e4807855a87030c9c19d88551eb645320d9c32727f20cec429885510b2215c7ac8f5b0fe2207443888010702536c18094d500f625ac04791d916b22dbc0d984bd027604e407e82cd28261eac5bb835b0742108407241b3838e366446c81b30362370c29e8005071e0db46dd496b80f61d3c3478211052e0e2c8ec896712d62d6428587970f2a159c36785210f5a1ebc38d866b0a7653aca7487c9059a07240b98105026553ae0e381c50aca42aaa74c7170e3642ae3df90aaa9ab4fe419d88531eb25352a6dc38127f20c9c19d88551eb6214c7ac94db00f653a4a7594ed811e))) (q (ReplayFast.packedGroup 6 0x304c3338c0f0e1a3bf478085ab090d1b664d789b329961b64607902b1806133425a8ef69c870a2439682ea93b706cc4d789b302ea390c14486d905d21f9c15d8c0f023a049460184cd096a35744ed83209c8709d472187a3036630345b286670d123bf2721cf711c853f7e2d4849e9edf02f47b74e438366304c5b28c0f26461cac6018bc302ea046472181f11fbe17b4867c07d17d9390e0ba81bb04220a5c0f38e431c8f532472e4e439c8e06547214e5d80c204a2721d02f213a3974721805f0aca05b47f888b90b920e2c0458007219d3f7e0f885ed0ec62fb42598dd29ee306cc5b28bc304ea30343a78f710f461c343338f011dfa169c243c4870e893dc613a81b318264c8c81793c91ee206cc6098789264640bc9e48321051a05d403a81f10b4e1d3c4d789b30376084414b807d00f22fb474b8e7502d61794403855b0d16410c2ff8fdf27fe3ba27b8c1b3182640bc99185a704ea30344d789b302ea36c40f38ef90b762fb404280871ede43047b853378366304299ac035046d3fce7f98088a04701b481152f182fe08e49788236a6674a2c984c8870ffd44460309110a59f002409452158356099a902c26904ca16ac81ec06321913fce86f92ce9eff3f8c33b867b264a1e2ca144f6f828202dc47482ba89273e2c05b84929c2737a46d180dd1c251b6614491ed28aa1ba47b645399fc64c221c0c78b0ab509260fa81ed00c641c20d9c5390366092462e83810686214c7ac82f317c60cbc7b781b3070205d436c820304de4f3a36cc2491efe01e403b81b3070214e417c902f0cae4c8c380852718ba0d0c42b87cd1002214c420882b05e62f8c1978c6102ea286450a8b85097e4a343ab87590d961b642db8ff305a604dc13f80fd05813fce0878111029e031c100824d0a7607fc3e34f7f8a7209241c082f90686215c40088590fe2318407280c7213a043c25f81389edb51742ad936f034e0baa29cc3810366092450d8eb71a5614e41448f6d0642042c08490670fcf0484902453983661f9c1248c5d18c20d0c42b87cd10a63d6429c8b8506620e040ba8be3249e319499194cb0e023dfc03a81f10b6a12fc3ac4f7f868621643f882490a72539a3f3c249070205d450d8a171efe0a248f6945505761ba408581090fce01d403e8c2f0bda07c40d281a720ce156c3c683209eff06cc1248c5d0686214c7ac8539170a0cc41c081750fce01d403e8c2f0bda07c4a658f6fa3ea31923f3c74f03660d0c42c87f1070205d40dd8211052e3adc6d88e7503ce074c77c8e970aca16440b6880b1fe21f9c45c85c90716039c0728ef1012a00b421b83e9016917d607e9353026514e61c081750366080c1378237018610cc75443818366092429c838104f62bbc03d8c5d0bea31846d385bd011e3b6464bc3c71d9d17d613d8aef00f60bd4a439378870314e41248aef00f606cc62e838118c20c042de8f7d1ac632642fa83c71aa50e0612481b318ba0d0c4298f590a720bd45f1832f23ea092429c82f517c60cbc577834310ae200442c87f110a62104101807b1436285ca478c651ef24a5c1c0827f054e039c053934b046d235e16988410ff914e60d9824918ba2bbc03d834310a63d6429c94ef17c64e8c19791f48a73092457781b318ba0d0c4298f591ede286c50b94bb17c60cbc8fa82491436285ca5d8be3065e215c40088590fe2214c420807b291e31947bc929704fe0e04a0380e5018e427408782d30e0252ac3da438181fa042c0998cb7070109261248203064e235c1998f7f067e214c42a8f591eb6325c0ba826f05f20bcc11c85390c1a4faa64bc8d7064e3dfc0d98249192e0bd47a88333064e0cfc42c87f110aa3d6c4298f5904062bac5ef807b238e313c2928ff309e2345c64c903d028e4e3c1599214a07b02f489788bf029d3dfe46b833304920c9c7bf8f8d04de05d4a5c4f7f992e0c9c46b833303660d0442a8f5b10a63d641248d2b1efa3d44575923717be01ec77f91c71b62313c04784c90ef63bdc1e084511dcd325e19388d7066606cc9b248d78492080c46b817504de3dfa46bc8d7052e102412483270366023c1a1885510b2215c7ad87f11002325c81e9245266a01ec9998c471932030c9ee5333a48a1e247bc82a928264eac9ed860d281140f61a188590fe221547ad832715d6317c03d87891fe73de41549413188214343cb860d2759325e46b81b30686215c40088551eb60a5c204808f04920c9c1808f7d29b64cd403f8c9891af0a5c2048249040606cc46b817504de08e47c580c3017a40f42b9864b0f1a15442a985ff26663de246bd37703660a5c204808f064e0d0c42b880129ae4cd2131c07b28e1092619381b304c60ccc1a088551eb6325c12482f9266d0b1e1ac845c8493325c193826303660ccc1a08857100221547ad885310561dfc13d8ff305ea515c163807b11ae2acc56081f70cce0922163d457248a344c3bf8da727c23a4ca3b94130a7203f487281f70266017c4258e17058e5012a3bd47116ee06445eb545795d62e045ef93d180f606449bccda727c23a4a7f9c26303664de264bc32704c606cc199834110aa3d6c7b794f70366098c7b78175064e0ccc1a088590fe221547ad88531eb2084414b8e7526f21d3c64b8ff300fa47645b74ff39d6e06ec6d881e703a63be474b85650b2205b44058ff10fce) (q (ReplayFast.packedGroup 6 0x26bc4d9933701b23dfc8cc8c0d0bf21e24a4992d329564a5c9e28fe717da10d40c085730afa32dc11b803503de4a4c2df8ace8bf326cc4d78faf1efe080c132865718261a0c7ca85a70bf20cdc65b8bc3051604741784dc9836601fc1388c0d04de2b3c73089b3266e397c3c492d300f62fb42df902f04b652ac84e8435202a371c2b98dc89cbf06cc03f826f1cc2304c72f865704b63a1c19b8bc305ea3df427b814f21b24f6a743c1b300fe09c4606826f159e080c29091f523c2240430687f100f6039c053932f0479397e1388c0d04de2b3c101826d0cca3a946b6814922ea3df472f8e8717860b340df8fa49cc301fc1018e6104ca3ebc0d989af1366036406b8f810f1252ac94b8181196e08e411b803d0af64f227c0c1b3136626bc03f8e611f5e3dfc10182650cae304c7d48f95066e2f0c14482eb0b4e3e027cac521018e26bc4d991d307b22fe4a09810b021232da730c1b3261a398403f825b036609c4606826f159e26cc9c587892956427403d8f95181e16f46d88ef11df24e061e3808e9f2b09c43c4826f159e49fca0381411fea4e047ca8e2ca71706cc5e18c13066e01fc1388657181a34ac29091e11de21834a128432a61b06cc03f8271181a40bc60992f18cca3bf28ccc78d0bfe4f1229cc20302ea14e411c507197c21c2c5ed4f819efa1e2c3c6855a9c5b01ec6d44e2984061e24a498f7d23323e04036909c8bf3151c29e92f0890f0e3c6de440f85120ba203fc1b3090e103c03f8b650bf20be41798c0f1786532c609870d1c5a41c4034814f0a4a03447145071a0e23b82716c1b91dc1368e2768146905f01f4263813880ff06cc5b2840f090e4cdc14b882f037638b4607930d08e2304c5f6807f0602023c263902b09a2368a986ce9303222f0c9ed8701181e0ce436a93989c5b06ec17a8bc300f6381c716482f83662d942078487266e0a5c56782f905e62f0c986882f08e2304c5f68f6f27fd20be6078175105e3034a028c0f00c2017c042814f17da149426380d109a23892986c1b3159e103c17c817516ca26bc4d98487266e0a5c249938b08e2304c5f68789264640bc03e83210b4e369c045930d006a504c160823f0d7a486c850538b959e0bcc5e182f9181e05d44178c0d271650160f785eb17da4ffe03e8da6a7172b3c1798bc305f2303c0ba81e927154e668ec88ff0f9a1fba986c03726194e2e10882971d263b6473981950aca05b47f888b90b8e0e2c987c4c72213134c76b4f6f80c24e2a747c1412731124e18d828b092538266d3805f1c2d381e03d81911c12017c0688e069d1b369c719812b1c9938b60c88e0921ca023c0448e2d00763a2c2298e8f078a3a32704c1911b25380e097812d1afd35e6a5e8da6881f121c0d989b3135e103c70481751af20a240d282bb02163dba6bcc1b316ca2f0c19a8487081e38240ba818f2996380c60981f50b4a3f64034806d029e1494601871d1af138a63a38e289c1344241448b65031e3824034806d213a0bb46098701067235e2704c289135e26cc0da85af1c120bb2884cb6524ca4c3a207c1b3081e2f0c730c28905d226bc4d98e60881f06cc5b28487081e05d40f58e03a21206cc4d789b31ede017c042806500c2053c5f68525180603441b981191c053dbe0ba8f6e881f06cc5b28487081e2b3a987c0d11c193dbe7b78f8b06364c3a9f5c07b1b354f7e2d087baa7930b0c15f817f11d14eb618d8236a21305d4a8044878366121c9d681d10bf344245b285f92646304a2fcc18f067217e29d6c48703664eb41798b6504f62b3c03d93c927be1a848178c130ce237629efd32f03660bcc567807b27bb53746cc53c9a75a121c0d982f505e609ec99b8297011e1fac9e493db981e0a241788125180612d438584cd1e8d4f265b2833905121c0417193dd029e13dc28a80d1064207dc7b053ada7924eb40d9848727be01ec5b28bc3032209eca6f93db18254f7e9e493ad036601ec5b28bc303220cd413d9337052e023c3f594d90fa320c43e893a4a65f45d411782b3265d4f7602f9113117d4f6e19a85f8a793121c99b81b3052e09d40f281e305f22d945e18c0d181e20bc2388bed00fa16ec6ea482f866a199c92788fd12023d6c41791cf06124e6a9d6c1b3159d4eae19084fd01494e8e2d7806903694e3e2d08744a6f3195ca4d5365888e13fa9a9c33923e54d2e03d8c98a403535c5605115855a0c827b8d0c120dd3d7e6d88e5100fa04640978adb15ce132477b4d798ce23dc22fcd4d91ebe4762243c1b3090e2b3c5b289af136601ec2fc911505125174900934b05da16bc0da8069213a304c346867101a235e29a5c2891cc148067fb817f299d44565b2920129224f846d68671182517e60d989af136617e414482e91cc30484704c11d0db2419c0108321016e13f40a480a48db305fc08582ba8bf306cc2438b65159e01ec5e185f90db2276e02f91148db32b3c5e1819101a238222fcc1911b29121e4ed81d303aa06cc13a8c0d16ca26cc0ba81bb0db2304c3338487051206940d382bb28ba1a146b693df0641121e6068b651826199c4d889ad04220a5c5e188d9090e4d2c3bc85f900fa2fb42648c030e3a0464730806d299917e66ea8dd91b22370c6ee85650b561a142c7871702da17e4966534b96ca0ce40c787011ee31eac480882f29b1121e5e18c0d16ca) (ReplayFast.packedGroup 6 0x4a8c0ca4d93889e532c03f86c305f209dc8af8b41170a2bbca438be300f6381c6c990e521be529c6f1515f80fe1b0c17c8277089e1e8c14b8471011e538c6d3444f889e4f4414b94df089e4f447b293d100fe457a9e8cb8716ca2e0c5ac920b8686214c7ac91cc889f113c03f86c305f2482c9e88f6515e14f46227807f0d860be490593d11eca2f92a6ed0e521be051a9e8c07f0d860be4227827727a1482e13b8b1727a22aba227cb8716ca2d641a188531eb2471c5bf86c316ca2e1403f834310aa3d6c580935116ee0be4559807b065a09dc6d3808f09923b5c905844f0f2e183481494dc8bef1af42fb86f4a9f3303c25a8c02a38b1c4c8e254f7981e2fe425f80b11bd1525e0859496a9df2d0c4b58b228fdf1b2c3f74e878d963a1a84bc607212d53964008136a7db01fc59f93ed16454e469c89026a9171b2c07e928aa89f27a44f58020a84b3e1428889eaa7834e748ce82baa737033c06e87c5022204ca9bacb6516463d94609508586b2118a7afd243210a52f2361cf5f0f121b0c7d2c513250a40bc7cd85ff1f011b0e03f94531f4a3d7c3c487a300fe0a5c293902f2646195c33a867926ea5094a65944f08124e6c28886c32782177c0be81f11ede487404553c184ee53920cacb6f032a01f442c88570fe2200407280e7018e029c84e93c1028d513e9fc948aa73710249cd5425a05e19e433a87891f364c8c293828920561cdc190820f002e006c05184470ab613fc0a1939d8576160c15f539ba73a07e41988657289e4e6a9cecb7716de123c058807d10f61fd4073537580fe0a5c5a08b01064e10241988b2f00fa50b283bc0b10c4a0d6c83b80e69f4b3d7c03f8fa5205e4c8c2d3827916464304608937518193e96608807f16460cb45b281f90efe3d7c3c487a3052e1fac068926917f21444293902f2646433c32b93a50fda20ac126824b06260cd40c794251786103c9ce902b023a1cdc2234f5f80fe3d7c942860d1f4a304c5c38b4306624cf442a8821250602c4623948d28a53e9603f94531ebe53bc9a486eb0dde1b2c942807f1f4a25ae199896b0685209641282209f4b0ccc4b4896d16022e0c957933d267e12fc42b8eb71dee2dfc3e682770d3a1a9c269837b0eae3e940d387010b6503de0a580f6a9df01fca29807f16ca2c8c0fc948d29cf509c5fc54df98ca304ca638331064e50b69eb833aa7e701bc0944f5fa7e60a5c7af8c13066201fc8af94c7274a1fc4a16542786720344338852107b249729f9c07f1ebe3d948af53bb814e0504a13515f96462d04a798b429ebf2e145c394df16ca01fc5808325292221547ad94e11ebe4eec5c04f5f96ca01fc580935116ee1444192949110b21fc442a8f5b10a63d641998f5f014e051c085850b0f2e183410c85210f5a1ebc38086570ee64fcc2f486ab22be39ca7afcdf30282539c15f80c702920a2406f8b5900ea01ec03e91c71ebe2dbc5bf84c92901539e4b68969028202fc05c82bf05122d648e38b7f0a4a4aec0a754df80fe1b2c905cb65170a2c045c383252922142c90553c982fa52942f180fd279153765c293751701536e32b86b4a9a30af42bf9448a99f14847b054cd865a473aa5ec0b10c4a087aa5cc07b15dd52aea0d8320a937143c31e87a0a78b4f143cb54998c36232c3495493824a103aa48c333068106569fc833a832706540c99220a8f301ec09d547780be0222a38c525029d515e03d8132a8531cb4176542584fe0a2442583351785502628e8fcb111e501621384e308f54fce35993f30d5949ce19c80d124e54ffe14494f8a7bf200409a53c983e201d409a53c589aa1eba9d9c525024a053a9ccc5ad0e894e2e19a833917c94cde2d78744a66b19e43da532f821e04da986cc5b25e312fc09d4e458cd21a4a342c37b093d01fe03f8e450d09477e3f880e68d0b01fc8ef86851d6d493e2938f84a3f3167c9ef51df80fe466631f9284a2eb03440714fa59f4a2e0a86cc20304de08e2737c3390cce477a731c5b503e1362e6c58e6f23f236926c5cd8b0382070c73150758296048408e93b29fe714848e94fa59d0e2d627cac1ad04d906be9568021035e04842074e87970e12fc7434f818f0e4c8c81785270b4e52627bfc0dd1b353a1e38687569cc30cd49274e458f0e144c9a49285056e0aac83a81469c530adc0a34d8b9b1606fc6c94e0382fe53aa6e4c54b0aa21a0a406c17f26691a1698b87870a264d24942863304663ed415881468bf316ac34245bf8b4a17ba29cc6cb056e380c3ab44938e3a0464a688e4510921d8440182c101fa04ca0d9c4430e4a1ba4364407f836601fc2df85f90a7226cc4d787891c523de40d084928a7339842fc85bf036601fc101853905e606a47f98acf26963df229cce610bf216fc0d989af136601fc10185390b5646647bf86828a7306cc60981b300fe17e410182690b7e01a45e183371cc226bc4d98dc9181a14e48758e0b1f5a169418089af136614e4567820304d23fcc03d81491b0e300c406849e9b0f1c7408c8d869cc317e475b4dc980fe06cc3328f948bf316fc03f8259205e01fc2fc85bf04ae372416f8f7d1cbf13dc0a74dc980fe09c40d98c130bf230345e183370cca3a1a2fcc5bf00fe095c12c826f0bf2427417387b48bf306cc03f85bf04e2304c606825925e116fe03f82031b9209947d78e610366))))) (q (q (q (ReplayFast.packedGroup 6 0xc8404781f71bfe2f6c64b8d93982231841a1933f10b2314c3f881250f65325e1798da7011e0bd40ca88e123de2b3c6078d93192e30328f7c2f305ea0a24199834310a621547ac8f5b0a421eb438094671bc6448404481a905e1364e6d3808f17f210b47674bdb96462cfc1998343267e14844298b391eb24ecc09287ad04ba48aa313ceb7032a01fc31383011b2601d45ed8b4117c63044197832500fa4cf4617885510b2208446791ef0f12286c996902f18ba195c33f86811d9e1a4c34a84330c1a16d4a0b81f704be4a8c0f751ef80fe2d04608832f267a214c7ac8c61052e531c38694ac97b7065475b829717b61e8c9968471225f10d47674bdb9b263adc313830100fe0a5ca63912f064e0d0c199885310aa3d647ad8bdb00fa4d448f7946d278a3d44a53c52117be470c62d546d985a47345e753c58bd610b435b86b50c1a195c9e251ef988647345eb510980fe47ba6c9c62722123044630834310b2215c3f888011b26039a884c62728da369c3d18eb700fe0a5c238921d2212051428884a527e253dc591546d8c4e51b45f18c1118c2482c632546d852e3adc31383010376369c0eb81e11ce607a476c85651a2e01fca538bdb283a0d0c429885510b23d647ad87f128da536e6ff94faa8db4d441968f5128d9529e3138eb70602369c0f48ed903c239cc2b281d71a2e06ec03f868f17b650741a1935110a6215442c8f591eb61fc4a36949fa636318aa36c2c91d2616440aa81951f360ccca36899517ae14846f187af01be195c135546d866614848e187ad0f5e28442e287170cd63d52a0ec07f225f544c5edcb23162e2d0c59f832713270ccc290833f1e9a470a06fc0c7196e037c084941c8c4f01fc75b82f9052e189c5bf94b923160cb47088333267a214c9a88f59132601eca364993a9c601ec2f38ae50a4210b4a6d87ae8c4f01fc3138b4117c63044197933d10b2215c3f88801132617d62fa8bda93273adc03f862716822f8c608832f267a215c40088590fe22154410885310820c9463282f915de01fc5a08993021e515c07e8bdba94e039a4c9c2f915de01fc5a087b318a6046438e94571c960b4c07e8761062e09fc95182c08f6701fc5a08a1b142e06542929263029e527c62246279d6e0be414b87b30f4611c431347b380fe3adc17c81950f662f0c58b8993132a2f9419383332922214c6d393511eb244bc5eb8e4d1bc6498c0448bdb0a4201943d684751d891ece75b82f900fe065414b8d171b4e3e6c0478471225e393408c87b32a460cb43298f51141a313c9319434aa472c8c59e83271ea11ece04785e70f6544be17c808f0292052c0309121225e4bc4872800900720c6c0a3812905823b3c27684c90ec20ebc24c47b3866e023c03f81951c9a04643d9865326a23d244298f590a421eb43d78701059a195c74986b521d60f14216849f18711ece726811912a22c8ca888b39064e3d2432b926310aa1abc5998f5b0f65194e0ca89b3180614940a780c724c62fe4247865326f9498e292814f01b2035c6f19517004204249334c97992e498aa90c0fd028d547e7198ebf08a63b5a9d5c021196e08249d5551d8242488aa8dc57b0c9954660879470aa2f0a2c18e816107d2378ca128cb68307042c0c182c2aa2b21445fc550f8666543aa89c32d1786304c607870d237954465918b1716860cbc193950f8a4254367a787aeaa1754240858109196e4ad413581ad004154260af815d04cd54064288ae49d5f3abc73582191bc953be04281f2a9c30aec9ce8188a9bf15fc326543ba1720af40be943aa913068c13554878e3a1ec2a18c2890de21ba49c250b98f1a42e29fdc121023a00829f6d2f100da09929e8c6d515d94e2e0e79438a61f1e2c9fd52f184d209942d590c8a5bf4b7c0b8518ba97211c4a714e29813e462a708c07b159d2dfe03d8aae8d8701ec5604195832a1e1c7d286c291af235c09c46c3832a01fc3c386c316fe0a2471483209bcf368470880dd1bcd457e5a18b3f155e4cfc03d8b3901be3e0606393b29c53144c9429349227238a25bfcb7f22be07e47c0938b032a144c03f86c3250a4d2430686eb056e051c05394a1181e2f0c60992f10e1a09e46068ee10cce3e9c76e52f1a91a539c609515f96fe01fca774f81a98206525bfc19512d22dfc743c513250a3e042ff902e96ff01fc5808b65064a1b0c5c38333067621643f88e8705e60bd45598b8300f64cfc5bf943127653a1e361807f16022d941928b8706660cec42b87cd032a2d648af82f917063a1c9a4515f8d860654a608300889f143c3cf86311f010656361807f032a0bcc17a844f16822e146088aef18c20cc4192807b0676216442b87f11002457a227c07f0d86065417982f527a601fc361819505e609dc17a829726ea0d0c42a8f5b29c2113c9788da71eca531a978c2f3052e023c7b28470889f25ac5a14195889e065403f8b4118220c949fc833b2912214a951c1630566529c10d515f9b26034406f4d9380fe2d04a5380fd25e106563618d93089e1e8c03f829708e206549f681f9065a457c9fc833b10a620ac9a6521d9c0e042c01a8146a2bf01fc2278d930f461b0c14b8471032a4fb40fc90cf11c22fe46f18e0722be09e481786a31b99457e22787a30d860a5c2388d93181e4c3c5f64e079ede022a6f1c511243906565808b65065a) (q (ReplayFast.packedGroup 6 0x124c0a78653021e4aec62982f91436285c255902f2646096433f93c9219911c662e8b41188a194430e8efa82db304403f8b41064a2f8c197833b10ae200442c87f110a63d640b685f503a7317460881b79ea231920b6cbe31436285c0ca8273265a05b463285111bc6471c06f8c530ca64aec3d9416d95de01fc5a0934f188901863138195052e06dc030816d03a60c9c1a1885310aa3d647ad84710fd6531c36194848fd7378c1f487890a4e4c8c8178f9b284a124c12a8681213a194c98792bb0e911b0e31381b700c2074c0b6834310a63d6414b94c7064e3d448e68c5a88e30c9c03f82970ca250d49228b3317ae310c30d807d0f2e3bec60f84d5238611c20e9c07f02da01d40ca8b23136626bc8678c0d0c3621445fc941d0f12149c991902f25a6124c12a867f0d023bec84e930f0ab615cc47d416d832a0a5c13986c3279a38441a188531eb247343f594e280c306540db8627052e360c13980610f461e24991902f1f36096c12a8681213a4c3c3a4816d0686102442a843522123d6c9a882c9243a37320b6c19500fe26cc4eb8de31b7d01860db941d068621547ad806126362f82030c627032a06dc6c18273283a0d0c42a8f5b0376090403f829716fe01846e581d103ca078c0ed8d7b1b3237546c880570b2215940cc88151fe205b40b880ad006235d40a08d7e80c301fc3138195036e360c139941d068621547ad8b7f065e214c7ac82971b6234ac0e981e703ba3e6c74b8ef900c2361ca6d40619bc60fa40a4814b00c1361e72882cd295901863298061299250940104b7f864e19445bf943503c64914a1b8dd69b07189c0db8d83060201fc13e8db1011e47bc03f93f09b0701fc13e8195265a50720dbc627032a01fc14b81b704e6361c6c18bc300fa2f3c6e084089b07189c0db82f9032a09cc6c38d83064e0cbc1a088551eb648dc72b83e9052e41dca6384090f12149c93f9323205e3e6ca12867f219a132c2f1877aa0ef0c9c197834110aa3d6c03f8e571bc60fa44298f59032a471c03e8d2b1f36548c83b81490296194ca1292bb24ea313a83bce51025e3d4477b8c4f099230aa72bc32700fe4ef4a1a4d878c4e06dc6c38bc300fe2c5c9a88bd70a22065413982971b822f94204921d086a37326e0cbdf24ea2c5a6c3c6271b0e06da249c2530925361e6c18327065e0d0442a88571eb6200491b82f91b62079c0ee877b29a60b0a6c1c2f9032a26cc4d78d8318261e24807927f264640bc394825904b6095433f909d0642156c14585e302fa39740f84d83832a09cc606807f1646186c63bc33724592dfe32889d7064e50d4197834110aa3d6c92293871665275e5918c0d17f20cb4058924523be23ca249d517064106de0ca807f0c4e09f49968297036e2dfc3618e11298e0cb4a48832f10a621547ac8f5b092614843d786571b82538a4a7c37b07a5124e03d8c76836f065403f862704fa4cb40db8bc3162e2f94193834326a21484199885310aa216442b8bd71eb23d6c3f888010a221ebc32b8dc11b0e2f3a0dbc62700fe09f46c18195265a0a5c249832706860cbc429885510b2215c7ac8f5b0fe220044a7935113ae14440db8dff1b0e30c20dbc1951b96194c6f18511238e06dc087814b224204cc64c80fd1f3650940a392bb014e188c57341b78a421eb40db87ae9b97378c129814d2a2e22fc64c8320836f195c0a784f71b82023c6c48d7b059a10846cc81b71b8537062f3842d271a1ab24ebc195265a311c29091c70f5a30e43808dc1021e04e44eb84a50bce48dc3b84dc18a4a517a4a7c19500fe25444a69511168619bc3358521238e1eb459c8717129e2ccc2888de324c6037c6dfc6532575253e03f894b129e14343cb879501ce03942b380af012a033c44a87c502024e6a249c07f164626bc2498ace9b0f039c0539331028d124e83b819500fe09f499689b318262fe46f184930292448432992bb18061c746c38bed1fd212cc1b98dbf0ece37026c3c5e7085a372c1c4876707a5194e10480b9210d124e83b8bf91bc6065403f827d265a304c4d9865324c604646c3849304a6053445f951718e60c82249c14f09ee124a6c3c08f17da361c259837323ba1d9c6df44938232179c216930b1b0a04647fb84931cad4c2e34e82550cee19eca0b44938d5a09b4985831b1cf606fc24950778162123c3fac87b0fea188a4ebd39520ee0d0c9a88857183e20044eb539580fe2c8c5578b33064e0d0c286885510ae3d6c400879528ae115409c507797f241dc5f652a3818a051a6c1c19500fe189c13e932d052e4a8c6c18bc3162e4d446d88bd7011e47be2168ef09b070654996807f23de360c5678937127254041a18de31b62214c8908f5924c6471c57352a39bfe53b26c1c07f032a4cb48f78db11a56023c7cd85e71b060d0c429885510b2215c7ad881d10024a8c087912128ae04e401d84531dcd4a8e7ac8d29066e0cb43bf8e510a421eb438082cd05961dcc0e2884b0d9648ae10a87929b0721445fc8de32242360a8f7cb2316860cbc1a18db10a42214c0478f590bce471c3d68b390e024bda6f0c0a72a41360e03f86530232360c0478de1085a393a6f0cbf9211202c46f04c9780f62baa313ceb70c4e0bcc17a8c9729724f349ca8e10992f01fc75b862705e60bd49e98eb70c4e01fc17982f5032a0a2414b8d171b4e) (ReplayFast.packedGroup 6 0x3e1414490b91f361bcc95688d30d021ed2030c0610f0e06547cd93491d0e1bbc0d7807f05120bcc3f39343033e049408e9497029217d203fc07f032a01840d786c30f0e3e6c74393490dde4a1430685130de61ecc0dd8241052e0d0c42a885910ae208446788010fea378c23881b7028e03f415b82b102124adc75b8df306423fac28a8e7504aa02b474b8e1f1dfa165c02b819901ba205498686971fe215940b841b787d2183414b80a70282102c208821f0fde07dc19082ab1c6e06dc7738031071615c496f44718dde1e3c238883e8feb193c21990b905563bc23d9cb231366304c60686650a4247843498311060a0cdc4668bc310420a2417987e726860474a4b93bb27551b0e9a486f30dd64a14139948d0d86006c006895113d603140588dea8d8709cc3c38f9b0a264abc99281a30ba6542c135814721321d2c0bd81ee835f01849a486f30dd61bbc942860d0f0e3e6c743851300fe1ecc8d481f7035e09f436183431d6e215442c82b710421fc40a380a722be1fbe19282208d87304c6078acf181a16f43328ed9226e3b720d7c0610f0e4d2437986eb0dde1ecc8d481f700fe4a143068f9b1d0e144c0d782b7028e029c36187ef16862bc41928221104e188a3f7c07f00c24a1430693490dde144c0d782b7028e029c36187870de6065437587b3235207dc144833317b64cf41928824835f0654030878726921bcc37586ef0f6646a41048289217201fc7cd8e870a260b2436181470216042428a81af2766288c509933f13fd1ece03093490dde01fc180943f00c24d2437787871f363a1c36187b3144626549058a128f6701fc0ca806126921bbc18086c3291a1bcc37587871f363a1c9428513255e4c943d981472a161aa43f787f5241637cc58b80b117ad1fd65a187eb188d1fbe59f8c430fd702c46f647b380c21e1c7cd9349250a01fc37783010d865234743908924021ecc75b86a924161faa3d9d3cd0f661aa46cd47eb9c5a2bc23d9d3cd1b511b0e030948d00fe4a143068b23159e2fe405885090fea48e2313c1491d1917d63d982ea8a730afc02182bc8a2b05347c28cb688e32d0c58b8b3f066e1c348fa91cb0fdd0b260a093c083a7003c00280c4836f134c06f8eea830737cca588e1e81bf12f425f8c2c80c3065403f862700c20a2406f818305e609f40db948f03a631920dbc0df00c2060c17a8d9283070654030828901be42e450d8a170c4e54740c187891fd60c8420782eb04120474a3093928307065403082892a3a037c60890b91436285c63283330306067c9a1949705d60524092811d27561ecc0a09431057d060e0ca80610512547406f8c1100fe2d041928a1b142e189ca5c833b10ae2004a838feb08e231ec872939c81bf065403082890c4e01fc0db82f304fa060c06f878903a7149c33e83210f6a094c171814e83070b7c36140df830601840db82f3032a189c03f88e10a721fac1a1885310aa21647ac8f5b0fe2037c0a4814b024a04740e9935113ae0b248a6946700f6378c3298089004232647c240df832a0a2403f82f10e0217d40e99351059214540a7825306424c3c6b8874327a2152ca33807b1bc6153406f45158a2a4864a4f45f585120b1412084652766094c12d83211ae233a46b68cfd27a201642cb819d102e1fec08d80eb00f617d466d47eb8fd60b8c47d47eb80fe2c8c196828905e21c043f5493989e6053a29cc18300c206dc29c82e3024a23ec49c89d7943e283c99f89fa927301fc0c18061036e14e409281d3065a1b2c0ca82f305c623ec1a188551eb61e5426a93510592215c40088531eb204740a58149021e238414b89392316318c6ff92fe92730ccc3d7865704da0c7c1048f850042378c621933f187123ee9ed8c128a7306dc15b86cb11c2060c03082f305120a5c178870111f60c9c1a1885310aa215c7ac8f5b0f9a1e5428084d5028e486486f918b18c614e46c448fb8e0201fc591832d0fd523860308183032a0a2403f80d902424ecc0a782f103a61454380832d0fd60d0c4298f59243246f463147eba37a303a0dbc19500c20a24a8e81830c4e06dc0cf9343292e0bac0a48125023a124c3d9c7b30aae15343a147b38f661d0c2aa9415261d1ece2a585a7281a00820e9cb23167e2d0c99f8b38836f189c030818300fe0654144951d0f6634ac7f58321081e07dc104814b024a047426681d31dee2384a7c94250686008442a8de31eb6519a0c1c06105ea0654144862700fe060c9a1827302960bd4144819f05d61c9c39890b9036e0af415f943b02b605f4a6f81430ab651147c2861b1ad106de17a828905d61c9c39890b92a361bc40db93872889060e0ca82f5051254743d98183001a24e404494d68f67002c7cd8937011201ec63d46c384ae397c7f54183832a0a2417a951d00fe42e4a18944903060afc0848141275517d68728c9889271e24879902e88e30a2485c81ab04a24c3c2ad41d3967e12fc77b41b7941a28249c2416d8c4a3102030c627032a01fc0308b4118220c940b694b904e631740e984710fd606da238c06118220654313816d297209cc62e807f16820c945f1832f0676216446787f110aa208462284710c3a4df405882210d26031c0fb865724d9074e030862702da0654a5c8273182201fc5a0832517c60cbc19d88571002286c50b82f908e2378c0e987890a4e))) (q (ReplayFast.packedGroup 6 0x19dc9a4928525865234376860d0c7e1cc40d38bf911322c8c83a877905de02c434e832916ca129408785b303f20dc424582211806207c28f843b111e11e233bc2f7061217a44d789b300c23db4139819f03e607b401c907504064bfc0bc82650cee035c97a50758bd20bdc139819f03e607b401c89af13664a040c6877b0afe1adc1e2903f1cde0c6c1478cb704c93db618492371822304c030907517f24b3c60882f70bd226bc4d98b9b1eda1834317863b26de1dcc8bd82910df93db62f486af0d6e477c17b85e906360a4411d8239017a02dc0bc8f6d034a53bc21751df85ee5174346854923bd4b3e5b29269164541d64d789b300c22e6c83a86410c5a18e444c855b05224b3a83ac51105ee17a44d789b30d6e1f440619367243a08fc18d831f040e41d40bc936f05d91f465b28b2303f21f42967c60d22f70bdca81917b180548de184827526e948ce083928a8fa310b486787d124e5478629e9236a363131c09d518ba75603928a7c6d70f2545263209366a2730f1487651378ce247a27d1c32b0f3139be17b93429bc331ec15148058af61bec2a78291100a0c82466c8370545201689c820f028e1fbe003914e86131fbc942860d269201846098de106122f0c4028c0f0e1a2334101826f2316398617e8f00919b30345b286671f463982402d2850c6626bc4d993490af6144c3c392db0ab6175c402820304de068c132826706424c148cd814701f205349444805981a304c5b2866713664a149a4857b0c6626bc28992db0ab62e6c5e18281262e41ac601872f100a39bc466837b0b5210d476648cd893e144c3c388cc9cdf1db426492ce919b047c091814923360c84833822d028e4c0c01b840b1bce1db41e88436900b4a149a485130f0e08cc1138147260a0c82184c7ef1bc24c5c5fc806117364a1430693490af61b2c2898787100a0c2410188cb86420a4437d4309981a01845cd8c1316ca397c33391e10d26135428f88cb119a39bc601882b106e029c9d98147018e03f412683092465201698b8bf90c6626bc4d992db05ee4dbc2ad85090bae069c3bc82ef094a043c0928c03020e4a2c4468805026a01d40f9823103e137863f78b23181a304c942860d26921b2c289806117360ca4332922d0d260c4418788cd104220dc1108de10545446625284c9219e04ea7d8c19f05ee4d2437392850a261e1c8a4879f226e049408e85d716fe111c3bc84cb0296052427f83ff04da194c1fd840325fa4fec0a38037079d226617b85d7034e07cc0f6803903190a6641087e1053208723f7c0611736303460887ef27b6080c1378899181e1b5c7d88bf90866186479a91b11e713ec619580c328264d9c11b80fd0c1a058c7d88792913330441958c0d1826199444c8bf90866186479b8f3511f33ea488c489984de080c4d789b30186504c44c9367046e03f431a816327e22f0c4ca828111f14fc617b936f1b0d4f6e6088b9b18262d9472f91d911fa4ade7ad9216a0ef1afc37e47ef982201845cd832b181a304c591861b0fde303c36b879311e6233c83b48d1a56e303a3f7cc11181a2c8c30d806117360cac60987ef0a4248b433282f706221f543499499119a3d644108f5b0f5223443c9870101ba1b2c3b98db127a7079c75b416d82da1864a1b416d82da2cf29e8c2030f120c8444c86c5036d0bae17b82eaa79b05e411f53c982f207b29e2c71309521d5a9e0c0a107cd4ef600b801101b54eee39687baa7630a0496f53ab80ea07ba9cdc4b528554e5636086f6a71b05dc65b53878d8e111414a538581fa0a7a998c29105d54c3614082a0a617080c0d1829324354bfe137819f1f5d4afe199950ca0d70cdc95f871d023241aa1c0d0b907020c82149c78b05260c8297ac2f725e93db617b8021051e3db297ad36f27f649f296fc6e10a16041c8eb48f991f20a7a969c32329214b3e21b8ea8a57f147ca4352b7a9f2300c93ac70b0ead37ae0a08dea91c30a04470526d86564912931c5ed1fdd48de29f868ca43b05dc060823ea40319c43328b80a3df036c0a74d838232360a8efc53d1ed947361a58dfea3530cbc1998be48fe71fcc1a14e6380ea058c731518b8d7a1d147d394b4a2db143c838515f9f5609b26c9c1ed1b2607ca8a4c2f7229145365cd8f511761452693e91378e621e7a884c6db18ed43ce35e8744a0ef199434950718c8641a637687a08f3f143c3cf879d0c62190c8a44fd5834e0bba7c7c5a30ab53dfe00280da9cbf0cc419c8c129caf1af495287449c17069c0f84dff80ba41a48d54de58bda07ca6eacdd5235d375e10a82a09bab0c6c9a14dcb865e4cf26e0c2611c5136fe35e86f70bbe160c0f64d9380724a026c3c19f225649f40a491ae9b070cdc38e906b238d35fe1518d7b827631ee401883c98ef041c1514bdb8af63f525bfc251225528266f586f91ce527fe30d925493f736c48728e36849f058c150424b849e0c4412549eba57e3e3a350c6a1205d275e29e86f6932b0cdc8fa48fb8cae382a470c33b1f0e0a82469c0090022022241fc23b0472209e01f916c904b47d459e47f58fea41c45f247f58fea318c3898c548feb1c3438e8c508fdf2f0c6098c7718191ece6f68da901ba3862361c33323e917d6192821c88e34bd4160440b9bca3dfc70641b78cfe4ec20d7c1d3259e03120cac5eb03e901fe3c385130a4e) (q (ReplayFast.packedGroup 6 0x20dc50581551a523adc1378b3d0f5640ec36f86d1053207f43e847ab8c42184c3cc88ae8b2f165c2cd87aa8fa3055487d81968f330a143688dd710951cc61408c768d770c8c352c2810bfb0cec7bd885489cf0c9c47344e5849e0ccc1a188531eb247d47ac84e1866647645c04381878a10da18cd3490dce1bb494285130f0e0bdc13c8231044e08cc31981471f360c84147810d001a00dc2ad85d71c150b4e1938796849f01841848c13049e0b4c1c083190a264d249428061173618fc59183290c5609cc5e18c0f0e1a0cdc4d789b305fa13846c985d30d4a405c77744e18d960a040c782d11ef6210a1c0cbc31826303c3868b9b05020cdc3c089b1135a2d9418c9349250a5234365860d0c7e2fe45918329016207e48cf822109c2139409e813f103e208c35d8f59108220e43d882d105420a8c336803102d2064a18ccbc31826303c3868b9b18221b5c17e8f011dfe43cc35e89d685a701841848b9b049e2f0c14082d326924a14a4686cb0c1a18fc5fc8b230a12041c19480b10546508c41d42d38612093c39885e900c22e6c5e1828118260cdc4d789b318220cac18c84e70cae41ac6018de105a618341c08bf90a1a1f4443f8b228703183419589af136617f43b886cb0a161e62169c06117360a0432b906b1806378433d8273065617a419b89af13660b4c5fc87d11646080c86c8179264a1c943b886c107011f461ec85210c4a123c0588873250e3d6436587b10e021dc2169c6b7085a433c169935b16450b4e5f6806117360a0432b906b180609044d889ad0a4a0b4c38087710d96041c25e8d7e85a7148419b87b111fe240442287f10f9e0b4c168810f0222053c063842701c210a41ef80ad1bfd139e13980611736304419585e917860a044d789b30d5e1834273864117f214343e88de110ff20b43b886cb0f331e644788107237d1f46101806117360a0419b8c030e3a0464169884310ea48e40538237039a3eba273c5e904e61ad4357860d00c22e6c608832b05022c8c2738c031bc21f445fc83d9016236fa3e8c5e904e61ad435789af136614441fd85fd0ee218e429290768bfb1c946c344e780c22e6c14083370e3a0464169884310ea123c5fc842d17da433c468431980c20c245cd8c11049e1cc42f48bc3050226c44d68c1316ca17f432b906b1806378427387d106320844320887f17f10c662ff865716ca01845cd8c1106562f0c1408c13066e1e0459181f90d1a034439785a9063232d40a4849e8fa30c240308b9b049e2f0c1408731182617f432b906b180637845b285e9135e26cc4d889ad0d6e1f44108887f191e2fe243fc52101a20cac14083370a1a44dc43f87cf106e3d6c48087b10e021c6c38b87710d960a841518fa30206184430f92cd2081323e9b3921d040a081c95d868d0e5e3f7a46bc72508861262273c06117362f0c1408c111826195c5b2832b066e1e0413a8b2303f20344290831909ce49722fecb650bd201845cd8281135e26cc2fe86af0d6a18343e8864117f2143406886710a4244dc835887f18063d6c6f0882d1f461b2c3b8482d8e4a1cbc90d45fd96ca01845cd832b0bd21d3c4d889ad0d1e09d40f181db16461f44356860d03f20a0419b878101a219c429092730632323c6758d611ec220b4273807d02d217f4a7447d196ca2c8c0fc87d129cd1cc62f489af13660184398827311ae4d2494292c30c7e068c6c948d780c22e6c608832b0bd22f0c1408c13066e235c32b906b180614846f087790ef61c0436587b111fa3dee41b8c769bc301845cd832b0dc2041c6f0911891af1cc413985e9135e26cc35788d704e63f5c7d7930b271a4ce246bcc13178617a46088061173609cc35786b511ae2fe43068b2301622fe419583d91b7f1b8494348d78c1a01845cd8281135e26cc2168bed219e234460188d70ef240946c3c72f2591235e0308b9b0dc2142c0838fa31ef64462468c3370e3a046425988d68e63304c5b2907500c230445e193b1173519de22280fb063a13fa263c5ad20a1093e18480610cee1cc412792850c7e2c8ca468bf90162067c26392850c6e18ac2898c0f135e26cc5cd867b0d364c9480b829105e2049425f8107099a38e40a08df6898f4a1431b862b291a4d24289929101ae0f9c0a686bf0df5093e18486771b0e1cc460980611736303c60886d7033e093c2ef85eb03d22fb48678ddb098e1bdc9ca8dd30d7a440c09282f0849f067c13980611736303c36b832b1b7e0c3c127860d207623c447988390f9a1fc415088d12766031c139819f02c6462a127c273033e36fc1878521181e1b5c19586af0d6e195c33d917b085a2fe4286885110be2c8c47890d91072093a8bdcc0f17da131c8bd87010e16300c09293b3070a4ae28bdc75723961ea26dfc521181e1b5c1958dbf0c1a40ec47588f11eb21f343d787ad11a2195c380812520f741ec1334dbf8a421abc32b87af11fa23fc4808f5b0f9a1f3c3ca88d109b24ecc06384269b0f1cc40cf8273135e26cc0308d870a264d24942948d0c7e18ac6c985d321e2405c93b4d878e62303c0308b9b18221b5c0cf82731dfe36fc6c3473198262d943989075a50a523431f8bf916463db60fc94268e632d9472f8c1300c22d945cd8c0f18221b5c19580d10ce214848ec88fd1eb61e5426c91d28cef0c244d789b300c22e6c60985e905ee) (ReplayFast.packedGroup 6 0x3949458133018e546462a429b80c22edc60983231cbe50b214cc06104262edc6478c12849f084c08d8af100c22edc5a1816504fa0a645db8af11686059462f89ff18c9084e03082131762093c942860d245e2e6a127c06104262ed44218b9a842f10cc77842138426046c1278787262e144c9a49285042e0904101832108663b3c1198147260a0a6c6e68e110612325a14dc29b1de10b6e0e08e9285b30bec75b426386063ada127c11b0426085c12782d91c2252e41998323068221547ad826285b3080c12080610866354c6e683211de20bec14dc2c5011e0e2c16d82d905ba396474e8f3b00b2166c0ce881910da22a478f806507660eac8728f311e1e114c71d424f849e046c14d8e1106130c8c7a8429b8426504c07e82170406046c030829b05f634ac6d889fb0642004406c806322be0a5214dc0610236084c10b941301860fa41018241049e084416281fd19320c847cd828f052204347fd800d0046010c6dd823d1b220d24323863502a615c437e855b1bb616240d58d991b620b6c16e8d891bba016435c819d102a218c7f888af22fa410432c838b27ba220c6ec42178236085a127cc0d1202317210bc27b0f3d084e030824f04262c34192914c8427046c127827d00c20c8c1098f51042e0a6673991b92691085e57581651679084e1918333068221547ad88531eb209f43c0806111ce2094689821315de05947399255141246e40c282171dbe38cc14d87e084273d6c689861b24aa1e4c14e82991c66084c6f5424f80c22e6c08d8061159e09f46068b2302ca4954306861b250a30420fed0e5006e0044086411b80c206ec18c811b1446287c0fe824f04de3adc1378d1704060c8417e828f235e32dc0bb93ce849f046c5c381bb06120c64030811b18be0d0c42c88cf10aa3d6c4298fcb049e3194942860d1c89093e5db8c6310be136426a8669274107f60dd83190612018408d8bb718be318c191834310aa3d6c5a1824f18ca4d24365928503fa20dc3988061176e317c191834310aa3d6c5a1824f18ca1b2c306882109c2144c42c88cf0fe220dc50e8a21033e1a5c34985b90b6e195c32d8381014e02b40a380fd0b2e0a0c142853b0f8e033c03b80e48703088407181f71f2d093e30d914e83fb046c5a181bb06120c640308bb718be0d0c42a832318c62e1c13c81f91cbe345c6898d150fc20a045f2838118ca144c9a488052509046e0dd824f063201840fe811b09ca09bc3cc87fb85fa3ada3ccc20304de4c5c942860d06664bfc8d78657018e1e641a18859119e1a4a3ccc65723b631022cbc3230545046e127833303fa4a14306922d023513860fd80a90441046e12783190686215441b88531eb207f494293490af61b2c3c3833300c22ec462d832323e6313c270879f04823adc17e82c5033e04947498e4d0b2e065c02c88170ff6046c14180eb0545138613c834310a63d64a5383330686214c7ac8c5b23e6313c03093b304a6232a0fec24f063207f427089d70f311eae4298f590d851e7e34492011db91e6619980611762317462d832329221b5c42988551eb23d6c42f879309aa143430687af27b23e6490044e186660d0c4298f5923ea0d0c4298f5904de13820fec24f06320d0c4298f5903fa1b0c689834310aa3d6c41b88531eb2018458783330f022ec45058c5d18b62cf442f8f7509aa184c3108799238648643d78bdf0e124804338819f0fa23a4a0fec24f06320d0c4298f59066647d40fe43818c363dd20fec27904820d0c42a8f5b106e214c7ac8061161e0ccc3c08bb1140e282c62e8c5b167a3dd442f86210c26135426d91c324321e645ef870903fa067c3d587d103c6079445c8ea31b3201f42e34319849e207c0308bb70646287c5118cb526924a1436586ed0dce0c646bf8b870f3e4c5c10186330ab6175c0d1838123522f9419d88e110b2058c3f8823703de029c9b4479fa50a4d243658061176e0c8c50f8a231ac21b9c376878710e622643cf4d7f86324a149a486e70dda1b2c0308bb70646287c5118e5f0676215441088371afe4c5c319855b07021cc63988be48703175c17b936f034e07cc75483810ef135fe942860d26921bb43658513143e288c5db8b43248e029c0588147188e03f43cf82a311320a045f24319a6921b2c0308bb706460c646b0d1a90d4a2f9218cc061063209bc5a192850c1a2edc1918a1f144635fc1888d611f6221ec623882926d535fe0308319176e0c8c19d885510ea35861378b43250a183450f8a231f62311c675c509273d0c669a486cb250a144c5db8323170e09e472f82330676051c42a80fd106e0a8c140831917c932d640f824f00c22edc647cc6512030d0c95b8854903f2404942860d103e093c199922d17be01845d8828106464d2436583330bf931de306922c97030ca43984b7f808608da480c24f103e24044ebc3330686214c7ac91f4920301845d88bdf06462404a2349ad81fa058c14f416d82da52a45a0490190aa3d6c0308bb111cf485c62e48d186460c94586487f851e39ba439c19f05ee22646c9944121e2099a40fc4e505ee093c75b834310a63d6417b8521103d210e193914c83fb01840fe8eb704de2c3c7a8481f833e0ccc90c87af0e02195c93e8b7f029209b20fec19f1d2e0b14199878100c22ec462e8323067e214c42a8f590b2e09040cb88151eb6)))) (q (q (ReplayFast.packedGroup 6 0x39d28accef11d6e456446487df1be606ec026519f825e39428afc22f27e90f1e3ae876522bd079e1e381e6a2b3052470f50638b3a418a0f3c1e722b1462e0198172a3070ccc28f926f1c11457e3b1915ea2fb10d4798517b82ca39aa8bcc7630eba1d942bb915f9dee3b9c2288efe9e37146c78d47cb8a06145c3e5928aa29f05d4a00514d86364e9a6c1c2811b0539f628d83271cf9407e193901f2675237e46f94c487d712e436a850d0efe10ec28b924d113e22844438f5b08b61e543c8830b07d61fe28a5c6ef0f4145063329137868a44be34988cf114944ae2628530a2330cfc881c9d710b543c63189178a19f0c8c19f44ad8a2e12b429650bba42e1b849125077867237026d2cda5073a0e5c75c4e4385ea390a83ac2f9276d41ae1059362a0a70ce48ec50518062460a409c05d1025401603390baa00354248f34fdf865248d27e7c5071f9d3ec6a35947b05813e9619b8b529f471ccc24c4ecb8a363b2c2964f9786660cc41978b5c9eff0cb43ca49d5894e27527bdc09b06413dd62c0836e9ee3490c5254f618b62156a6bfc4111afd3d3e17384989b4b3af41c88ec29b3f1bc46cf4369808e0da26cfc1810b0d36766d28d9d071e367a790c53d070d3c6e993852e9d9747ec44f4e9f8a36486274ac51b1cfb0ccc8104e6f8a62399e1fc83429ccb0f3c1a883630ab5397e0e08cee9c8b0ccc8064def80d237ba543c4c3098a2a1a714c07d0271386e1ce8f0a9c23461c117841689832bd42608ae29c17382c78883911e41382e1cb839d1e092ef65f88bbd25562fd2704c327292127eea35947b13f537fe8298fb725dd37be932914122d137ae3c3851306420aac3d04de982863e14a3545d38ba63f626f0c5750af20af26eec5032555376e386871d180d375e199902c98bf0ccc59e4047808e317a6e7d2ad0f41370628d93289b2f0a2c6cb4dbf8c6e18f41b74d97863a0a349b24d95a8f60afc15e815b28d5363e28884129b1315fc80248258a0e1414548481f904a207a6c3cf1b1e560e5c6e243678afa0d9a6bfc57d2769358639b9330965b0fbc5964d1580ca458a689d3930f7532d60a480fa992f3be464b81bf0386365264bcd8d03823992647cc8f192e06fc0e18d96992f363c0e08e66991f39f46e781bd1d3d317e020804528013176180938298b73a246cd81c11d59103e0338069081d313e192832712ad3106283850517fd23a67cd88e90641303644e8a809763064474a4b3d864e481a575d31b064e3e3250ecf5b248528366f482191cd9282625c84b717e1281e05892a093ff0cd48f549fb828e008427680fa93d74e74a3749d7911614c2473c4c50eb1238e7558d9b026238ba470c4c300fa0e82465d4210685226628b847690f3386c6d580dd1bdd21ce3ab88e30a61210e57e832d16d520f600793a8907718941969286904b2b541968aac903f2b4c8e78ad4902f0ccc402cf4f23e5072e0e5814e8f47455c92986f9082d0b4642282d08f3f1b2c3ce47998ae63eca249c5830ded102636a86db17690c660a0929486130bdc0cf912b235d0b962c186fc83970b9419041b9802e0a3c8d2416d85f2529208dc11b039601840b6826326b20b620b6c061039606e43fd830902d905de0bb94ea8613046c0e5902f26460c6475b41b982361e240b68f9b0cb2072c81786570a4e4c8c24981b927a24f1a0dcc1cb023640bc0dc909d1c9a3adc0b693230ece3b5c06385a7025e38246d381e11ee106e608d927f26b205b4030865903964c8c81785a70cae1c0429387890f46043c172945d0642080c0dc84930f321e7c0bc85e303da07bc3b08f6f1fea3974a098009011639cc76f8e33103e0a7440b8409173505b6030811b039640bc991816d1d6e0c2417e4803899a3b5a273c7671dad05b608d9359205e139c84e8dc1264649fc3c48527039619640308321070203c407c8e4d104a05b4288814709fe0ff476746598f123e92273c11b09ce49fc9ac874f00c24c8c17281cb037640bc2d386570a4e1e247cd8e870642124c303879f0aba178c107824104be0e2476c8e931d8a16448d5868b116e17241c5912e82db19440b684331d95139e007801705b9072e08d8527205e4c8c3c481cb04f609f4101825b0642053c03082e48927509450d8a0d09ce26ca16ed35924fe04a20e5c11b092609bc817932300c2072c401909d25d22014a2e41cb8236124c137902f2646072c16e86588397046c3c49323205e124c1378061100642742d3883b107a072c0bb822505d20a3c77884332296504a41ec26f107a0ba418d9000907b09bc0d28f709077030c10b4825a7722f7a40fcbc317c6139c5eb47998f322f7a40bcbb5170a3044198832313d51e666068c5d064e1e62402d3bd0701200e172865889cb0b8c17e4493823609e4293902f04b6053c991806109260b9617284e48f3f1c8c8669065003a04a23cccc0d17621e4e19789ea8e63001c7bf431985ba0c6432cd45d25d116de32286ed0f35113e3c48f9b089d139607a838086130c6418443818d8a0a5218cc78905ba0b8c190826121390c263c482dd05c60c84714909c85371484068913685330974178424f82ca2b3a109c57b0df904ce7a791c68237084c08d8af1049e0a643c393172692311c365850900c22edc609832300f6041c14d8b8704060c8413f82a3107620f43f888791006) (q (ReplayFast.packedGroup 6 0x331c8cb82df00da16ac5ba853d0362335c66a8a25a2aa095c21091d91935218669580011aba350c15a859908260dfc9008a2510c2062c2b19235145e324c46388b72086289a463c68f06fe231c2e14a278b32289a517c5630d1e16643a884590b8622dc8218c71144f4b5c23284ca944b13dc38084fb06e2128c26549dd807234cc2b1859906fe02446ad87510b8622dc8218459115233448c48ce08bf31e343c482590bf124ee6468b7518f1218601c83c52135000600084131ac635746b68d43118e345c49d8d690f123ea42b1837f240227748aa8cb107de4bbc4308863208622e4454908319d22894513902319f9289e0e09121193128963c6878b001a00e482f8c99038233f24eed201004600bc0c4822f1961231e463867292772dd468b47a58f4a345a000c0010a7a357446392011a5615e4491cd711a86116466d4579808646020c5c4131ac500062bc80010316231e15a8d2a88632dd4691418ba402056c3c5878d0ab600340c584131ac61e241bf834b0b32104c339901f0862231c1598d6916ea331c68284591a2110c63488431144e13244ee48c79a061e965ba8d688003104c2bf80011ad21a446b140018826160c339857f0aba16641bf80011abe170c45b90431152108467281491975000620985830ce615742cc834b06fe48042fd80011a6a34ec2e186b9117222dc457904302aa22a42108cf319be32e48cb947304ae340a000c5fb082615e42c186730aba1664380837106960dfc90084f709f60004251810f0e021e1c3c488c709921dcc61a8c3315ba30ac8cb87a50a1614a467e8d631ae2228c0e0845927bd231e3c38a2518ce358c6b886cf215519ce6b185bf8ea235c2000c5830aba15e4209837f2402358c2fd859906961e242e188b72086231c454842100021efc35c8ce7197a019c2df8715186a19cc57983c50482324c0da890b838233ea2dfcc2325ae0f1464940018b32170c45c886300024bbc1f484328af31664380841306e20d2c1bf920109ee13ec6aa8d330932158c2bc857f0b06355c6ad86910bf61ae43a885c3117222dc457904302aa28944548cf70eee465c67045798ac60dfc3c6878b0f12056c2ad84311aae2dd468644318d2217ec4858a2f14061c2c38a90aa882710c41e1841324023414686845308a2331c8ca8d10882710c41e1857916ea104c49a85bf1ace34dc2288d568b7f10c41e18579126a31bc90086ab209e17bc2d089230b1216fc1a585fb192234ec6998cf31a7a159c0aa90cb0d7247f249ac78b0f0e1bd2491d2011a72356422884531ad6465466b441388261aac5ba8431078631bc2bc92010f1a1e2c3c3815b0baa156c491893b0cca34546b290fb00f624d287dc7870c3201ec4a04d65924e186448b4d158f1a1e246b2493ba4021e1c3c489f91476186469b8d5708a6114466a91951acd248e491807b127532566a18c919aba11446b844319a2e1aac2098430990b19a43388c3498df48049c08c988827104c90084fd09e22dd48af841a86ff31bc1bf838b230e469263ac76f09a5104e90084fd09e21054975841298df0e2c900808e96bb05548e64b578e9e1e2c3c48d3316ae487469e4b578e9e1d4468c91fb1a7518a62fd86910c510dfe1bf838b230e350a1bfc3530f1a0c7c27e878b09ee13c43c4831d02b60d247c78563073a32147b084c70ab616242d48d15009601bc035806506fe31cc178826d18de31d464a8c91059a09140aa8b5716ba0674335871521f534567c7839d071632649009162990b3e3c1cc839d071648048b28d15190945962c1857f0a7a158c1a4831d070a4594025806f00e201946398c75191232346498c6f0b2247ac64885fb048a49dc64a922d05d246fa93bc1550d720b3429d926f90360672046d20101193e3e6b1815b0af23e3a8f5c78d0f1216a48f592658d461a0a8dfc78b0f1216b48df4d658d0635927b0c78d0f160d4c7b04e7d8a0e39f292ac4c9134148de3c587890b5e1d0a91ac043231148b63c587890ece4872912c78b0f124e628fdc78b0f0e47ea90ec5ad09121d0a6a4cd3b0eaa34ca249cd470ea2352215ac78b0f0e0ad43b68492a40f1e2c3c382e5856a0b92900cd2b03b6345a8fdc2b5092547ae3c6831f0f1216a48d182650d19479e3c587890e861d1423282c52069477e3858d72a06b40d48314f8f8f1a1e2c1a98f8ea3970fa401f822f0e952dd635491ca96e32dd43328b70a3b300942af92caa3a70fbc1b051cb8f1a1e1c11894dea37f12243a651b98abe1a442e251a59a96467e6a18391193145662648498a0b3169c346501f8ac6158469d4f178c323f3a774c4690b321c8270fc2ad234d37ce2c885c89b870acc37c4dbb8b224162413c3330a0e407a3efc5032675199e333900c878f0cb430d8fce878300c42b7817287530ad441341e79ef2517434341df83be370c784839b1e45077e0ef8dd307223c5a0efc38d072a36ea0ead1790eca16843b18ef703aa077c6d88ef103ce3ada0efc38b072a3ba487c919e83ab1d941e381d51b620f049e9808e83ab1d8c3b28ef7233e0f1c3b281d51dd20ea487c41d58eca07540ef8e9683ab1d9417381d51d6d077e1e387650b4245643ec87d71fe21a2c0ef8df311923bc20efc7651d6e0f1c3b285a103be06ec3ef8ef083bf46ac12081491c3e10847788efd077242fc0ef8efb02de) (ReplayFast.packedGroup 6 0x13c42758559002a006c22484590ff237a46674555939226cc2a1855506a2270437a84b90daa493478988a107de478a49dc3511276329465484530286327249dc511134e0f644d985190a2627243bf850106a2050c1a284bb113e37d46ef87f8926b1bf43bd4931926227bc31289529263186430d894892473b0c1cc8eb88d9b0d6c4d341df8d9a077a485c38f1d75231e4eb88f490d7441422e48619c160e541cf839b1e0d1ff61c683931b6d077e1a8835303bd15a629185688f4b17a413986ae8f070d4c1ab8fa2890f0e742434755871a36f2366c38b0bf30054006808a8b7f2284298458586a63b141c88da68b0709c47cc456986a60d5c97044c78a3214b2249c5ed011111ce4908061130911ae2ff860304d1115629e85470c9d10c62b285c6882736946ce437f9afe4c0c0a342e9865a186c2838796812315a4048408d8a0614b2038c061148500a62358ce88003480400091571a5616142bc9413232100061748f8f1aa600a40008d4b011a3262014c2e90052354c3d2855f082635b43c687890b521a3434183a904821a3c0388e5f06fe33bc0288dba882700a46a98d031a4a0ea63c687890b524992014cd530052340c6a987a5075200a42188c990826218c3d2855f06fe480418e8d190122115465144138b161a442af837f02b622e42e192e719e23d842c18d270eaa3f741d68d1e80530ea4218858b0f4a1a442af837f2402104c45c88b710c61a2c68b920700e200a463f8c9301221164636847318e100a690388630f4a157c1bf920100521e0c6798cfb012211646508cc508e708bc6e140298f4a195c4318029240e162c2fd855f06fe480426385bf02aa0704028841d22020b1423984928b7f33cc659809100d6431465040298abe0dfc18f824104da10746798091005232848e592ee898f157c67d84c704821072263cd3b197a024403590c51959124e120858b0bf61b2c249922d1929124e36588630abe16d424986b9115e24c449e83ad0ee1124e69e8cbf012201ac8628cae88e71e942af874f08e647ec9128d3d1ade0d2436688ae88271e942af837f0b861d3c8fd83530f4a0dfc3c684fd09ee13c40ad847309261d546b984c7245a0bfc67b92e708262d5a249cc931ade4b9c17f8cfa88e71d3c8fd85be875310c42c587a50d22157c000837f1a5e341c6418d1b0752218c45c92e70b8633d43a782ff23f6124a1d4c37f24020244653822f07521be46a382b308b2333222ac22f05921be2218c0011a96023601c8065075e0232038d20109ee13ec2d890eb00e23f141708fe71fa20eb424e441399120eb48b242e98002352a172cfdd23d50b5e0318088856b0504658418b8c223d52000c0011aa5024601791d280030dfc90080010122062c2c782b5232a0b943a782d7260e40cc22988b718e2410c01c858f08250b5e15a80012402465466582d7025a337a16bc2b5000248048ca8ccb22ba04c463f42b58316163c0488001094a0dfc80f82b51a92172445b904321a2337c3fe82d718fd0ad6000818b01224c1c17482b4882743448908cc285d311442298c930862336215ac455000102462098d630122000425283710f1613dc3c484fb056a1d3c3aa875305ca324c6b781c111de33ea172c58312690ad62c7809100020dfc90082e518fe07046798d05056a2dd469c8d37225222dc82190cb21a234f41738cde85cb00043c5878705d20b94000809105d24804239860d0afe2dd42bc893b0262331a239cd17000211cc2288d6688e70004048847308a2242c649447380020ad464c837f08a235ac89488b910c647642108cad230a32f2174c2e908ab114469342e9a40246542298cc881230ba40488d2a85d3000420982e91a4210c466987fd025a338a174c00105d234ec2298cd91a4e10c6900847285d317e422a886105d24804239892285d300041bf858f21a221b445d84fb06e213dc252810f09361d543c58789063a0ba43a685a71a4a340c894843090c300e4900886122423372430c0390002480443087fd08e6114c66147fd8072480489044558bf200043fe845108aa337c66592351a3121868908cde8ffb00043aa858f06fe4344435889708a234f467986b9059a3ba22fcc0630072480404445af883e1fe215ac6a30bf100066958001056a35ca17fc78b0f1216bc1708744856b357417f8d5d056a248a17fc76708260dfc900878b0f1215e415981850aba14f42bf82ff0e860b84232915b0ffa34d46458d5f19f200a483188691a1e218c117836107de32aa3fecc9919fa07048f3477d95c21b8455b447380720acc469810c8003104c1b880010d1e34ac43084731aaa27741e8447390c234ac000868f0b32104c1bf82b5078a350c2398c8b1926158c3a885c3116e410c22c88a918e248d46394473800234ac6a1859908260dfc90084730af215742bf877d118e22e445b8863208622a491a8ce523b2050464f477da40215e42bf855d00520dfc6af923519c622a4434886306c20fbc0a08caa88e700046958d430826358c0148053056a16641bf92010efa158c46388b9116e22ec43190430fba0d8445492d70a120f64239846f144a020c513845918d21fe43fe8136944f1df46358cd90ff2041c44f852b00c22ae2512d2010382289c22c8ce719f634448cb82df00da16ac5ba853d036235ac5128d66944f07049008cc3198a))) (q (ReplayFast.packedGroup 6 0x402c9264933818e4a82498c25d2235249e1ec8921867219c40688ff287933dfc36583c8922f23b43cb48fd863e249a2a8c50b0876041c85d41df83be11ca1e4c3c911f9152e7c2831f000208da1c7ce89037e3ab20efc1df071e141448b89a6871f077c32b838f0a363914806852f134e154444f854b27663f2c00fc0c723d1006e00f800d0036144ca609199021a4a8a48bc38f0cae140c72246cd8d9a26822fcc5130b0b04340a3438f871e25444e88519071e25440ef89f90ab31414733852e8aa30ccc19b89908a971e0432b889f11423d647e587af0f520c4c19989a713560f6498984228a2b149409284a288270cdc80643098d364a120efc38f06aa0d440ef8d8f0d3a3b3a0efc511071e25541aa8351085a1a6c20d838f0a9615444a8868d071e1a6c94286a312a2195c1a983510b0a077c4f185f90825077e28380a70ab2007c006851b201a14bc1998337113e229448a89a113223d643f881df0f524a744eb85150e0224b49d98309099916161a889e10bf2161475f490d8a0e1e5c3a8c327065a251a280ceff1df21d44780438f8a020e3c6e487890a4e25b449e890d0a8710cc79a45019b920e3c49085510a861404327490d926228ac4ac861d13e917be09284cc871f0e3c6e48789122d0e3e4868dc908e6124c2a8854b0a860d4c00a800d06a21a1c12c826f1d3a17bc044838f1e660f3c6e681c1126524366e4890d0ab215442a585431d0e192c3438dc90a4e1e241ab92891f31261e8978530924f000411c438f86a60d447878f1f071e3cca48bc4330a4e25b2486c35506a2144406184148a03143c32644938926140493f89aa8a03265c249902f0cae145c490818b094a149c3c4893d12da27244d3808d0c3244ba249c50124fe265c4a881df0a4e1e242a88543127a25b43258433092627544f089d30c323cb2249c54b06a60054006835127c6124c1e64501803e00544cb89871242140493f84a5098e22847ad88a50fe2132c16e87890a4e25b449e895106a60d440a780c708660f3c03a80e5122e249c4869244932f49fc9ac8951140626ec4cb8951095e145c49085010ab214b4455885d12763a1c5154a2f8646511a4f8c2f724f924361938323124e530448649dd88663cc24ccc3971b69261e3b1932292ab0d541a8869f0d32363a4a8ca2f0ab23a1c4a88a3513ba25544f889f509724c6c47a89759116131a4aac9dd146a4cb481786570a320f64297889f114222ac7e58f5b10ba109c4aa931b124e03444ba4971a4760cfa4aac78914620c9c921921712aa261c49d89991efa412c4b84af38f9e22942954ab7820e1f2a51aca35122a152c00a800d0036248455b892d0316144499680db12c606d484e80d1028a44846f39301078610ba55bc9210316129428c8a35125a140448a852b1142229443a87f10a22144c4d389c9091e251c13893c312c528ee0589174946b245451789c10a3213144908501028a1444289852b134e272445086d51eb62144823885f128e1834a57897c945f007c00a801b0a4e4cb416e91ee943705341344a138bd6022a4eec5070a0a27d24d9c4cb03bd25b62888f8492a31444490c789249d11ce4d984731436003400f8a13291a006c942863f12420054a27895101624d24365860d13ba25b499e8fdf10a9289e31f879a92db25b45094a1b943611ca511c13b1002215c19f4a1b942626cc4b68949143525b6198833312da4cb4511456986aa0d443208568944b1b5c193885f23ae23dc18788ac9427046c49049ef8c7e4c724efd1f70eb52016199880493bb041c23949858a1e48c24a9c28928512016191880492930cac7c69216927b1e1c2898f8492770c9ca23445785f205d416143c99f0a24ec1a88d4300020c7400f800d08b224f466d810d057a0f24266800119da0d4c6a583511a86152c00a874f05ea1dbc17c8d63219225248b543c9803e00341a88d4308b2336c086893b06a6352c00a83c90992254a1e4c3511a86115c49d84a5130a0f245098789146a146c3c38a311382266e1938dd68793007c00683511a86116466d810d08ae12943c387890daa286c51d83c90e0227244a0c3331b810f263c387891476000418e82bd19da0d4c1ab84a31ae61c34339899b200e0f241798cfd193206f44a049858f0e26144f086d513bd275e1c5898586a6352c1a88015001a022c8cf49538e9e0004676831d052e0af43b782f921ee358c64c81c322d525260df8cfc927b0004676801f001a0a5c14e810d19b524ee1a88d43120f11446ae48fd86aa0d5c6b884fe8f071a8c81745698a22030c20d4555a56e22821a3c10f0256053c06380e08317062c28989c8831726cc2888347031612bc4d5418b89d626cc0c589bb0a220d1c2aa89c1134e18642a885430f1e192c1a9835106ae15a424c878313a21c044c88f190a360cdc3d688fd1eb611448234555898a26ca1a3c18b13761e3c2a88543134e192c30c8f408317062c0a2893a831726cc25d81df1342144c28889a71366272428c85550bce1d3c1ec868f120e140429588a110ea221c7ad818b068e0fbc823434783be0d4c1a383511e220fc422d8f050b1e187c308843d2155062e28089b303be268428989c90a3214ac4508875113e179c3a78511134e0f643bf868f120e0d4c1a383510dba1b84367897d127a3c441f88f050b1e062c2e1493d8a02) (q (ReplayFast.packedGroup 6 0x84c64c8397000233b40138d73007a163c2b285b50696054c3c3878900de33f417290830e9e19cc16f82c5056a42d481a8d69102a206c38587051fe214ec61b8613114d0b961cb8053000233b4013858f116e22ec34590430fba107496b808308ca03448028cc085bf00c46a58397000233b4013858f0aca1e2416f836b0e260b9496b904520810dae81a870b17a90b9610885b50ce61d3c1cb800119da009c2c785650696054c3c387130e0e4b5c434886d1fe222bc45d81710c2610c414b8d690d1e2f6a16fc7870f1230dc3868bd2856b1e2c3c3857b0de901be0008ced0aca00c46a58d2b0f120b7c037816f83a2345a037c3970b1e2b8c55e871d0e1a429496b403d9a56000467681c306d500c62398d2b007a357403780311ac6168c84a90b30be633a466d81e902563262018cd531a5600f46ae806f000233b42b2816f19b600c47f888b91016230c2f78d7305ca35b41c18407056a32c21c1c58d000233b42b285b50f1a1e1c96c86730b8a46e4347910d1ad10ad60008ced0aca0fa42028d69043218a20b7c00119da1594037803d1aba13f427891930afa1f0c6b483e9056a32c420c821902de202c46186291ada0ea468b42b580de1f0c2038d528063000467680310f161e1c0b89051052e35c43b6907c80df00f46ae85ef1ae634ac6a1806f042632646a983871ac60ad41c18ce8856b0ed42c6800119da15c4019804f010604ac66d84d30e9e172445c88631fe20d8497980b105690ed62c6800119da15c401987870fb21f747f888bb02e24a3c2e482971ae21d3c32a4387a2ee345a109c2131a5501be6a18d2b00de358c1ce836b9932084e8568d1680df00f46ae8c751a5500f62f78d7309ee0c7427d84a500de350c01e8ce9093a11b48088cfd05e20b345e683990736358c1da8c98807b01bc2f78d73007a45fc6b1403d800233b46a18d2b0f161e1c2c687530732114422990331ae2336c45c82b701de42f401e8213079101be2f7836b0b62168c6b185af00de0e7c64c803b207d01be2f7836b0b62168c2d78cfd070e01bc64c45af9ae6358c3a98cfd094a13dc18e84fb19d21274178846d059a2f7409685af0ee10dae25285ef1ae6000467684f709f61b346b1856506d64b4445b868b0ea233a424e9093202233f23a8c5ef0d9a0dac695806f19320e1c67e90031a2d0e1e0008ced1ae6358c2b292d111723fc40138171052e22dc345858d094a34ac02881312202336c1628f690ee20bf2037c06f21e90dae2f78d730d9a358c3a9858d094a34ac27b84fb073e32646a98065224a0dac1c283871ada35a4660849d23723f6c45b8cfd0d16091402b81988d9b1e343c5857720ca3f9a2f7c5ad0bde449c64c45efa1f233a4695922d025e35722d7cf6919b515a63c58789271d152e006815d0f1a1e2c1c9838d1ac6350c2d285770ab514560008ced07260e346a98d631a8623241b58cb102de35a2249c5a70f161e247d3874d08ca0de41c981d51ac511ce695800d03760004676878d0f16345c0478c99038606f46b18cfd02ba16942ad876b0aee35c46a18d5322ee241a1e4cd431ad20004676831f09fa13c4658823d08360864596435782ca087a1aac4bb09562b9a0efc4bb03bd0d4e5fc8c47175230e44028c4286a33cb46fb83ef1e15077e2558c028317054c2b880332441006e28f87810876140c294889f1eb2223c3d687a908ee0c4c2d7400d88e612ec737801b06a60d5c0068a3513a2062c4e48507098e4aac45189910f9a077c36587570e021c2c28a89aa83bf39bc00d800d031627242838a35098e22847ad81df134e228c3e689d1255626443a7835306ae0faca0f86d513561c047a285250bde128a0efc5690ea2473a0c5c5311cde24f4289800d146a274448a801b113e22844518f5910ea1f3429289ab0e164d4c3ab89630d96152ca4d87a1128e269c306801581624ac2006ca311cde24544dd853111423d6c44f8f590036077c00a800d13a2146c90991c112c626440c589c90a0e0ba442f894712fa4bfc7be8089269624b20c5c8a30f9a24f49a485250d9649d44d5401b802a00341a88e6f1382245424989d10a36006c4e48507098e227c4508f591eb60d54278818b0a22269c90b889d12fa251c1e484c901162684366807d085e36d21e4c9d11356471c4c88f7d16e90d5673789c10926006c4e48507098e22847ad889f1eb227441aa8351156e26ec4eb83c91f0a414c4b1854b128e2434921860d134e363c21689b31341152e0ef820304e2286a1e4ce6f13822adc4dd84930036272428384c711423d6c43a889f13a213dc2a584f70a0e0f244a3454b9f0a3d642b489a716ea09c42a588fd014e18349584ab78926006c4e48507098e227c7ac89d10a360f1c909894712c62adc4ebc9d70a4a3e124ebcd5d13ae495255bc68f13a224540ef8015001a26ac8e3899125fe0224496807b16ae376200dc513127a006c4dd84930a4a26ac5ab8ab70c1a261a55bc7a122961b2c55b897c986b10b4265401ba91a006a3efce670fbd30ce3069284985719c47654c238e6627c25bad05312c52d5e4dd866513a128c60ef902e9457146c9094a03814e4a824fcc3390ccd27d625c92aa93c7146c29749e1a53e14aa4eac4bb0a61274e36a8f7e932f12ec950496d8a0e3dfa4acd3dd037a070c751438f871e39aa4aad1c112a3) (ReplayFast.packedGroup 6 0xbcc48a4adf864e4e5c3ca4add8a161b5425488de895b3f042564ad98a0e531255fd0cf157b216c55bc88b13dd28d67ad926a9463141c2964a1d8ece4c8a50dc4bb141f146481649bb8a0e26ea4fdc51b13df12ec04649d78f123e6a4e8c15f02c2345c19049c98a0e27061a189bb90b626ce44583449357144c0a349a79d6a39241668e889343283c4c086d7142d264638e8f6a92930ccc4a4497d84e227ba4b1c7871f351b363668342928f01f48d8493d8c561ee42758fc6925f10143da492d8e76443a48bc67d0f7524560cf8ffc921b2a74550870d14d5241e7278e35025636a2477c269070e0992430c0e5253e14ba3fec06115091d564308d870eaa1ff46d948ed84d2542422848e98512488a464c64926cd230e10590f0917750447c148b58bae07c2436c8590685219e5e28bdf105b399c4ea43f387b21fc443b87cf01c20fcc212807506b20dc41e8481ba42e204e7e0924c901715d47e447dda53e03923ecc4af0a591dae28b808c8ea7111408f849c8ea3005c00885648e0f1cec39a819a8d9b0fe429646c1864e480a348c51b0a0623b490b467386421b043ce4051a27a039a013c027037a01447b391008c9b08ac190462982362472059c79d09d61edc7cd83b4809b025406e80b30099180696d85b71f8e18cc0cd45f38b4e3f1c2ff81d88bdf17fc2d4819a8b93105c83f8e7a8b630c9c9f745af8876145c23c458f863a1e1c00082bb0df916362b1858b0d220fbc8b745818e9251343a14569808235fc1b785810f410276300809d07cd00360068d128acb00346ca455b801a3ec22a5c00d27f914560068dce899f0034a3d44c1801a27ea249c00d11d111ce006946a88db00349fd4469801a20b2229c00d286106de00681b688a3003465b444d801a430a218c00d288110760069310880f0034a5d4405801a4e4a1e4c00d20010ed600690cc875300349a04387801a4b521c1c00d24350dae006932485ff00349b742e5801a4aea170c00d25850b7e00692ae856b00349644213801a4ab20f4c00d20cd07660069016833700342ad4021801a00820b7c2f51ff901be283851b122d019e28590ba80bb40e405a403d943a2152018cc8516e100a623980291ac600c46a58d2b09ee13ec01e805d0eca1dbc0b784991aba0ad41ca838d1932350c0f4803b2135017601e80291ac600c46a58d2b09ee1e2427d805d00ce01bc6ae8395193207a48638af5098212642588c5480df00a46b1819b1a55019e6a1838d1aa60e1c6ae405d807a00a46b180311a9634ac27b84fb00de16842b4805d05c6126c033821280df00a46b180311a5613dc27d806f0932066e1c38d5280df35cc0cd803d0052358c0188d4b1a56076415a806e842717cc10942b599d235cc18e83950a96326467e82f103d20b3455f41d9833600f40148d630062352c695900719fa0764574870d216a20547f884cf1aba0e5428a8c988427423c8cf41d98052358c0188d4b1a5607a464c839500dd066e0148d630062352c232805d1ae611a4037c4cf1ab901763c587890b421d0a01ec0291ac600c46a58d2b0f120174232816f007a33f40ec923715c6477c56f403d9a5600a46b1803d00dd05be3b2876f1ae611a46ae406f801a00a46b1816f1ada167c02e84650062352c695800119da1e343c587870f1224bc5708ae30ed6156c6b8855d0aee350c0378815216a0b1438e874d1ae505be0148d630f12019c5718d170cca354c3558adc80cf00a46b1803d1a5501760148d630062352c695806702de35b42ca819b10de206c1098cfd00ba066468b81e50f1219c4571421389ee13ec80384a309361d9c17f419ba0c60de467e805b200e33a20b7c00d00ce00a46b180311a9634ac0008ced0f1a1e2c27b878709f6167c01e892f15c21dac2ad8d710aba15dc6a1806f10d2418c67e9007094645e417f406f80663fc4370817080cf00a46b18d2b15b200f60f28d16805300c46a5834b1a560004676815309ee1e2427d856500de35741c9819b1ada00a46b9849908d21d4c6148c25007a2b6417b86650cd653a45e640299a5600046768029037e070c67e8867193100a60cd8d6d0062352c0378d5d072634ac3c4806705fe33f48f3853d02de1d1c16282e3005240d20b7c0311a96066c6b6806f1aba0e4c0008ced1a2e163c69584f709f6119424d9063202a05bc0138c9880cf0e4c2c7800119da15943a787610b9235c445c88b71fe2410c82890d10842336c6748cc101de0b8c0338813025233f4232886725ae32620cdc0311a9601bc6ae83930b1e34ac0008ced0f1613dc3c484fb033633f42d5821311de0b8443387610e9a32646b8846503864b5c85188b4842700343c5878d0062352c0378d5d033633f482f83930b6a34ac27b878709f635cc24c84690ea6309c61287710de21b2c2c08ba51a86113422991d7050211cc5e682f715b1066e1c9800119da15940df805d033635cc96890a3215d066e02e800119da06fc1c9858f0aca169c8f3874f1be6066c45b82c52086124a037c06f04263262037cd2b00de1d9c17f8cfd007a00c46a5858f000233b4013839723ce14f42d38d6d02de45c496b416f800233b43c6878710d221b47f888bb114e10c4108868f0d2219346b4406f807a00c46a58d2b09ee13ec6b9821319320e5c0378ce9094611d44588ad902de33f2037c0311a96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x485c3709056936f1b2c3cd49af8e02269608c879291030ccc44049a183ca078c1ea497190ba1f4c4b849898512540a440d1f511022606290834b069a199421149778a66066a4b9c349069e1b542859057263513a628584e892df1b54285845a89d30d241a7834d0efe1b548e484e888c3118426b846292d305045bf810c92cb4ecc84f496380e2140c558892515ad2586228814e92bb1b2c3ad495980c22a7a4abc4c51cdd2536298929f0c45251614482f3292e1f9c010493f8512484416082f3233924dea0983e6925f080c14782390b0600fc010492b924a136449048f59d1e52ba123c3350322091a26ec5e7085a0f52033c4bb242e019c47a84dd156d10262048bb30dc2318232fc26f235d071e28391d5238101562de807b23e21a5409c80e50392071c3ad87590bf6197c02a856f24ed24a6467881d0fe216f403d862323e208640e4492586722476338900c92230cc481049098a0a278a46dc3251d29231608c94088ffb1ff45d348c19d420b3472d400b8016320a459c00b184d216e0058c288e0f002c49745ef801617ba37bc00b0e0d17ce00585f28c03002c300400d801600322adc00b0ab5145600585148cdb002c73244c180161302239c00b08e511b6005846c88d3002c23444538016114a0dbc00b036d11460058450883b002c20e44078016101a202c00b0809199e00588da876b002c1da43a980160ea21c1c00b07050dae005836a85ff002c17f42e580160b92170c00b05c10b7e00582de856b002c15a42138016084a314c00b1165076600581d88337002c0cd40218016008202cc059216d155e46088c50d161f240cc913520810e760968e4882c314140afc3231d29002e00589d082bb1a9c942415b8c36141c7ae41519e1e3ccc1ce8dcc803b3a5c73a81bd1b61006677c8e97037e39d2009c95927ba39a40e08e82801705440ad800b0aae24a42908e0910b6222c4f7891c8017056c2ab81510016272450f400b8016004c00c801d04e602240a8815d02be058470483330a42214c42d8f59111648643d785530e02195c49b806104da01ec0a48db105e20bea0adc9af02a2006400e8271128a0cb4139892b1222002c009815b0a0e154c45088a51eb61fc43cb808900f6188c10c8d908aaf0064996801c82a3006400e932d12c628dc4b18a17003200744b189c5066609c44ab933d10a63d64139893f124a05740af851b0f5e195c13680c71db5007600e89630c5220b44e2401d82a226dc31489d702a2155c0a8815d0016004c4958f9b0326007467e4557803209bc4a289cd0a360f1a2a6c519078d05464e48628803b06f42ab401993ae00744b186290a9a2d5c00c834310a621547ac8f5b0cda0c9c963860d1cfa28b4922815113ed153600e89d7139a15344db89610672141c333466d92e628dc5158a2882a3030c646401d93ae00644b1801d139a25dc51b8b57204e21547ad815113ee143459e86c10d961834646814115c2485c4c4401d92c6006413a815d0016004c00e8911138a2584495833902a2269428689af0112278c03d900d114a1fc407282451b3100764b18019003a285c0a889f30a0a399c4f1401d80322d5c00e815181861904646401d9c1221547ad88531eb20c9c00c868f0422054400e896513d224242838e9f15b231c436085930d72159c3368f5321a90076704885b111621547ad816102b6143462f86c10d96183464681410582278c90b89808033007400c89608a9b258c4e24019803a244400e8013003209e406d854d01a240bc3518e228aaf326488b8d2a803b155c00e8963139225ca2abc01d12c6155c4e489568aaf258c62783310682214c41581f929e2155c4e4801c8aaf24949a68a368a8b3d64829401d92c6285c4b4902710a620ac4a681f90662247403080130032036c5e68f65143e427412686570a8a1ed400e84e48a8b258c62785450016057c0098557003226ec3c485270926036c0a7801d0dee25745e689a11c39257628385530a3222848108f5b06622b644ae86d712dd326e1988c958dae2cf200ec013003a0b724ddc977143e26ec81345538a0e0d122a6c9cd0aa61534009801912c21a3406d80d11c4d324e40088570685324606388ca991b057c0ad823c991705e486c4c89a1d63d3a642c50f0f41320e06c80d7004211b443f4c7f8bd209cc0f9803903d906d60ad8021041207a48b081b481d703ac88588a898f30a3c9334799a08a0de2393c8b90f310bb6393829105d907563ba81d50ef531d60048005025131ce196935c98e3146c95f48ef86360a44477445385ea114a637c335227d163e3c5858e8b5f129c2d7464d800219323ccc58b23711a6634c87988ea714943a9475180121d424a9c2f512a50f062b8918a853b0a741e0409d8806027245ec6351179064e0008cec82ab05540c94c6d8e1a53a20d7c83d035d31ae19894a086d30d9c1b44231846238423c9c3230f2531a619c94d8880f0bd42034243866a090a633c339299d30de00093ae88630c7c2184c298a461eec4618706984f148c38387b6984b3e4c32480c3282646549b94bdf840645225eec78706412f6e43a923897ab0a042cb4bcd81a225a25d2c85b111627525bac2b705f92dc6058928296af0ccc1988976965b1a6c354826a95d31b7c368853a95cf08f4354823695c71ed412d909c95c305840ad82c0922b) (ReplayFast.packedGroup 6 0x273c9968c0a939f154c4508f5b139e282e90b8b98939f141c28c83c7180a0cb42a988a11eb61e54365879711462004452881d113e3d644288bf7139e2b345058813180d282e03d86cb0a3228045e083370f5a12ec4a6813904320b340e249cf84e6273a500cde305120bd4908951d0ea211cc4f2c4510ca5273e28389cf05e60be45e091c3180d273e6f1875108a2194c4a2856517822794a0747e5825214642838b6301a2154c495889f114222946058fcb1eb61fc45008b2122ea0394053802500ea01f403d8beb159a282c6028669139e47a4213842920c60f7c43487e50169282e2f5827514162e64195885f0f2e301c30693cd0839282e9af884d05e6532a502c0c3294528062a988a50fe222847ad8b631256302c06885190a0e0cb41e392691efe1e5c602917501ca2fdc30680a700fa2fac216841706c61b5420e8c0693fb20b460449f7866207e4a2849f38a06236a4f6c28113fd056e196815a93cb195c20949d99f8244aa2c0d30f0b0127461968812939f154c068889f1056092a4e3d45d03964ef414a49bf86563c5a4dccef71b62456c77849a98b7a489c93049a78ca600824c7c383125d25ce33891da825304a428c8a9282532a4c4d3898f12e6293c09489a8936319140db401f84064bfc8d78657003d04a653c8a9512f6141498b8a8c81eb03d40944973931e25cc4d4c659153125ce53c832512e6269e4c78659153246642818a79149e0ccc1929020933f0ccc19294d4931f2a5c28389c114f1260e19385071221204e40991ce825301b409449818ce239124bdc6651c890fe61fc8e0892e73d4454a496f864e24f68e18f4d288d23261018c2504de232248fc5bb1e950e262d6838892330b14a6589a69227177435b43899fa20e24035909c8dff1cb492884f31226422c37f86790cea0b7c834819a92270a4496e48e18f0e4c8437786370c5602ca392c72f0e4a066a440c20908d921ae22a90c08b7f110c364434d8cea24f21a4c73f122d0c36186834d069212fc5084575814e03f44d54349869a26c448f830d095627f42ba8a190cb2288425e89d9069225ea2bac34d00c224044c145738a3e4afa256c52505ca053a1a5cf8717a90d261a4834b291a0b842b4837b1e1110ae05c80bf0041100e2ba85730f350d3e30d8c72869b12ec186c42b095a246420187810a0e0c3428d8349069e0d2c1a691450a5a2284452888710e225bc2df89bf122623844cf84c91a6235141d28d4c8b7f141c4c7430d8a36141c18689a8880710ac2018a05123212b42df89e5110252345004403895a246420189c70666146c3c0834f069a140c4f7914511560c2c4564403895a246420180fd0a3621aa201c4ad123225cc20189b9110314c444f8fcb1301100e48c84ad080622024cec4ff013a4a12201c9ab0a261e1c28d878106920d3c1a685030a5a4514450888708061e6c365845a88070d241a58411080634c42428d2c910325cc2568919133a141444089ec92e712b44b98918933b12b448c898f8a360c324b9c51b291a140c2b4898e90d70d241a7850310d6023248cc973095923c60d3819a895b246425688f113a22862478c50311e124b633c892c91e32464256899d11e2271a4cec8f10cb2273a478c519061913a6197902c895b267425689bf12de222447891cf0616146427444ad895a26724ebc73f27fd26765108a111362247c03089830dae0d0c50888570f9a50443ab49198856275c4f9891924fe26a248cc91924fe281248cc99d24fe24624cec4ad00c226744c149f393ae28e451089cf095b146425645cd888a047c08485cc93af0d241a793490d961964510850308b6221c4508531144116fe2828349069e0d342df83f10c1a1e6c365845b220a14c22dfc8750b7d26ee28c8424933b142c4dd497b9102282a256c507064e25ea18ac507095a217a186c52d115621741a7834d061a4514189830b067d0c3618a830d067d263e1a4834f069a350469f914493171b2c7c9497b869e0d348168313062a451223bc6cb24e910ae215847712e725cc50c898f136225244c149738692263c4d8898306660c8c083833f10aa221c230876b8d964d222b4c5130ad226ac022930306de15f43cd44a18eda1e7223bc42b0a3e11941a4834b0a0611dc2508d311a5a132c1d9897318f9128621584770a06147c232834b0ed6132c6a284a112e6321a3b5c42b08ee140c28f834b0ed625ce2968349069e0d2c44f88a1111e221c23c812b08b91dae3b58d45077e32023b5c3a70756321a250c0651e42128223bc5030a3e1e041a7834d228910ae4eb842b08ee288428b850b069e0d2c4dd89730ed6262c380889f1142223c443847912de043c08c8a33133a0bd48b44973869e0d2c44c8fc30ed511de28589bb0efe0d3c1a6847712e625ec4c183270a2e02348a288ab062622b24b9c98f0a2e25cc046498f80c2247a4b9c34f06960d3444f88ab111e1fe442e847906260c2c0878119067e254c4c7447792e6145c23b808c92e726c44b98a1088ef142c3bf834f069a227c45088ab0ff2221c42e8313061625bc19f89be88570d3c1a5834d143228e428b808d113e3f2c447847908ee043c380909d0f6a031c32b842a93d3064416a49d793a2145c32c89cf1cce02324e8c6591441273608389cc92df0d241a7896e939b1b6c23049c58dce0daa4ddc349069e)) (q (ReplayFast.packedGroup 6 0x8443738601000e001405e80db1356080c8ca8c3317ba39ec12b91a701ca3a7416287331e763c3c2cd8571004d18068cc85130f0e4a1430086330e5e1d5434493bd172601ac034849f0ed216ca3aac52501ae327c228435187921d548cc85130f0e1494219881b276651c408f81231726001c05e8ca71356379c6558c6d195246642b485130f0e466ca2e83e71f6a120c25d8350995709bc619475590364ecc8cc85690a261e1c292843328e2047c0918b93000e02f465389ab1bce09bc3aa8ca98f3618cc1138c7987ce2f7427f8443234d1d568cc85130f0e1b9c376919b28ba066c1f385d709fe120c24883d50eaa31e2653c0bd190300dc4d54c79806239125c9c10d004202dc4d548ff840e08f240dc81b277a4a1447f899d802224de889810c91ff18cc28987870a4a26ac05b89370466103411680db09fe2f74034805f08860a5417b81ea9037144c3c38525040609bc619817713561144222899c87932704322881b17264ecc09289e3113e3d6425d851b11fe080c44b8ca72036095c6408141017a31e41e44ca786060bbc38087a90cae3ebc1388216990306ac12b8f9907064f1a5c9c9e3113e3d6440d93b3024a146c5c98c50903712ec40d8691190131464958c509727080c137817708a20a4c5c987010f52195c97f93371f5d2e4e22285250ea6128c26983ad0766354c6e68e5914ab0c8409580f11c7523fe4f188a31002227c7e58c6d11fe2954083947892bf31cc4af84c52556209c5c94ca5894a328e38089408c8b4d2487f85130f0e14943228ca1802e327e22291b48c8b4d242898525250a191431986fb0d7e0f9c04e85f9800e17e264ec7e5119105a605b816898a3140c5b58c51169132665ff9217172d3236645836a990f01d40f54c558a06315426292ab13022d6a641cb9f1bba2e3240dc2fd173e195440d4c819832140c9558bc892bf140c199851b097627bc4a08ecb114222ac2c98f5b10ba31f45a7895f169531f68138f491725257e19387950f2e24ec36e86cf0c22257c3904c738a06057a638c20304e208da636c92516c131664c08b4e98ab24ac5c44c51a42e3f044f149b39d3e26cc4814c4f8cfa50ba4aacaa512aa29c252eca6312aa29724a8c95120a529b653993b114cd25ce52b8a8312e629da52ac29b156123fe5cb89271691206e40d88ff1745206e28d8a55171a206c5e44a558a36255247fc6db1dfd12e628d850314de295453684b9255228aa168c8ff031e0b4261dc405262900460088005021930e60958e369867080c4b480f117b930a61fd84329817005c078918c980f4024a3c4baf897612fc6284bad86d61aca59dc7090c292ce60588b31820e3f7a585c6db0eb52b860cf82f0915b04043e240f581ea09920b0cae100da52340b08c0315c201b40948c3900c22eb48cc8b390162196462a833306464a143068509247222b443d4a958f8a20620b0c06d02c252345704161980e2cec54a806d02c2399c5d741618a365304281852f11562174199933d166205845854baf921214c42628c3a9677301c54a806d0252196461f8b3b0162255c62c92852692530430686cb175e2c860839240952b2b84036948d180e2c8454a8c0b00da04a45fb8c27816224244508875184b30cc9584c0795c246640364c0586d64bfa0b4c0bd0041059e0b38169149d2fae817932322da2faa5eac5b7205e2fac9914ae195c220b45ea4beb8e4606da5efc65308d92f560368a95180a302c5e6c9d5114a233c3328c330d252f06083813680ff1e1c83082f300fe0a245bfc2092a3a15925b1c6db020e49225abc0b10c3a0882574c66921012b8608d8128959b1914319819a900712ec4014a9985e605d41448a9920c12ade17981750512513454cd4ff0fce1b64102810900412a5e36d81070b2d2a5632c806c95271464068866923d12a361c186ae94f315048994a4f8f8a225251cc5070a5e3f049214a3784ea4f22519c08f192d28b62f487729453157c6dd48978f163ffa427c0c328260c8470f823c8e431c8444b884e944301f4072430da29e09ec11d4055861a0152075c30d01d5287e1868ae883170c340c547d1861a1f420aac30d02a928661868c6c8c2b0c3430a47c7861a1f1a001c30d000522561868894915f0c34457453b861a14ea427c30d109d1efe18687be8f8b0c343e247c1861a1f0250bc20508d90306320820304e23f8c2c1930f11fa03041b5929711d9282e03e80e693fb1904061920e939f0d6423049ad879616b49f147d58cd203443ea406d80da314c601812900c224045d647e584e22f7a333c28f08a10d3e283834e80db27f44e4806d13f910fe19a8f6a87e30c3435c86dd0daa213c44a88970f8a1c8421f950480db04a428c87e5139e2c841018553113e22847ac883710ea3d6c5058c05142e302c3c4832104fe01b45cc832b1f9e3c5c3068bf70186504c4d6823c80db1464283877f00da2fdc30c8f1707b21e441f8830b08921fe2036c789252e080c987944d0642149c06194130a22378c70f8d9708a208f41f183e1213a191c249806d0ccd285e101851923ea2654182830f17823f3c78b860d17ee030ca09823d01fa058c0008f7d053e2e62505c9cf1642154c4508f5b1422282a2ccc66f0f5216642114a1184e2080c7f1930f1c060dac13488ed02124a5c14584fb1969273e28c83c7180a) (q (ReplayFast.packedGroup 6 0x192c035849f0a4a1734085896113f608dc11e846903a9192e0a885cd021610dc292824512c253040f489fb20de08dc0ea86a708d21dc415b877883ab09ec17c81d50de20ac4a2e864a93f7000488a4437a8e209160a885cd024a048c0a48183048a129421b84d3042e322c0a384ef0ace05fc4fd8b9302fe080c508817718fa08f25c9c7af105a2db40688e2293f70f141db80488f5f146c4fd8b93113e2b647ac87af0ce232a65b491c116a5322e2e681230306085c0a48125021e03f408581e90ace13f486b8321260a322c4168c1b183a1b5477f4c8b93f62666a7288a2886f09142458183029205442e682970e9e132421b814709de159c0bf842f1cf6388c6fc8f1f01ba3734767803b011e434c78781bb22d63cca21bc525048a122c24683510992060c0a48123024a05442e6810b21da07a421790d70642379c1569305047a10dc3538772890f4a4c24389991e0531f68508301058509160c18c7d028e05442e681230292085c122812511b223e428d89fb1726227c25d8ad91eb237f47128f310f5e108406e842f1e460ebc6e94c7d82a2173409181490306042c0f4856709fa435c62ac4bb1ded2e4e73e8c5496e70ccc56c424582a2060c2e681230292085c1f2814709de159c092852511b2091447cc82d16da12ec0688e2491b317340c184ef0ace05fc27681250a4a080c5088177047a322447c826c848b27ec44f8f590a36091456c87ad0e0223642178bb895b30ce47d248d9828e13b41558498848b27ec44f8f590a36051c276833324321ebc380849911b20aac2178e231d3a3cc473e8245096e2dca155c17f028e13c40d9837b15b21bc40cd854b040e0aac701823d0ef218bc2f6827a95b305fc16082c30ee20c6c17c85e704f6380a2b3c12305ca07a405243e5836617340918183024a042c23981e9014a13f41f290d706424c142b3872522f21dea2b3d0e30eee17847f742179356042c9a481e905622f720c1c0b70acd05460c18151042e4c5c5c9418382a2085c98b8c8b282614940c18c7d15b2168c0a74c7d830612ec5a8c125193d060e0a882170186504c0c1931719160044288852515b2080c0a78c73021a25a4021825b047a22f43238c6d258a439c44b85f118f12b6649b93b3174a2d420c1c217282603f40618151021e049408f8149262e256c645803703060bec0bb8b5115b2215a5a8cf97219e31f45a8458589da11142c24437886e25ea652cffb006e0f422f0c5d50bc2066a5c9c4a51cde322a2c9c52504e2053c5c98592993f0bf477b421782a2085c4168c8b97463074322c10700cd085e3228c8b0a26466425082169917144c8f28433177312ec798477d9e6239640978dcc8397144c3c38bdd047a0a543198443236905460e5941301862ee40a89471126e080c2d184d307161bf40788321000208dc13783031a551bf6101941307d208440868ffb12d200dc021817704ae0c0c00e8ee71f7639d22d1c2032826030c28885250b46111407882930ea6257c24d83210b5a00040cd86470479168e101941307d208440868ffb12d200dc021817704ae0c0c00e8ee71b623bdc73a839b1f7505465dc81cb2826004498b80c30a2214942d184c9005243b463c895f28e224dc10187e5064210d4078810d1ff6164c0218177082e095c323872509463f9c7f7854902a2004c37e877d1e7131e627c84451ff651f420a86410869168e5dc81cb2826004498b80c30a4a51c449b820318e604342c9804304b608f445e864718da1c94873889703361bf42d1877098e7504c00880c30a4a111407892c5064231b4000823c926f00449de893698db191c31a8725093a127c2218a558dfa29525dccbb903950f2617d83c898b3140c78d4bb9821e504c07e851b0a0614bc4518ad9900212ec09b4a558eea1dc493182fa92f7373471180dd1bf1257e95e88bc92b7048c0a482e511f707a484345f186f6066a0e5c5030395166e091811f03d2206a2b3c0bd05c90f261a88321052a466c2a0854911ae1dcc26485f086a313ec8ac802883970d441e4874f0a4a11942b382030b36049408f81230292206c05e817725e20bec13884331c4637e46a980dd0642072c6e6919b011e13243ba481b823e0b9408680b7028e13bc052459b88ca0f243a783510ace080c4fd88ab10ba22943f8889f1eb214940a780c70b36002405e81770b2609c4219872101ca354c190827f00f62b5496f8ab48e430ccc7048341064625ec5dc4593840625a47cc8237028e193427685930e660e022c9c4a3103612720bbc20304de05da2b3c9fb115621744508f5b113e3d6428d8c5118e60ccc74f895f18b21ebc2c982c5064e1e5c56c90270ace17ec35c895b0e41166e063851b040611442cd88fb04e203942198e591aa6295247dc20317261c04399872f11f61ea25c9c4450a4a1d4c251881b89921d522cdc20308a20a4c22280d9018e1494137859b086639646a9832101e238ec40d8755099204b4798481b8946126c26487670116241a3aacfdd23463eba300c4a3194a126a2cdc26f0406146c2f492fb0706322c1b5819b0d62182c21783d70a5e132444f849b1f960dc4212435186a2466428987870a4a10cc2cd93b30c02047c0918b93000e02f465389ab1bce010c13d9373040618cc63c4601a8e2166e1e4919908660d444f188a50fe24d240a480c70ad2) (ReplayFast.packedGroup 6 0xc7483283a5093e1c042d08c5b0976089a1d2c4a5286613e425187010b42316c113431d888616fc24d8701094a089c62d83bd0639089e281896312822bdc57a85b1158d02461a8806900be012c0a885cd0056378c06385250186256c4b08511052e084423283ed07160e942a4854f0f16110c146930f0d1a13fc24d84a3094a1ce435e82bd060206ec113823f03ca02441db8f1f1d3a16743cc40918716163418f92a1004a0244434855d20c6165475242278c82089c6148ece874b149401581511bc6030c2e6895b06a2012c02f806907da0e2c00780c712c2504c28882970422119412281bb128a0e9424f83798e8a162425d8f231d0237f41bc802d208a05aa1d2c1bb0716012c14b821108ca12941d287451f4e16242d0884d03e2155c86b82270b1a0edc3ccc31f254239ec78f80250f3205aa2c6c38b063e4a84012809110d24b5c2aecf251e4e3c242c68f288123218c7f8816b1d0a024473b4557832632c467e8d4b1ac600b48319045114d0e9625184f92866190432386350d1241942ec85b2848b030c2ab849f0936091427d83a50c8e0d8ca3e455780d2504c06185110aae12044af82450e82103c83282b70c8e0d8c9bd831d8786105a122c5f706020af418e82448aaf128c27c94330c82191c13d86f528ca4b8c15e43eda826030c28883e90422134c24d84f907da10d43478641140a1a8c13a86ab0836004c1b684bb0aba155a1a8c5250056030c0a885cd1bc6256c0a78151005606cc2e683510f5f378ca0980c30a2201ac23981e907c627ec11e86410c8e18d40cd837b086f10d41f6435182a217340158de303661494061895b12c2504c2b8843703d241bc11b86410c8e18d4325827b0e4a066c8b483510bae0c8498287728ae3504c0618181055a1934a2e8725093e128c264947e886f05442e6802b1bc606cc29280c312b62584a098437093e126c873872f09f213ec2b882a98f5e0aa4982948104891ebea2e854b0bc21bc4a2c457180d2017c0259413018614441f4821108920fb412284350a961a3c3208a050d461aac2ae80130976155e7918e811bfa3a847a08f43005a16742ab90d4886f05442e6802b1bc606cc29280c312b625842528449220610da224c06900be003c17c907503e21a242f185d7117a4fda21bc4c9005201a402f81510b9a00ac6f181b30a4a030c4ad8961086e1d7c3b382bd0e66091221bc5250056030c0a885cd1bc6256c4b094130a22128c27c83ed086a281435580130686258a1f6c41524121062122d41301860c6ca32884f0c8209ea015c245005651c21d2c2890e82152a015c02b018e029c4cb421784ea21320eac0d116d900ae12281510b9a14940ea8217045600aa18fc7dd0a6108ae0a384f1135628444b081771efa05fc63e93728057075410b89ab028e13c4276824502a217342928465063e12942698531113e228c42087cd074a1cc40158433075a0f141e184a30e020fb40ba8437040e089411590590d5d10de83083210f5e20b413f8bcb16da27fc4b143ed8e0210cc398814709e226ac2818ae7063607a416080690d9617dc00987571532258c4d98af4805738ec6fc84a50a62227c2698297042200ac73d83ed044a3b3a1f6cc371de100ae0158d511a9e0e2c2818bb91e1e15c41e0880f10ca0d8422583ed18b10e96252853111461f34269852527662e4c3d783ad105a128c60d8c1d0e02507a18fc525093612741b88701063e031c03587c301b60814830431fa76621f210bc1d5074a134c292824502a217340858961028603f421b8217089210cc47c84a50a622284443850306360c7c103820503d20f9c03484ff0872120417887af105a306c60e8c8b8daa117a224c4a50a62227c7e580c709a60e2c29285cd0216258414b821108ca39646fc8c8b1cf600b422483b91e3e016c5dc8f0f0ae20f04403880f208621941bc83610b2a32ae28c91e897730dbc5dc853d0a7e1a3479b44498d12112479b4c8b85663bc2224cd511a9e140c1c5802d17723c3c2b883c1101e21941b0809107da3cd48508f390892316628c87f897730e2c1b783bd074e0efc2ae8f331e3e37340b9858b208a4b5a10bc1430f0e15a49a4821705621bac379854b177247942194bb980be01ac1e785d10bb209ec76748b19c463cdc2108f1e874b149412281510b9a042c4b081d5086e2ee4219842f074a0ee424d84fb088622c447cc9fb15cd22c618d81e900be0f442e885dd0a950ee6085806b06f607a498789fb070608f21d2c42f0866140c1b7930323220ee41d283bb28ea18eca1c849f295e3eb4380801312c626cc4ab8af490fb1ebc47c41d582a2075443e84c906d210bc71d842f1e1e3bc43b684591e7100c634480311e6d0da694c836890fb07540a384ed02a2091429292c5093612743809471018e0dc43e18a1108663cc471d812d1cb11f0e28187c3105a30041a283d910fa26ea3e1cb7318b1192e17c8c3704f608da0eac151048a173429281430216075426480290f86192c2178e591e1e322c103820503d20f9c035805f00d213fc78f8dcd1d3a12041c88f3b00f622c2645d0d71de1192e0ea84c9085e37e471180dd08d3373476790ad1de10756292824502a217340858961036610dc325806b00be01a424f849b0e5e13ec0ea831b0a960604a2a917900260be4416896283ab054412294c1086e)))) (q (q (ReplayFast.packedGroup 6 0x129406385250292173422880210362017c0348701094607442218151037a0c741998ecb0cae085c1808091046a18eca344091842e1294048822f0d660f0c35742178bd6085a18ecad912e50aa6015850305520c740a384ed09d6052403386011502191452f406794ce041c0334379a0b60d46552869114c50c76252802b001e140c15480fd00ce146c29688ab10ba050c292831d04060d442c18c7104e218bc0008ca112d10d4601580fd00ce003c28182b98e420ae2033caa900ce299a18ec2a9126d0ae65418a7d1502297c53b851b137d0aa6015800f0a061294154814709da13ac0a485cd094608ac156c70103610aa6084810b0056003c28184a50292149422881b10e02128c27d8443055207a486b832120c251941588245037a09d411286a90d4e43941b783ce8553140c0d8870100be01a40e88151037a0aa42e885b30cae3b2c7228ad885530e0ca578301048a152c0c08091803a0242122c31b26fd08960c0943928e9074614482f0837b140c0d8815109721c3419b8aa31d9506c60778a8315522a9c36a88de81df250483b8a56801f4c5c00740938c8e18d40cd403191f60082007c2250062003c9d980c30056024c07781b1282600447f385490a7a1cbc52a41b1801e00c4292848b029d03be01580c3001e4ecc01882250126504c00885250a220dec264947101de256c2488ffb006e010c4af84dd0d0606c47ec8227191106c61c584bb1bfa38947508dd31d023d0c0de905c81270ab4281865505fa071c19984bb193e134c2528489075a0e9c1d88ecb082e14043208aa28063504c112800f27661494122809311ae469c1548029018600ac008947101de256c88f8ffb00860c8410180308127003c122822505524ecc2929413018600ac00890ed28e203bc4ad9143091a010c01882030fca089c1e44031818600c43208a050126105c35582fb0362325c0e842ad94da2aa2154d4132766149426488d7234e030c15680ef0552256a156d413002213249d9852501860c7424d836518da51f2122c00f276600ac11282fd048a2a1c2698ef6848b0914007802b276608940e3941301fa030c28181510a360ab4077895b1ff600dc1e6842d1c8a255452e8a2515450ab62928601063a127c2218445271e3292122c00f00564ecc11281c7094a140c0a883331d964cec455885d0ce208c43f2872084634b4c5294225801e1494a0980c31bc604244ad814e82a32a0c5548aa70b6229ca007d317001e054411282ad00d6504c12282b9126e1f943aa84350461091629294130292030c28882450e5e31e424e42b9801e054411282ad00d6504c061802b094a43b449b8fef1fba089c0098090855b01ac0a4837b09920916a098937048a080c0218c73021909162929413018624dc101823d0c8e18d46368897033508960a8800f029208942698244844b0894122c245282508961c59413018614441d683a7126e105410186fd09fa3fb20a8c1510052504c0a4800f0186144429282b900860c741569187021a1614078895f09461934190872f0ec64a5410182250d1a1aba18ec5250b0a126a0e3ca83150229fc53481c714bd00c621a8f1f1b9a3c3c1c8803085730544a098149001e030c28882ad126e1494101823d18f2191c31a872509450ab60a894130292003c26982458b4624da0a8d4130292003c00882ad02a2091400080f10642080c9de42ad8a4a504c06184c9093e439c24d88d724b211142c282a9a8ba17846524151801e504c0a88303048a03c49de82031a560c82122c38b2826043437e873082a3504c0618151021a4ef4113c20304de08da0a8c00702ee036a049c2751409003e0259317001d012ea0981091bc6024a007d4130212378c292814912c2030c288802b001e000415c817503020ab415989fb0c9a15c46f7949303d2089402f83b7063a152c1d2849f1f4e168492d8c5b148a292451e850313f1003ea0981091bc614940a4896101861444007804b02a211cc83783e30c8210da0a8c02b0292003c0d994130212378c292896100be01a4224815103a3292451e8a410a0626020a8c013003a1dbc3b2849e812329245208827148d012e0d98525282604246f189610992127c24d90e70e5e13ec154400fa82604246f185250292258406185110056003c23981e920de0f8c98782370c1a19043238635033610dc13d81bb0dea1a2410884650716176402585b3044e155c45f84ff09023152025c1a703a24c642808a7f154a3e5c963400fa82604246f1852502922584025805f00d20fb4007824508864c3c25187390bee0c04a1c400f801e504c08489450a4a378c02583ed018600ac0dd838b052e08442328091093e126c221837881231294298889f11563d6442e8343150629fc8e08a68805714940a885cd0056030c6f1895b0122053a0b5c6491f26204411e409182a200ac6f185cd0122024e03587af03d24c3a048c1510b9a00ac6f180c70a4a030c4ad8961282614441f4829704221194048847303d2024c1f1930f13f608dc83786410c8e18d413d819b0376162425d816b071610da0b5c31f2542009405a87e30fd2410c40792d702d639e2113c1bb03e2155c86b409180564c5c034805f02a217340158de306a21494061895b12c2504c2888091057205d40c082ad056627ec326945d081e089411383b789a6461ca3e849a844f) (q (ReplayFast.packedGroup 6 0xab600782ad063b123499142ad855a048c092811f001e012c25d8789193e042c0f490d71ded0ab625d800f282610cc991848d1e61072e29e81ca8557200445184c68397150429f8295206d019e0c1814680930124025d27f001d012625d800f0092012c18e85130a461e241558ca1055a080c033909d2766206c0c180071356010c0e5406781b20ae4033431d8c6643fc3cd42b98292080c5ee85231866096c57194c324b10ab629888a31002012400782ad213a043c0c18f7713550ab6024804b018e24dc50189aa85574664061941311923e4c49b92a521fe42749d986870b360bf43da8ca7091a21e2025c00f0092016425d804a80b317342918059017a091e0c1896080b3080c98787891ef2144c4d58091048a26c43da404b801e01248cc804b086614c44518801114a1fc411a94cb0ad20a5c2918211048e3c2c7758e9b060206ec0ba8e7b0782201c3458059014e060c0a08e55068e38e202cc513135603f4048813700b23cba123c5690b9a08d428985230f12134c1238183028205a47b7837d120e0f3c18081e50806176415584ff0886152c566931e855702dc04e83e7040e37aa123c531114620044d58247055303f4997909c848f144c4d580910f6a148c3c480c702d6121427f8443048e0f3c20190bf0b3e09142a5424780ea0c7a0b5c6052781024639a873b159a1454122945c8097173428985230186504c3248f931bc6256c0b586f3213a081c02586f70121012625d8048848706c47a2402ba6461cec39a902b0f1200ac101822e809339bc02442358a46530c39f93b3156e0494118d01b03a108be049884e8093003c02481b10caa071e81582fd1dfd06c60d88b9f0dc230620d8c6db0daa2e82024c0490a62227c4208fcb1056003c0d881c7042e28442e6852317fa2da428c80d123d2195ca6187b529962f1c3808243048e2b4c13a94af11ea05a44058f6f1099071e02481b10a62228c3e688011142221c281800f038e029c05b80bd126612b20e3c1c7042f18bc31d88b2838f148c3c494af038e13bc0a19323295e1c0439f87350eae0c0436589eb044a0c6c37b86750c15071e0a380fd048a51e4190945d15aa081436a81bd87ce3d5c22f41b1801e148c3c48433205e4c8c8158f311de21cec240830103ce4a240ba914d044e4302024c5cd001e148c06194131bc603f44ad896100561904a57804913a90246251849f257213e4a19404991462004024813b00f62b4a024c8a11146221c400894728f22b2456a842d0daa273c20b402b8f1240bc991902b0e6a1cec9748093040e213a007c4bb0056003c29888ab10ba0d0c541400f89761f7c015800f14ee146c024919914fa4d1c44f8f591f96265453493b3018e19948f44069932a29a2033c16913550126015804900ce0244199851b009201a401581b115124074455885d038d06c673e80918056012428d800f104a14bc4508f5b037901260348049005602445418aa9151612dc29888ab10ba054449d8a72812301a400783690056024410b842f0361085e048802b001e01a41b4842f042d06c641284bb03622a44544835b1e15085e41284a503622a44544835b1e1d06c61fc933a812301a40078369005629d453b835b0121054617a8988812310bc7874069897600ac007882501224ecc0d8809127660124015800f104a146c034852d0e0222844558f5b10ba05440de83331ff2071e8678a64837b2a0490b8a5e82a31324a3881830ea614941f2814709da13bc24c856711b20aaa048c049099200ac007882502a2019c28d852d115621740488733258a04943a984ed21ce01ac0b48147126e164c15c40918056054403380490992003c41280690e021d4c2928149093e024424e806b09f6110c0b48295028e0c84101893682a30124015800f104a0544380873300d206c65418aa914e60c9c1978a0e82a301242e685250992052424f8091093a01ac27d8169028e042c1dc845103d2192c19082b10ee901a66e08941066e29a2024c0490056003c034409189da459a034c825276612ec0a8851b0a5a22ac42e806914fe2a9449d8a6e80d34aac5348e0914e1012600780490976134c2178f30809300ac25d804900d2195403383791e8901a6007814900d2149403585cd02d20244085822b0e610246034806b0056003c41284bb0b9a05a402481491aba149422881e90362418438081bd093a0ee46d1404980d200ac25d800f104a12241d880490caa019c28d852d113e22ac7ac885d01220d4482d8501060609bc76f4091838e414c118404980d201ac2e6816900d20ecc1d3809102fe042c02440918056003c41284bb0b9a01a41d683b109160dec292806b12c207a49878091028e13c48308151037a071c1c18f970d5a195c7654091805612ec2e6806900d607a4292848b12c212244fd83b9046e06f413d82f322d101a6034802b012208ba034c4d3042e01a4015822f8a0612ec32a8067193e3d14092905b093e328c53f421780d200ac048c091017a00ac28184bb0306127c2e684510559024628185250292173424d849f09da1c040a3810b08a212ec0d8406980560aa405e818300d20504252850300ce146c29688ab10ba149404884a3088a11440e38333185608c20e3c51b14fe254452b409180ce129438084810362250422885cb038d01a601582a9016e050405e800f0a06) (ReplayFast.packedGroup 6 0x3d6c42e893b16aa4c6c3228b7902a22d2a155c1bd081e012400785191306146419884fb166906f62078049001e06f415585050a3214bc455885d096e0c9c51c9491160d12de5c58b050b0a0ccc8678325169e12dc0a88b88837b003c024840f09f2141428c852f113e22ac7e5885d037a161451c85228b0b2c146e58b5a89f3003c024840f0a0a146427c852f064e0c9444f88ab1f9621740de8f491631148e49d8afa89f30cc42828a1a896f131488c440f8cb20124007840f096e2df44f98afe896f13e425b44fb864a140c81044f9933e24ac52644b7866213e2207c40f0a0a003c32c80490a3214bc455885d096e0ccc86784fb11b6530457c44fb80921964007840f096e141428c852f11562174199933d001e01244ab8b02896f141428c852f114221d45838a5b01623092207c00f0cb20124155c3310a0a14644c0852f115621748678557162213ec0a884b68093012462082ab0a46103c5b045238556003c28c8049092f125c24fca811472292a155d27f0092310428c82ab17fe2ff429788a11eb6003c4e98b1e855714640248c410a4614bc44f8f59001e127c24b82aa8a4701240078523093d15c628c852f147222845938a351611148e62085230a32310425d852b11461f3451c8b272822507a291c51918322ca4262852b114a1fc451d8a80881f249460041bd8a4a530c9d986570a91012632c804916c2003c58f8c011eca29da024c5130f0e14942b8804905c2530494293490a8e18343658ca10976146428285130f0e14ac4508875110e4ac405389ab01fa043400381bc809315c400786590a46295c20780488a4714642828571001e12ec2958523081f4ecc398874b1356103c004810c881f1e1c830809f2796036c315840f056e1e6a291c8a110ea227c7e5800f0cb2148c942829b0c1a00545954571801e1964344843304f215c45b68b670cca3b322b8c2790ae23b322bfcb2513f22caa2bcc9f9173915c63348671182d159e379879a8abb0d6c1d14557864a412a2a5d2a920a515260638caa8a47292c5348a7714fe1464262850525562a0c32c8c0c8a032efca6093490a06278c5cb86cb1142041c1408329119913ee4ab8b4689f32cdc278cba5267912e657e80b116c1125e24b892b093f127c5b54049897213bc28d80491206222c297890909b224845b044ef857207545958a07180112e64e084d90a0a12e44908b7924162d5225cc957189912de7a48b1a893f2bf45b085191471125e60e8b6d165649a4600448d891a127c24144918a4a124424b84ff093f463c3da449988e626aa0c6c18d008600fc4d54489806a32021f6cbf30c8a2e521dbc20307d900de0ba935f006e07b40318565016e0eda01bc03729fe2032224c1c31ce510961bd85d5084910de3ff8801110e228c914852a885341cc25144258e5e16ca0e6d2fb040607340d08c7121b205a414983828477504c061823a87f330e472843ed83520fb4190436f83560dba1f6c2910356263a1f2c4eb215103ee18d80fb03d10f2629194c2870314c494f80e086df1d041774041879a0f4c02080178bca0dba004c01700124ef4256437d86420df41c0849c87833a4c76c81bf1ce500ee1e583d300763dd21dccef91b62070474b43b782ea50e47c543b180be45ca1d2d02512690e4671c8dc50256395211dc2370af208ec2bf823686fb13ec9c38320814b00840b480a486f3141c2828b7a86d3177c51b43518a322ff42828af323d10d2608384bb180e14aa18ec39f073236d2186c4bb020e14ac14f87d311550ae62628c1a855b28245de42aba0a62a0a11ac3cb00760f4a115c52324f5089637885db0ef5085e30693548397143c28a41c78a320f6421240678a46019a05dc1b710b5019e39f94c300ce127a048c65723d1019e32b83710851016600187e28097148c1a44049925632a2018c3971e7900ae01880bb0041003e025802b00ce003c2918789213a085c02c8235264601242698481038e40bc048867502d652bc37b84ff06020604a3a814329fd071e2918511018610b44af841706c61bda0c1c14104490126007802b00ce01649918a11042e427402484bb0d1e40bc33a86f7030241bc7408f6f00d6374c79187851e621a7c79e40598092012c007802b2332195402c905b038d0166552864514c500ae007802b03060164048c5230f124c8c817848125110166025800f00ce4274015818309a6140c25d81cb0a2615a44d582b900b202443da4059801e01644d585130866148c3c4816b09fe1214222822b1ede0f3c2cf90bf048a079a115c9ab021603f421981e90642091485f83cf00ea0aac09d41cb801e019c84e804b0056060c21985230f1240ac991902f090205ac27f81430396173417e8ef083971cec2918789039608ac0f392e921820c6c29f8fc90619072e39a878903960a54a2e86f68307019c00781830282012c991873f0976396c64f8e3f0b9a05a40958f6f1ba5060e0078067009612ec156818285730ae449b42ada6461cec39f85230f1240bc64f810b0b9a079c4b090c10489060e007806700964c8c39d873f0976148c3c4902f193e173411581e72182453477b4067801e0ab402584bb023e060c0928123042e019c18e827506024c8c2468ef6863b08ec11f804303d1019e10b81250306047c03384ef0292159c1a8831d16a10d460bf94af18b9))) (q (ReplayFast.packedGroup 6 0x221c7ad88010f9a53345ff803f172e0ca42818349020e2d8c36d859529fa0a94271875b006616646ff422b97fe2c7c2a68bfa84172ff44fa8bbe832b2f045d1413fa58210bc35a405b85f209cc1334015802a49fc02d40698a0a2ca45928619226d016e02d80150cb204fc219800f0ca2065403480b11e6a12dc0e3c61d182906560078b2920da2c9209fc01504560122034c62f13b229fa00ac01500b714642ac4015802a141409f80690162016c60b861d068a228443a92b080b7005402d813f184e01a2040c125184501a62828a8314fa146c297889f1eb23f2c0408068827f003c5928b2b1212227c7ac8fcb010203ae4ca8b12810315249d9405b802a003c328805b010202c425b8c150c3a150a040ca830a360d7a02dc00f0ca22c948e88b28802b1414024805b010203ac17092852692530430686cb027e00544508344802b20dc43a801514d22e0452f413f801e2cac5258b090a3612ec1a48107155a10dca7e92c1163903ae075820b0a0a146c2978a3906be22944518bc901621fc440084130c46195c56a85e904e604fc2e682f904ce031c22880e102f652da09fc4bb0a4a14145d08107026e53f408783ed029e132406383f281d7003c5948b131656003c52585050a3614bc44f88a1114a228c7e587f110e2200420983371e36191458481b309761c044a180eb00ea01ec03e8aad163a17a413982f909924b048ff81f51a3e1ddc157844c81d712ec38b871b0e02221c292850508ca04e409d810f022204541658347020a053c05587c7018e19ac1f8835d10de071c22d88a88103016c00785250a0a19340408a83057202c429888a31002065460d8bcb057214c445187cd251a200445287f1114221d4058894d139614941a38e29256240c422c875b0eae1c4430a40a586520a0488440818a0a003c02d80490102193407580a50b9a04fc21285050a3614bc45287f1269e27d455d8273014a12ec45188010a4a0e0409b813b128e043c03a82ad12c217ac0bd81f4884b141428d852f114a1fc49a789f5157609cc05285cd097602c44518801114221d42928381026e04ec4a3810f00ea0ab40a789610bd605ec95881ef0c1a09746f543818a0a27d44c684bb0a3614bc45287f1269e02c445187cd1002228443a889f1f963d6429283471c520f642cc92b1206211643ad87570e06185209fc05b0a0a003c32680eb097604fa133c269256a0c6ca4b84ac827f2f1c28283371e361c5c38d8413137a146c29788a50fe202c44518801114221d444f8525027e02c40cac137021e24cc0a7413f8a361e042828347020204e403b83d9206219ac225835d027e1fe2052c4bb0a0a146c29788a50fe24d3c05888a30f9a2004450888710ea20dc17e8c83065206544fa898d16c6029436d84e3087a1d6c3ab8b3b07ed06565e38ad3020e0a04139813b053e53f403a8163032a2fc2075ca7f13ea29a2040c00f010203ac105cc1d150602c425b40eb801e141428d852f147222847ad84df13ea3062040cb2b0a0a146c29788a11eb6137c4fa8b2680b701249d9812501b2146402d80810a260b8439989f1269219ec1b781ab29ba1db4212842f0ef90206024800f007e141429788a50fe2228444388370a261e1c9d980d7018e149404080eb04e6067c0b584ff08724df453f8b6314bd05ae0b5820b07cd03ae063937d14fe297c52081070db6498201fd3b301b2035c09285250b9a0a2428a849908e607444b090b9007e1d0410982c081034ecc06385050a5e227c7e58049001e32ac32b8b27098a228c3e68125010209cc0cf826706360bc438087410e721d5c16f89b68103003c5848a4b06922ab202dc125001e1414297835f114a1fc402d81510e6627c40408a390c91020659486451611016e282852f11461f3440088a510e21fc444f8fcb2766031c9be93b301ae031c09285250a0a2c9c4a18b29098a0f642b889bb0b9a25844a28023155a1b54040807b28f21d5c1c081390156016c075464d96562c9c4fa8b128c9709cc33d94888a9319942a445c191461f3445288cf23e216f430685c08c934d3c56a462f9ee22a022cec67b0b39182e0d6826a8c134e144d5420b8416099a2e0c95d0f351156289928508aa13ea2aeca39164a26fc58445158f0e0a2419082092172144c0d581a90a2a084c24c84730c6e24fa040c0810b8215720adc66902b518168db885e8c031b5c41d45f78a364aa43d444c38986278450545df8e0227a22e8c8c705d1148e3388522896f141425b409181a202421fcc3f91b61166e2cd83e68b4716aca3945a18912022a2cec5d10d69166e3048320893f040409a40a5897a127a026c1e901490096012804c8b2b12fc4e645938f1e01b22a8c4ab0aa115e619b85788b1b003c0b043ab875642c202fc05f21bd1616101865e8037129c00d457f895e1f2a2bcc119132113b61a684fb042613b43cd863705be1bdc3644523898a3b2a27dc2130f39116e087845b08c210e409584a306e20e8227cc323257d127e1ad89cc86bf003c24f435d86be0d74527449f893e29da26fcbc924862c4a25bca392486189426f91b2855731042bf82ab14fa49a460a440f86f215fc1558329081e27e453e8bef0162282a207c1f9182e2d5c54143798af22e8a155cc0113f22fea0decbc513f22f2a024c1bd081e01241558b7b06f2146429788a11156) (q (ReplayFast.packedGroup 6 0x30521a8c19f04d90b2e025804d002a058425792a70a0a0b2c1a889091142228c43a87cd08ee02c42a4928488ef2c9c23b934886a312bc2828a7f0e1614a445193490f9a518a165c4af01c224242ae85590a86227c4508c1516523d6441080b10c3a0b2a070cc0d1495012e026801502c2145407083510f0e530402584910456006a248c909114a1fc4830820909224d3c24b834715a5125e14482f3292e11b49a14491868e2c9a025c0e106a2530400a8161095e4a9c025834716d10d46070801502c2242444f8f59238e22847ad804d254e137c144835105ea125c01fd0b92a3a114c29c82bf057a00fc2b2435181c2145400a8161095e01349538909113e3d648e388a11eb6137c14488a50fe2150c26693531aba1094830820906a202c444e934f1bfa2b5406282f3292d0d461f58b2881c300540b08515121222844438875009a4a9c282835101c24d2494286cb0c1a48cc9cf8b0881c3242444f8f59238e22943f888a11eb612bc26f8559092e10e4070889d0c910386484889f1eb23f2c1ec859901c110e617b8273033e31fc00591af11023752070c2411212227c7ac91c711423d6c26f874f1146200445287f10d1e12bc282894316520cac03787950c22187c3688a1f0f7e22dc0708aad0fa217142f48273033e3a42070c07b28f204e408180ff022e1f1c05580cb01c1109625c8b6b096e2bf21a8c01502c21454484889f1eb2471c45287f1009a1e0425792a70a0a0d443c38513084a12445c68b09173e4d3c44d91f3156a195c1898273033e4a4406b816b029a13fc1ec84392289124648488a1110e21d4282854b0a26242445187cd095e12422a5cb270a0302c421ed2390c1a14043cd44259212228c3e688a11042227c7ac84af087a1c2c9a991f309722bf418883050eae1b2c3cd860d04410d46484889f1eb2228c3e688a110ea12bc95384250a861c2c44d83510cae152c2accb09113a2e822a5c505062a239c5948ad50b6a02c413986af0a93183491c4543964e227460c4515809a00540b092a70a0a1e04257852d113e22847ac8f5b0c5e1454a608a7f23e610ec18983d92289145628284af0a5a22847ad862f110e297c9a485018d9648ca248c70b0f3e1d5a237c267178903be03d846f28f101360778015254e0132246c17700161612026c015009a05842578781002a058428284331a9e0f648a3445b94fa14a444f88a1023b3d647e58266809b00540b084af1212227c7ac91c708b60134508848c809b116c17a82890db25154a2e82ff22d2048408e81e920c213f40a4804c88b700540b08909113e3d648e3919908b62f242a88b8c891b012c5a9445b88b60ede1018271076e225c31d838306d6485222dc01502c2116c8cc8c5088b746642578a8108b6297c508804b14ad116e28284af1b060cac534804b14ae0edc294860d25d90ede13882030b0623f405b83b70642099406c892e81df00540b084af01de13344ee444b9efa10de2668d5c86a34d4c22d8b4881df03bc48488a30f9a22943f8801502c212bc28283511422112c21b878726922a64365927515a601ec2bf846f8aea039a21bd2a7086d112e1158b731b8110de484889f1eb228440b084af086e4d4c1f58b6a86a300540b08909113e3d648e388a30f9a12bc953835126921b2c225822b0eae2f1a225c6cb0c7e00540b0844b040609c44be8897107e05e4602444b9212228c3e684af24ea10f21a8c01502c203bc95383510e8e08ac7304351802a058425784251212227c7ac844b04e20d4444d865725fe2b5418a8ab486a3080c56992ff235e195c0638350889700540b0844b173e4d4c5a4444b802a0584225845ba6a60c545b5444b802a058421ec4af086f012c5b44425837601ec18189b881df141400a8161095e4a9c53f870b01de29f41f9c6650bed03be53f870b095e29fc29680ef1142228c5088f5b0f9a297c42f8a810ed61d5a0dac2f505125154a2e82ff22d20474090810f1ffa06ec03d813501fa484415d858f02fe06d483043f182324dc21f6c1070afd0e0638e91ba86bf0ca40b28357043a029c18b8608868f1c2c00d42cb865247cc1888220855b0bd437794550a720bfc236916884cf1e041ec86651f4247d4211846f06261fda115cddb0e162f1a105c69d2509012e282854a8093225c1b540418dce1dc200ac82d002900fe10489fa802b0054024803f009649fc6008041001e140458f404b802a003c1158015009200fc0208bbf189e300428d8c4117fe003c58f8a770a5e104c45088a30cae3d6c4008f7f0d96326425d85cd0096031c06b80d908a211cc02d8acb05f2525202dc07b063d012ea38810f26e2016c565404194ee4ecc04080c71596146403d850310c100fe00a8bfd098a01240078b1f14ee00fc5fd8531113e228445288a31eb220dc7ad892910020ba45658bff00962efc8e08c01086602945cb8041213a031c06b80d92542029c24c40418a261e1c087882f027204dc5f4807501fa26ac24684910081012e0078015007e2fec53b8bfd098a14c458f88a11eb60ba45ff80492766031c06b80d92542029c9a492850932468201fc00f002a2ff42628049007e2efc02586591bba3002025c01517fa0124007803f0a4a2c7c5ff8c41065a082c60089170e0246f201fc68f14ee2c7c262804b18021464298889f1142228c7ac8fcb106e) (ReplayFast.packedGroup 6 0x227c7ac91c711462004452881d06a2090421c8acb02ca01ec9b881c50392045c2c8926f143d0d46029889f1eb20d421aec3b706a3414c5b04317803e2e5c00f801502c20c565fe831517fd0b2ea5f82ca8617223c97c42ada05e19d499693230f121af43628a270642083c9e582ac860b11cc0a341b98e0e19e40dc82df112e44ec2fc820e85971bbc99082f5051218dc31594d105fe28b2161c6e1246500fe17a8289242214e415e945d28aa27ec17f803e850f11b44b042058f121cb454c89531c86168c3da40ef81de0582029c5170fb1007e00f865900a504761a68c3b0c6e3f1a029c053023a005403641c79f3e511a07ac0f521390246144945d040901a619890ce80a7007c282801500a60a1c0b08517095e14ac44f88a11f9621d47ad86590a0a0f6404880690162490c0e383f680d34d5c0344091a65a40bc0488424855b20f484e4005800e001405e8498850f007c282858d095e145c295889f1f96223c817865723d2031c84e810f1175099e3808f828427046421f405380a6007c00a8129095e196428281290a2e14b44508f5b0c5d014e00f8505002a084c133816114d2145c25781190a5a227c45088a5114622ac420888f110e3d6c4678801050e29f41558a7f0cb22a0430c92450f220c14183830b0d96014c22b8a4102720b3c0e0869680a71dfc4478119095e145c487850501fa04d421d85af25f21b3c22e87f901da014c38f83db07ba0d72155c1190e263e0a143c505095e145c296889f108229a408c8a112332295ca658a8107d629fc83a93230bbe2902059c7890dde4c842db86330165099e1098505002a04a428b84af0a5a228c4008a6914be08c608c8bc08427007c00a812904ce0fac143420585120bcc109417f82ea1e248308205051251740c0817f080a11b43da82312139084e8f682130e7a069c7fe4287a6b229fa133c659150108ae45187cd114a233c2de8f9126f2239a10dc20920c1085e203844a803f007c0dec01502c20656733932a82e30a2417981750576522c8f6411d8a0a03be28b84af0d9903860bb84510b0901361448bdd040a5174156404b8dde06f48a5403f942e45a201bc32302ca17d418b829e803f141400a8161254e12bc01f8a83139614ac45088a5104221d43f888cf006e305c08e801f052e013459580b1269e18741fb83f50d2e261c10f80e71f72138c1ed83dd0b1600cc0b88077100e1efc0018101050e012a026c513052e1e3c60b850502c212bc9538a830a56228c40088a5119e2284443889f111e03843a786ef229618340268bcb02320fc456b817505f250e4161930f01fa2b3421d92f908be11742c486b90ada0d6c37288d521fa1a5a070c787182e228c3e6816118364d242e086cb15ae4f1454c8bca803f00540b092a7007e00dc08e8c170a0a12bc541852b114620044508875003e03bc0708b2b0162187491c40ef979604640ca40e18a0a058425792a7150614ac4518801114a1fc40708b6d01de123456b40e18a0a12bc295889f1f962a4a00fc03f17462a0c282801502c212bc953852b006e047460b88a30f9a227c7e58c1b0b824d249428ad70d9615ec9e28bcb003e2cac32780b10652180c2ff92a101c2031c1a8401f95262db4137801e823b305c28284af150614ac451880111423d6c44f888f183a2274936861916562e8c3c886cb07d6306c0268bcb02320fc456b817505f20b0c07e81351f0601f43808bf50bda1dca026c28905ea06d48f68ad6806f141400a8161095e4a9c01f8a830a56228c3e68801114a1fc444f888f10821a3c01b804d16564d3c56b811d2982306c10b824104362f2c08c8713278a20bc09c82d511ce158403b8dba84370a24179891526861c040878f82842f00fc541804d006e0474a6084ee823b00fc0268b2b1746141400a8161095e4a9c29588a1006e221c43a85011505038628284af0a5622943f88b2b269e02c445088a30f9a20844e58b6d03f2130c110860d0f361b2c3ab875b0e1e1c1430a404da33200de282801502c212bc953803f150614ac451880111423d6c60e889d165601340708037023a2f2a01bc11907e22b5c17c85e904ea4d7c01b80750d9604d43c880fd042d047614482f5036a5174a2a8ad7153241d43c588f081c3058460e83eb1835013660e85511745012e08987bc807f00540b084af254e1414026804b023a00fc484889f11423d647e591c701c211bc377879b0f0e06f683082f50c063d8ca1c40e18f0e05842668455250a153c2a386030e8641841158f46807f0474025804d0a0a00540b084af254e0384484889f11423d647ad91c709be0a240de82f5043600fc212421b93f20aaa0dec909113e3d648e388a11eb6137c25780150a864d4c212843709210476025804d002a058495385050596047422d8909113e22844528f591f9620843f891c704ce06f4237801502c2116c48488a50fe24d3c05888cf1142221c43a8821095e141410d819f05ee0de421e8b9c86f302c430e8697043e398c073421b816209f455a8ad1065218745ab8987254207dc7f041bda69e02c428280e7098601d423b821b05ee06f45a9421b84f2141410d8b6716be18742f69361043d086e1bc840f03f20ca42f69361043511de55889f915a1099e484889f1eb23f2c450850504ce2c9222dc505095e116a08ec5051212157444f88a1023a))))) (q (q (q (ReplayFast.packedGroup 6 0x40bc023865727d2140c2578454808f4c8c380902f0cae4d64a65841d0de2176c93f80ef00da502c13b8d9f0302011c0c18767095e135c647850308a9135e45f93e688ab290408c80d1018b031426341838de2060ca0341d5905a0752163c0d10fba131a0eac2c700fe143c26b845518360ae40ea8c171f8e183426f41d59506526c365851903aa493445088a5110e1fc431e8503097228840538bf5135610b407e9085082d137e334898689af01fc1638985125629fc28183390a450b1e16384c38672140c48e42c780fe2a0c26184d7058e01b425d81d500b60c7c56b807d05f22fd421684c91dd50b1e5418c1d095e0b1c32080c303aa52bc02d8962858f141c02988a50fe222847ad8887095e1444595832d0f2e18340ea84b91442029c5fa8147085a03f420b843b058d135e60e8c1709ae003c2a68b2a89af305c60e850700da4a9c2578053078e228c5958801282603f42bf86cb007e50ac5e544c3983a01fc60d82b90986003c28c84d6898730742618c1715064a9c0ea805b12c6115c26bc9d11655130e283912b0ba2228459588872826163407e83508973034495044b7a20a0d42227c4fd295502ce37780b30f3640bc227886a81df23840774499a7660f244eb873f024a0744179901a88cf119c3fc44918a32204a21fc0fd028210ec21f41cb83961e6a240c7310e950aa606887f28137026c04f82a9028d11de2788b44857705d415d91ed01fa1b2c2bf446f81fa504a22dc8011eed115e32094f4838f210442e81c688ab261403f444ba91a01fa21fc2c7083510f6140832910aa10f441b930c887b1dfc429885510963d6c91544378cd619bc4574425a4a646b435742db9db20b6c6d3441f9cf6494c2e4440fa18214f47d944079b8a0c7618e81e6880b371c6c383931b790fde2048efe86ef12ac5d74317818e11b484e41b983720d0a077c317205e0ddc33c80ee855b0cec0b2810705590fd655c828115810fae25f8b0a86270c4c0cd41cb8c62083a05dc1cb0c62190c05d86f70dd616fa0e5c50f0f4241ac0e586f30d02216a1eec65710b5097e190825f05e10f6e7c490ce87374384178418d8a26492c0c6438182ca2b021bbc92d09d904ce199813286eb102493c41599ffa45a42d187ba82af055c0ac884a86a310ec645434d8f721edc87785a725d21d2424092bc862b0a6c4198c688627067c17b82ff26610ba6637885320950ab67c382a484570a4c47641e79e1a3cac1cd8dc6837b0c0c8308300837316f44ef411da50a18dc8cc8513069a1e24115811d037103be99182ad0e910316a04889e80ff012c32c801f002a01b4257807f1cde2ffa03fc01f009601fc048801500da12bc06281190a0e014c4508f5b11462004455885d127629dc1f88acb01de2ff417c8139026e38a403a80fd17d205b42f6841d05d205d49af81f104de532a077c50700a6228c3e686d52789031625780ee8123024432c804a812300540b084af0a2e01fc025801f01222e3c5d58b970a0e0c9c274409182c212bc28b80ef02320244191832f145e40b442984d7111e504423d409197ee2ffc2a88b9680ff012c00f8015062605840de94c1099a4cac455885d0686058418b932b1142221c44f8513298212bc28b878920c20a24293850314ee2ff45fd80910876170456582f3292e1f9c03f82791a12342c3fc83d709fe079c04d80c483cf0bcc4d5849901fa042404f9249088e384c365938b1ac106f60de83130a060054025816100a622847ad84af05121e2400f8bff062a0ba455b81e72246200a18aca7726b22ff4a668b1f14222adc5b08acb01a2016a070d45b051e0382189c04b0cb2012c9ac801f002a058418984af0a2e255c6258e6714610c4e18a8b9684570d3427d853d0625024618b8bfb26b22ff4293809104562b2a18bc34d205e4c8c33c8737080a0b7c2b343138cf21c1a174cbfb05d22c7a10bc37506ee293a0f3c72d0f6a390c2d582890f12079a025c04b003e005461f81951801012e025801f002a0584257804d01df39bc5df404d895e146c19b871d0626135c6e0404b81de085c3c3851306a20c5c026804a862f03bc10b8317095e39bc281801f172e2fec1bcc0531142221c91986cb0f360d76306914086a30c5c10b801f26921b2c2578e6f095e2ff43858872862f00540b04217803e005410b8507187a12bc7378c40842f007c077801500da014c44f8f59238e085c5ec8e7d177d085e00f80531156217410b834317fd085e00f8053113e3d6425788a11eb60c5c515801505d239f458f8b61042e007c64c43178a362fec4cd8c4881df140c0774313a38e04641c040ef802a007c0778c3f00a622ac42e8343180103be18b80ef0a361e0400f801506a253040b084af00a6227c7ac888f17fa1c2c8f9889b062610ec8a2841f11310d4600a816100a622844438015003e05849a486cb24662e5a18bc31701df00540774317803e300418b801f002a0d440b084af00a6227c45088a31eb2221c7ad8801238e2ffc5df828905ea29dc1ae8b1f1efe1b2c90882bd13f614e41bc8b7f16c10de60298545113d0d760da817115950d4618b801f002a0584029889f11423d647ad8bff17fa53349a98b1f14222d8218bc01f002a058418b8b9700a6227c7ac91c7177e014c44f8f5906ba2c7c5ff84af065601bc309805311423d6c3ca8a771346) (q (ReplayFast.packedGroup 6 0x9f410184cd097635740de8ef6858f11942668c5480e706840428072855700542328802844b0e2c8be41cb88ca133425d81ca840b17642f2819a82a33f340a8826a8397396c79184751e8d03d618d828901e906d651f91c7149106060d185d903e505be06c80d703ea05bc0f941718a5a5064451416f84ba05ec249415184ca3eac7d485a9086103be235951a802b0a5c0138161002a026e2e68de308a2194c25640998a8214f43a6406ba8863d2200fc3e9003d015604c8020804f03bc013882d169201540b0851716ce05bc0a88b6922562284443889f111e1314155830b16a64c5c2e08279099a2ac41798eaa80ab295c5b3816f02a22da489588a31002229426280550f12003c24c8afd04f2532c5a985d112522dac558850f0136378c2e684ad0042031c0358997014e02b4054814701fa04dc088817116ea072c86b41719d4e2d74744416f803e2d820a8c05524fe05842578b670a62228c4008161095e145c32c8b6b078e2bf4a09820501fa50ac5a9405596da012c0a88b6914ae2d9c895889f1eb247045a988a5103a13143f888cf114620043e6805515620bcc45088870a0605bc0b0817104f2200a0b7c00f28a5054652b8b6702a205842578531114620044508f5b110e01345a985110a0605bc163835d229505be0da8171156105465b3851b001e054457e8b73078e2dac2878c77229503be0b78027105a2d240778b6b0a0e146403f83451142228c443880103022da41128161061713145b5850710260d442378842844b2dac00788431025060652b927f26b20584a658b53095e06041f88ab082df009c4168b4916da012c0b78b69044a0d1c0b0422596da2da42628a57001e2bf42e6822516d61e1c28189f516a64ecc83080c7013e016c4a28ab0844b146c4e8416f94ae26145b58507044a01b4257804d00a62d4c45088a305120bd44438f5b10020b1c01f945528ba06d4374819b05fe2ac40d3816e858f0bd41448b6b0a0e2bf4421896d00de1b2c30685112422113c21f4225930a295c0078afd108605445b9898516d6141c1a28f1b1142229445187011eb61fc4400896d0f2e1b2c30682c7018e0892163c4bb00b62ac417c85e90eee13245108b5e844b1b2c25d94710b9a14446f1810f02460b949b8842b07c62ac4843841908360be421691872871056e00f8b9681231b1c14a4027804e20b4112809102b5081e3c493d5040e271a15dc4af1dad024652f800f02c2024415d8b9f282603f425786591742154c28384b68577003c0b084af0a2e19645d085070a5a227c257902f26b2195c9918b8d01a21c04462415b804e20b4112815b0cb22e7c846865909222e820adc225004e20b45848a5f24fe40bc9ac81610cae2e34257815a85671ccc7ea4225804e20b4112427b871e454c62d42459c9a3b1423a8ee0803b00748d683b8844b297c4958ba2841b133ca7041d58bba512a0bfc1190e2611ea0adc33502b502ce2168912808f0c2c44f402783aa20b402380270166003c817932325d2169c10385808167009c13c80b282b3031c256409b8a261e2405c809b135603f486b89fb190e04ea059c527205e4c8c97485a70c0e1604a268015097614441a68ed6804f056401380b308ae01fa059c51701de02cc5408a4b13a229fa059c4af08ca149c3c480d101660a2403f8511089e13fc95080a7028e04242238737264502ce25780b300fd056e0fc851901a2420492e883109b225d20acc0ef00da12ec24c80150b1a009c28185190a5a22847ad80b31502292c4e98a7e8167140c28c852d11462004a6585111bc60b1c25c8075014e051c05980fd0f1204dc087909d1d6e435c15993cb283607bc29f862d083617ac1b640b38f121e0ca0586a10832506c4fd90d703e1009e0ac80b3095e145c07780271502056c53f402781660564257846501a20834162817f099a084418f88030f06502c99186a11c423cb473d83891e564e8c2b58e99004e3a6a106c4af08ca0c04266820d0f063aaa106c3011dd5056e03f8507282614b407e84b682b302cc257851701de140c29688a11eb6207c0ac8a811496533453f415980f60b1a059c0ef00da163424c82770a6d011e0ea882d02b20be4023820d01660814a6585190a0611940ef852d114a1fc40ba815b14fa01fc33489870576030ca09860d0489056e29382c722ea01d405381f1205e47e485f88ff0d0d02ce1068465008e02cc2938279095e056c207815b04f21e24112827b034e513439690972775103e2578465058a532c112415b9502292c0ad8a7c844b034417c831f00ea379426584351d8d083617c80470166149c036858d08aa005424c942f0b9a1cac13c8de30a22532c207891902460524172842b210e08341f186870832106c8fc8435077607ca0acc1d50a4e056441680470166089422a8a6915760344257805a82b30bd4396815888ab01b42c6849904f72c4c53488670faa2f22112c82d03aa089413d85170a0601fc25781190a5a504c22d88a284f7145c023827b0166060c0c882c529963a4a112c1d5105a011c059927f00d9060e5568ad1078e2b52023c0ef24fe4d6403694cb0302011c5348bc9157612bc03d8507058d060620e86f10bb614fc9ac927f0a4e0be40b6817d044a1d4415e814303da07c42658e5d1b2e502c9bd93c12139011e93f93230e024d64a6580ef00da) (ReplayFast.packedGroup 6 0x94432986ad079e4c3c15a8411035a0c12018cc3724be429a016c015004a0bd414b802700560304016808f11a6179c21682f32052167437481b31b1240f472e8de312c213cc364876707820d54798402d852e009c04d8161005a132c15d402d9bc60a5c013809b002a00ac06085e72052497c0188072804b0a5c013802b01820054996809b1bc600b40f28653004a023c04485e7085a019403186f10dd20dac4584025852e009c04d802509963152012c297004e005401580c1008e378c0f28653005a026c99685e7085a018c37886e906d61ab401282b5077234ac12881ad0925009614b8027002a00ac99680c1008e026c6f1802d03ca194c2f3806302c20d5401240638ee6159404c8189289250e4146836b1f2a1d32012c5170a0614b444f8f59036a10b42f386f10dd20dac356802512f5011e0318015005626140368ecf085a011a039c3551dae30d47674063852e026c013405d8a2e140c1aa852d115621741a18abb009a2b5a023c4cb095e3aaa015c01500564c8c14b8027201e40bc0db91790de249fc293804705f205f40b6877b021604242658961287a0b72023c02b052e009c8178681002a403c9ac8789130a378c031804704fa09541174047802a4c8c14b8027201e40bc0db91790e0249fc9ac878901ea01747bc804680c7035c06c826109250176991909d27ce0b9c16d404780da145c2818355030614b444f888f25f204645558ac5069e2b0a015c297004e0054015802d8512280485c845280570fa400a8297004e00ac17c8de3008e09f410882030186504c08482b721ae11440c98cc1196235c404a802d0ade01740b94047852e009c04d8161002a00ac25780470ede3b5a023c015130a00ac17c8297004e026c0b08073095e018c6f1804728ee00c416d825d186d01ce101823a808f00ac0238297004e194c04d81611bc6005417c8985095e01cc2ad80630062448403284e70489018e28b850300c614b2039c01500560a5c013809b02c2011c6f182f9054e455c0c4925f2172150429e80990ee2132c03983e5029e0544888866c80e70eb4341826b232e0912031c8ab10ba145c1a18182808f0a5c013809b02c200543b682ba80633b642248da680570a5c013802b0062080c13780c31f1500c60158015130a0a5c013809b1bc600c402385ed0bae178c265836d0eea1d341468a7906320afa023c02b052e009c6f180310ea2114432985650342005404d8161095e145c288877b0ee6132c380912d04da0c6c15f814100e6043c023808c806300544c28297004e00ac04d8161095e145c28886f10dd200c42f685d70eba1da4014819b089a0f8414582b101ee051c21581a1039500c600a86f1052e009c015809b02c212bc6f180630062035c06c825308e6163c24940318dd2026c01887791c4a1d34a5985ad1e86108479140318ca61ba43788de3013626143af84cb0126068c01840938862066c3c690b909260abca1e40318996151ca8d809300620f141df81bc812707c40008fe5064209542d983ad1de1018e00a86e90de20a5c013802b013605842578de300c6035c06c814908e6133c260858f064211340b7826104ba437476b875f00d70ecc2d94063802a1ba414b80270136018c3bc874d29665222031c297004e00544c280ef0dd21bc4288809b0996018c0f681f503460f141df897680c70a5c013809b0996129400a898501de1ba437880011fca11340c08075078a0efc1f2814f021e140c0b0851702e100ae00a8297004e026c6f1816100c6080c0619413261e03f44fd810926e611443068093005606b4155801904da0d5432b898700d5018e6f18511052e009c04d8015130a09f40f28063041a1dcc18582c704d1083604c944906360a34a59826880c70a5c013806303cb035c06c84730419018e14b8027002a1bc40c481e50dd21b2c13e8161044a053c27b834500c606b422682b107f10d1613e8297004e0994a7f80fd0afd079613e8161052e009c087814927da0794a7f430b86363784a2442c78b3e1a64441912d0d061dd41e183bd0a650aae2ea88830b4a09b2035c867023201aa039c14f00e613d41d683a7082901ae2578867009a01ac60b41e581fa12bc281899900a507467f2844c837b0f940a740258172378c13982710fb60ad434e81e4802b01fc14b8027004a0aac1398015058e0a5c01380250556378c00a8465099a12ec6ae827104820a248308feb0412094c750846d037a389402b81d11e621a3c21690ad0d561aa48ee8dd31e7a3d0479181c1072e28a20e8ce5b08ca3d1c0e884751f9a3c8a0dec497051254740de42c786020b1a179c42d0b3a0ad40598bac859319ec3054225a5e20c6c10482c90981018e031915125e24394a7f41e582820b24a7f8f95099d06f623994e0804b01fc14b80270556009412980d901ae005423284cd097635746f18492804b01fc155801508ca0a5c0138025205e4c8c12a86810b010096155801508ca0a5c0138653037a125c3a3802483973d1c11288c1162a2f441e38bd2806307740f18e46804b06ec3298de307d2119426684bb1c4a00c472d81cb044a00940a08e3f1dee04ac0f18dd2804b37f4260802500ca374a018cd5d0ca6125c28883e9006205040f283fd1e6107960a58d9701ee11c2018ce250376051c6fe81091fea4fcc6e98f231dee00940f28030837b))) (q (ReplayFast.packedGroup 6 0x2a0464e818d0f36292c30686430c620d7c17f8a41033e002c17b8313091222d2029c645001a014c025948d1839014e029800d0096009c60b8c1d193a272c595832900ca2f2c14084bb020e14c445088a3104220dc40082a3053e2f0436586d3022a04443cd860d130e138432d866102cd0196006802700ce058428c8065010203bc56b406580ce058400693b3018e012c0138c9d1656306c15c80650aea4a82033c76b07d90196194800d182e009c262912b1142228c9a4883710021f3436581370eae0a8c4d4810f0e0209fc5708ad680a70034541400b85ee002c5ef927c804f01e4029851b004e2af4969405380ce014c0324077886e1c9a033c44b00f201dc2c6827900a6003434480270a06057c033407980a600344168b6c80ef01e403b84af001a1a24029802704f214c4455885d25a6019e0338edc80f301dc006804b00a6009c99583ed11561b2c42e8f9325a6019203bc4af001a014c7378b6c80cf19945b340538986009c322802700a6112c28c807880a701fc0068053105a3072029c027052e003434485030976014c2c6818d04f201dc60b832300cd01de0068531114a22ac3f8885d00d22cac33484df22ea08647384053820e0034025843b0afe262c28184af001a014c45088a5114622ac4108887119e200442e8069182e2cac083857f08ba07e419486cb0da601dc3cd860d09c20874349865d0cc604dc089818a80ff009c28c807e80f3003403c8c1c80ff0034541807986622afa033c51912210196013864516d50036032800d265a009a021c1691f31003600a882d00ca2e740068ba100f201fc2a68b090b1a003c2a988a5119e12bc021817c801b01945ce807900fe019428c8beb173e143c52f8789193a063458484c52256227c45288a30b823f2c3f88801156a00345cc8159028e03f403382fd026e043c84e80890c1a190c1ee898681133214757930521b5019e9d9812500ce031c26980e500ea0652006c06517d62e7c89588a5119e1fc44508887113e223c28c850317d62e7c293843b02e22e340068c850d964a2c07e81a3135501fe032815a80f301940134073a6b22f54991872303410196416806524fe0292032c161014a196429381ad03be0194044932d205e494499186570e0201e2032c0a50cb2140c28b852d1146200445288cf113e3f2c45081ad0a4e0a5c347807f019a010c039843b13862ca41f680ef020e1b4c3718ad503660f5c1f181b50a2e149c396902f00ca27c40b9865704fe043c0118693084e108c3de860f0196085a021c7892826030c1018fed021a010c11e860d0c8e18d434983b5277d033603f851100e6041c28185170a5a229446787f11142221c44f8fcb0f122dac21d845d06b203320d9c6590a2e022403f85030a5a228c40088a5119e1fc44508887020e11741ac81b3036b08c45e441b38a2240bc32b86930c1a106c0d1c0bf034506b60398a80801b183432186310d26195c00641a3814e02e418b80e2832b1cfc1e4819f032a2b8c33f81ef05220812052c6590149019e09293b3018e019a0acc0a7017e02e40ac80e2832b1e2439f825f0791029632280a5183206548158be7001e0cbc23b41959832065462b40a592ae13140d1902b1792003c0528b28834705ec6044173851e0a1a052c531114220dc05240cd8cd245d40b98693014e0f5c306947d09fd01de03b80cd063d0686293820683270bdc09282b28313407494f8a0a830b1be40c281468307034470c40c5912e0b7a03cc06d0306141c2578079098e2284443818880f312bc28b811903260cd426380c5113e228c0658841111e200416a847b08fa0fc409c844100f22d720c9c1190502064a0c1c51716d62f240688335095e04640c141939f7a4be20c1c1831ed5061e0c391e10849062607c8bc88307211c42487cf112250120c0c389264505fe394933482fb1954266824282f7145c4f785030db6441491940638a16018a015c4a7005505ce28c93a082e312d40bf416f837609ea032c2f700c905b6191930c816718e40594151894a0c7207cc50b0585037e25d80de81ef009c5a6409181f2024207ac503061903be281834881d71e2c33940c18ba607d204cc1651cd9024e5068ed2811b0ca40b2930c81170d2ca234089982a01ce2aa932a80cb1cb4a4140638dc2485c82a846280bb14f40ea404785da49f4177901b0356230c838819a80632c940758b2a805b1aa4942402b8a064cac21d91068053074c4d5402584ae06a44d3401580fe00540158985052e009c01285e905f209cc01680290136378c26580310116036416481a103da05f4023877a8063378c17c938903ea07cc0d181a10062011e37481d0805b0a5c013802b004a09cc00a82f9005a021404380310dd20bca018c75113ca1592016c27305f217a46f29389030207d40d0800102f605bc32984cf0aca1ba42264025852e009c01580c1002a4cb401282f5005a011c04788d30bce10b404d8de302c239747fb80890062017425789611cf601940318f3d037e3a82031c4f3085a179c3b68767077e1b241f2869d0b660ad2023c02d002a009417a8297004e00ac99680470052026c0b084cb00ba12bc6e980631e7a1aac79840638382070c7508e81054e3faa023c02d002a009417a8297004e00ac0608985265a179c216809b00da01742888de30062004c12b82591f9a) (q (ReplayFast.packedGroup 6 0x7e17b801e862f10146c3839f072a3c72093c7330bc20dec3bc90e707a20bdc09394dc862712a428f870b24ad0c3619992708617111408643058aa2085a00ec6d50a16237a00cc01d22a6006217cc1d902ca0832048c09106410bce0e982af22f603da176c18902ce21440be419b924e066a174c1bd124e074a173c04d042e4c5c11e94130fca0b6c16ec5510b250b6e9d9800913390b5e2bb857d0d6d075e0eb82d68017002c1fa42d580161022164c00b0ff901c60058070858f002c48642c380160d4a15fc00b23510aee00593f88573002c4a542b78016285215ac00b12350ace0058a6a8563002c52c42af80162c02155c00b17090a9e0058966853f002c54d429980163182148c00b18890a3e0058a7a851b002c621428b8016279a143c00b151d09ee0058b5884f3002c5c8426f80162f5a136c00b179d09a60058bc284bf002c5f0425980162f8a128c00b17c9093e0058c20848b002c60142438016314a11ec00b182108ee0058bf8846f002c5f642318016303a117c00b12fd08960058b0c8447002c5d4421d8016298210bc00b173508360058bb2840f002c5da420580162eda0fdc00b14a107a60058b1683cf002c5a041e580162cca0efc00b164507660058b3e83ab002c55c41d380162aca0e8c00b155d072e0058ac08387002c56741c180162bba0dfc00b15e106f60058ae4836f002c52141b580162b6a0d9c00b15d906c60058a9c835b002c54f41a380162dda0d0c00b16c9066e0058b82832b002c617418b8016304a0c4c00b188d05f60058c6482f7002c631417380162a820b8c00b170d059e0058b4282bf002c618415b8016307a0acc00b185905460058a84826b002c5d3411b80162dba08bc00b165d045631d93cc8223195472040f586d610c413440ef801631146328f6d170902d600580b4819b002c5db921718c902d65869217168102a60058b2318222fe49348b64814b002c59195151821027621683e68133101c0a88e1b03cd025e0058c0f0db62e6a044c00b0caa0fda040c00b1646093c5cd407f8016234203cc1e902d208da037c00b14c2485c54f406780162ed45f18aef06460ba2030c00b06e9016e005811a80b30cbc195833d167a136c21e40478a264d2494292a5013a011a029c00b12b1013600580608097002c5eb9269162d011e35f82de805709d454640278962527200ac00b0029006e00587f4802b0e0458b400f8016046c53d400d810a07ba005c4bb00561f7c25d80670056146c006804b004e003c3f2800b002a016400d816112f22c245d0908d0a0627bc409806f114222944518b9f0c42184c7ad87f110023dfc3678047171a0cdc2098dc10cde014c44a8b9500fa288409d80cf01960414456404780ce002c013800f002a4ecc21c8046803700ac026805900ce146c006804b004e003c3f2800b002a25e45848ba1211a2e344f7806f10262294451801b0c42184c5cf87f110021c6438a889508722ad403d805b0c46033c06580ad0f8a044c24f4059801a012ca46800e808f031c02d8ab480570034025800f001600545d1948d13922eea007c4bb1cde003a00fc19f0bda07c4a1e808708da21fc010400f8976019c00a800b004e01e428d89ef1146200445287f11142221c006804b0a22007c5ce89790a0600ac5d083c71612163400780c32826013421d817d01fa00445c6845d091a2ad4a6e8d8100f635d409a8095005e045c0898059016900ae00a800b173a009c03c851b13de227c7ac800d009600ac0238995171900ae033801500162e74013800d00963274584850312f201e428d89ef114a233c288801f02c219941f991410d2a1c6438a860d0c1e185c44a879b10ca1b2c2bf802b01fa04149778147014e062203cc00d1745019e005801514bd002e416800a80cb11b40d58f9d0cce0bc2018c07b0061014e347838b00c900c60b28d9080171914013800d0096002c3f2868f00a6146c018844b13862f242818b29009a0cdc14089f50976041c4f7832918123b2c6e08c191142228c41b880115020a8ca7e866b0dc62fcc032ca19085a13242f38f2a8063009c00580530a36005401884bb020e27bc4518801150251e456a8273087206c493c4031801a012ca46800b80ce002c02980790b1a05840188c1500ca2f22018c4bb001a014c28d89ef113e3d640188bcd0652146c4f788a3100222944da8bc5066e0a045e085031d96370407a810f022a0444337866b0e2e51c40b380c707be07ec054809680f3019c0298d831792219c281837880cf002c029851b002a0034025802700ce16340b093b3018e011c60a850316520ca433289972282403410c830f01e9011e9d980d9024a144403c8733008e128496290e70ea6088c221842b13563feca3e84150c8618c42f8843480f314449a4928521fe4a9432181d90df60a4414c889680cf002c029851b002a11942578067182a140c0be852f07da03bc44f88a50d962b547ac88cf05ee19947d086950e0216d43b9400b8016014c53e8a6900cb0cdc28184bb0cca3b2a005c00b00a60054013800d00960194006804b0a222a0464e8a4b0252063425d873301024ecc0928a4104fa011c250809880cb00342888a8114fa04a49a492850a4a43fc95286430d06066c80c83fb0d7d002e0298d8314d20054006804b004e05ec1f6932b14fe1b2c4508821106e) (ReplayFast.packedGroup 6 0x3af206fc113050603fc22087bc81bb24040d040c1864e0cb40ef409b8f1e013414782b3064e0cbc19d885310aa3d644478f5b018203740b991c700da25ac1588a11013607ec921828681bb49fc03693230232147413340c1809a022e14782b3065e2bac0d84053862a062a00ac01504f1008e0af8159046e264c136401b82da3e1c5174007853e008c003828f26921b2c32c82b3065e006c16394c12332087403f81070115006e32c81730a42014c90c81b1120a530442e801a80a712fc92b401ba19e0872003c023053e001c8cc801a807738340a48e4880370a7c01d83190cb2062c0ef826905020ca400d82e1291a4a149a4823b0c1a1b2c0588d83020e091419e923f02c2068411b92c10385006e14b818d04d219640ef851305fa014c0d080c104e6006a060c0810386381403d80d929ba3632029c269031608c438681f918cd00ee14f803b053e1964029406783b24df41464053857e433c42a948d250a4d2430686cb00a607a459c826e80a74d2436582bf0d7500ee026822504f2372c42c87f1291a4df4111401b850201340c686590316360c290816100a6036400d823105c252342f4867b027d006e19b874f0e1a0bf43d682d10085001e011829f2332008c003829f0a2605749a486cb0cb20134016820b00360b84a4680290ad203042b4804d031a1b2c01d87010ef2019c97b816100d60f3c7e68c9703e206fc0ea8d83039501ae2448ff700d5019e026806700fa16846d44067846e0b2413682bf00cd030617d84a1134209cc0f18339013208dc164826d00cf01fc352403b8ad23bbc397875f0b5a058418d803b059209b46c1815e80370a7c016804d0cb20bf4033801b0e8e3bba033c29f009a019c4d58525008e0a7a04ec28d033605ea033c04d005a4d240ae8067094a037c2928659013a122418580c1253643cc839849c81830c2c1d59073093502764a783d521e61d4c7fd4067a69201340a0852505fa19640ae8513018e1e1c033870121fe1fbc06084d301ba038c02294710916120c04e83ce81c71e1c1859073021a128c65083a7075a18f420b40dd89120ecc1858428818321e43a984890219028e051832080cf004472b8ef51be203746d791391ddd002e06881a0800f196414f8007018e0134005816100ce09a413c81e904a20afc867933f10aa097c41082e1291a4a14325826f0c1a2dc413d406782c20464033871d02ce08140c59349064a0a0415f86cb0bf9019e033874705fa3ad2033c18d0bd20b84a4693490c96019c72587610491019e63a81af20e626aa005c51302c201340c682fb1cd6020415f807f0676214c420800b00f6366c01494dc8017072c0ea8579037d001e06380070a26019ca38812327da53740fb804d031a013417d8d0119fe39ac6cd808100f60afc03f833b00164132033c04d031a0bec06882f2800f0a7c06380530a4a0134003814e805352340088028800f0a7c091811f000e0b943c39349021a466c7bd89aa800f06343c380070912019c17e82e12692151c1a340678182010a029c5250f0e192ca38811f009a144c170818d05fa014c256848903ea100c07a854f088613fca4683e680a7144c3c38209064203ac14a404383d607b42448a1280470a7c12c82b7047a0cbc0d68053040e0c8c140835f0486019c0be831f06d6090407180c7019e032ca38810f0246047c02181e701da372c3c981c110a6215438d827310820b3c0c7819904ca20640fb82090fc212b409e80230f89010e1388203054605a49f6804304ca089c34d81cf1bcd038e11e81ad00a6081c191817d0a420a64140832f06da079c0768dcb0382214c42c82730bd23d643f88a21032a132407186b50cae1ec43808107066a1dc2071c42d01c602c4148436d835a08f413882031db6070497d836d0cae08ac3d2429982fa08f449e829886db08f40be852100a613e4103436b82fa08f44b582aa80cf08f40d6805324fe0bf48179323265a195c33a87010556532c37b80d100ce0da44fb81e686bf360c0be89af26450d7643a8cea853f016c14f42a384e23f4a122c10705020a8c41a8fcb0535003e288800f047a0a3c02682170696154490b824511d63d6405283b70342414c815818a86b31434921885f03b10d56112924304450d36195903b0f2e1b5c286828c863b195418e418580b606b20b7c107095651e2076c34310b21fc49a78291009a081c0b2821100f606ec31180e5014e025405680c701a2033c20f80ed103a21b2076c51100f606ec10381c9038a16d42c8818f01da0bec0b7827d085a06141a640ed85560adc162805b06a64ecc0ce842d247a058440a819502fa147c3e0837309660a0c07f8113088211e4076889286a708f402682070646016c1ae827306aa0d0c1ac835310b2031c3f88a21032a17ac35a435d80b6013411e83b703ce081c0e0816500f60c0c1a18859103a07240e285b50033063c00c4359a5220d5632b867d2a1e05f2115c17704560e0a1a9d2ff2522079c06388cb0fe601f40588195085a0a421a8ceab073a38ba1a7ced112163b021a6c1bb14650d2e10b823d276209a219cc34b03420ce40c5434b86660cc40b84349826a08dc0af894903290d1e8cd918c868b0b5490f433d854631eca7e43358d960f6a18fc7810efe05f201ec325007a0cfa18ec2d51d650c6e7718eeb07323bb218cc04d042d)))) (q (q (ReplayFast.packedGroup 6 0x4cb40098161099a01041bb8092808308940ec8167100a077a01fc03701ae036400980050f0e144ca46818d135605ac0a684ff01e6008424493490d7e4a9437d82df0806362c0f781d106063aba01bc78f0d1e001c0098005029e13ac014839b0be609aa014c0010352067ca6e83030815009ea468568803f13fc050814e803b0f3c2438022800b0134000c00103620a3c00e81730666001457581ac800b00040d88005004e12fc147801d02e60ccc29082890f0e41849a486cb0626495c0b087012766049404f916905e224c4a01401d800206c425f8659000206c414781ad28220072000c00526b20a3c0b9802700021b2c37781ad0a16317a000c28f02e600041588027000a00fc4cf81fa8003009c00282f5051242e42298539004e001417a8289057a000410d8565024223a2002c28f005204a4020889310ba001400f81ac805300dc93f8028808300a4a0882b3023214747c14037800a022c0d6402982e600a414f8005035a026c0134029851e1eac00281ad051e007e49d82b2800b1e3c00380050a263f1c0b9860d245e0a3a002c027298206c43c78007051e0acc28985270052007c0028147021604244b084bf021e324c09b4005804e53040d8828f065e0014094939b1002215c7a44005814e149c0028026803f00a415985130f1e001c0138527051e0cbc07e8147014e007c0b0800581760a1c284800503f64cf430e8bdb10a900162e68005048d007e01394c103620acc1478513005203f425f8147014e0cbc3c3846502321c4c266801f0d9611643d0860d1afe00dc78a8ee51ca647142f98301029221147eb8857267a07ea01bc02704fe0c1c7bc82c1288e07ec0b188551042087a014c2b30f1e001c01394c103620a3c15894cb00520d0c42b87cd097e0414080928d0686215c4008859119e214c41582b50cd2247c01b80c701aa034c84e8003021e1f5c09c8f91010500de334832f0496080412681ff02aa16e47a540298a26009ca6081b1051e0d0c42b87cd1002214c415832f0f0e19a425f81370276043c03a909d018e2ba4125824d03f60b340c881f70eb21d5c03883210b6a1b2c0ba884d0f4207c411993e4804f0a3c10e8029004e0a7c48091990359009e147821d0646009c0b98333067e009c0b987ab051d009e10e828f020e00a41088323004e058401b885510ae20dc44388010f9a49fc0d886db097e16541f581b902760a9409b85bb009e202201bc343051d009e347821d051e041c01482110646154425581ad00e606c436d81b9036e009ca2380690566038415840278db610ec42a8857106e221c3e682a508c2117c01385091f7500a6147821d064600dc094802902e60ccc40b833f0362214c42a8f591eb601bc00986c3053d00de10e828f020e0c8c0148173066600dc020833f10aa20dc3c781fb0a424afc18686650e020a7c0038013024a06c436d8a9724c209fc57081b6808300a40b9828f043a25240d640298052010414f81fb043a1b8430d828f26ee4122020d32d006f07ec158828f0aae214c7ac905302e60a3c2ab88551eb6196403740298cb206b2011c237006e057c19982c90646433c4298f59008205644028029049e008c8298521024a4ecc08d87ad06de0e1438092b8808300dc0a8804d0082004c1a44041859200dc0af83231ea20a7a014c74f02a200a409a830305fa0c8c01b815f00b62014969824f10a63d6409285212a1e414c186865702361c040cf827320f500de0148659026a24040ca4029809a054200fc75711ba071c47240138f1e1a3c00393490d964a1431f82cb0dfe00dc009817303f608740db828f06660ca41564013a50a18f4165863f0052144c01b94dd26921b9c365837f05c218dc31582ff0c1a038c03f8013003e08940f281070a1207444b8807b111a36e46d7923306b61db40b08127022d00de16592850c7e00a417085cf031a18dc31582ff00820bdc0c981a70ef2010c0f8806b0995007e942863f0596183431e82e126921b2c071807f031a144c31586ff0f0e03d40c482230666433c08380eb10aa215c1ed80a7104220dc400827f028e00dca7e83210fde06f40ad801f041d03d605880f506220c3c1998221040a208c08388390b2d038e10b81df04760ca428480b101c6208c9238357034210e40e140e3820e20e444492612466070c0c981608027004c07140f586ba4b92075d0cf16622152071d2850c7e0b2c03f863d26921b2c30686ff2a1e038a009d2850c7e0b2c03f863d00524d2436582e1031a144c31b862b05fe183437f80e30f4e004c11281e5219e041c284885510ae221c400923329fa058408b84c9024a1a12009d33d10aa20dc00980a70162051c11180fd24c20f6c0de827f034e0baa009d33d10aa173c6358b3101ee10e40d594dd00260752071c20502ce06240588b20808301042e782e080834a143c7868f000e1a7431f863d00820b2c18480e30ad2144c0c6802905c212842d585a9008653741e740e38f1e1a3c00386370c560bfc265851305c212842d5812505dd01063c7868f000e0b2c37f80f5250a18dc31e863f0c561a741b3804105fe1dc43bc86e701d60bdc1c38187011e038c6c581b481eb0c2407a8235079636fc94240f58b520b82020c78f0d1e001c31585ef05fe0102071c0e312460d3a075c6ed138900f6199803c81c70dc41a7838d0726) (q (ReplayFast.packedGroup 6 0x360018005085a0084006802d0f060ce4025803303460a44a7981888097433c19d8327040d00ce000885310b23f2c3f88041053600cc155404182e24f0c0df4033800a021a006c42d000200140018021006606f40d1800d00f64f5a019c003000a10b40008021006601ec0ea81d306460cc419d88531f96210414d81bf0cb24c8c0e087010a1a32540d9935924fe072c10981608067000c2168001004200cc6488d9b000235dc06580cf01a20102019c003085a000401089db0066032c06780d11d6e0106153800501ee000417d83032766004c9ac816105560ce40b8850d219e317c8c186c110aa1b4436f80d70e32184406f8895015e1f12019c8cb0001008600081c30476001410b807b0042002c0d080e50fda3f2c420829b03164c8c3c1870113da09a49ac87370e7a0c0c029896513b6366a010c001000a00840008033006900860168271004100d60e1800100f6340c6cd8041076e080c9028321006a51da020c2170386077c8a9917a80670bec18183b7002600860ef80811ebe08f2006c22300d2068a001c0030bd600042168033000a0104006802104e61fec2168001000600cc00285eb008200340108273048206ec34782c5033e0d4c1a1804b10aa07941128f5b06b1012e1a18ed91d264d4442a8591032e088c7ad868b069a22dc31080d28043008402581a326a20aaa025c55710b21fc402c88551eb601fc9a8835500961b5c146405994760a42025c55710aa3d6c429882b03f20cc43ca84d909aa0344939925d26ae0bb2010c1e503b208940f382af0a1a326a006c0050d1e1e3c3c39349005a001c365811d001a1a3c3c78021000d0106000868f03be08ec118821701620f643008007047a0104010c19f04e64a140108b2c808308ec0ef80a9034204747b6818a80670014009842d0002000c01981df0476085c11e80b107b21b8441d4033885a0004001803300261a3c00381e708724d6407740338006004c5878001085a1d3c2f581bb0d1e1dfc01982ed066638244298855106e21d47ad8355008200ac17b8ef91a523adc05d81570d461aa445c8efd1df6162c2af85fb115e1b441428b3d05421f84286821503c9010621680030666004c2f5813300da132402586cb0ee21c04020404b967a016428681e480831484186403380024cb49ac927f2646012c0b087011e92269442a8f5b06a900ae137848f03d100860c681ef213200a2006c00d0002027419c816105860c4c020818b02e202c4154400d831a144c9d981250a4a00242408731268a00844d5830b003d000e00282750bd6000c1018eb7039a00ac1324003800605040a2800d0006050405b80bd04ea0184048846d00660bdc1e28350812301843a7842d0002015c2168003028a050405b8275042217ac0dd868f1db2345c7198eb70176040c45c8ff1114e39cc206822903c21abc74690130296024427f406184ea4664030400d800602f413a85eb0f1247942939323001a494407a902e801b0b5432a8eb305fa0b8c0069078810b02140d0405781f203da001c05704ea17ac00080110fde000c6bc802b01b5000e13a8057028647942f580610fde004404d80010d1e0eec1e283af01920e9406d82f70005015e02b83bb078a09d4a8f40c9819209d434d823f03c23ada064d2fb040609d41158582810b03ec11d4033885a000404280130bd610e417b833903e6063c0198327068221547ad80cd010f53cc48080f6810b004c3478007052205f421c8079924e0aaa02bc2750002015c0638d7880af09d43138e1680a7043c272803a805705dc101845125f60a4c0158383191900ce11d80530341000e0428087042206ec0eb81e105fa39cc03c874f02a603a40808e911c2a3b0c75e805725e600cc40380030d1603248d54101817622e445b8ff10d164bcc7078eb91d1603448d540ff83a206f424781c081f7249c0c540f98446249c102400d845a08a407c81a5001903e6837893901f503d634f869b264619e4a65841d24fe05e41b4909103de0eec2c340eb82de4c2407c4039811e36a201ac03500724eb2071cde70001006e0f280e301d609bc002832f064e1dfc3a782230dae0a0419f8adf0036214c42a84d509b6058c420884b1eb625bc0fb834d03121834000823900b609d49918271037a1c044f681a281d7038c0f28001064e03ac9c881a281d70edc02d40e383ca000402d919905210386155905302f9035e028834281ab0e2c2e140d38716171a062c38b06c102ee1c5853480470e8401140a18746008a04fc4b300450176216805c813709d408a40998026016a049c90103a9022e25e80228107016c000407d8b3613fa039c07d0045012e025827a80e343fc1f3406f872201bc09681311b0901be71c8e2b025e35f2035c09907aa008a027c373004501360a493ec80870be40d9403f87a60c5c01140379ebe08ea014d32d0f1e1a3c0038013000a1e1c289948d004e00a43cd804302ba00b41398303006e4ecc09280d901ae095ca6e82ef003a43fc1f38494806f00040b082c30fd60102014c005002600a4016827306063bc2014c6370a261e3c3478007002600143c38001007e00dc477802906422cb41048de7091211b201fc78f0d1e001c0a4803f04ba06ac0624043935600140c6878f0d1e001c3c3800100864ecc092803f1262067c75781fd27d60742021c005031a) (ReplayFast.packedGroup 6 0x7c00c87a3000239cc040807f0022029c0308333001a0cec03d80508023002c28881470106002c00d802100221fbc0fe836520e6043400f801900021444a468031241e106427e80391bce036c7f6826100b2179c011403984ee3fb4129814e80630d9408680f301e207f48398363000218b4019803109ee053460580e31fd600e417d87b280730bfc17840319aa60ffa010c0fd0032002c20b80210c7207f4018841d2816008a018c00b291a006400f87a3003600cc01885e709ba1324739801d1f9a02040308d8b001900c6005948d0066006400f87a300360004353806b094a13240b080370072059c1028031037d00e603f83330676215c4009479001900de0e18039042d00ce18180888043007c00580190f46000413e8e73010207f46d080210132008e1818ea88043061403d8092803f006400580c3003e105c3208082803f002c00c801b28260d948398ffb01061f944fe93bd029d006e005801b000201cc04780191b520c0c17d80832826030c0008511291a1f9432089fd26b20b9c19c911d082e012c022885908da1fc4a2f401b801600643d18e7b003609f413b8081003e0ccc9968060803f0004005801b04fa09dc040948d00e6023c00c804b1b52216417d87f101ca031c9d98161009e00fc6de401b80320004039808f1b410066000801900e6023c6d38001001600640478073003652343c186a3003e0ce413b941301fa0084025885910ae1fc440080e50276031c04f816127660bec6d84021831606843388dad05ce0bea00fc00100160064039801b291a1f9400f81c3042e08f40ef81070dc2022c6bd9260803f000400c808f00e6232c6d880c705f64ecc0b0809f0996374a00dc4350033000c041400d83aa25240e0400b800a006400593b3018e000400d807513b651dc244800d00b60edc46580368037020c00c800b004200f401183031d5200cc69581250a4a006c289802726920074035847f090a007c038401b80460c0c0058021007a00649d980c700020034716801a8067000402d815d0111008e010803d0066008a01ec003086500ce2f380828047002c00c802109921ccc3a9812500d63fec0374021800201cc2178468801700040b0802100f6002c1818023011e027c2688daa8047002c181808300063bc2005c001004201ec0b080190016085c1118023010608bc3a7868f00264d6410382050a1a0c9c19991831c1200f438a87190ae6317c36088590bf6187c40e853b115e1f2445c84ab01aa288c14e81c88047088c000807b013e020c0099359040e081428683332306382436080d710b2215c1f788711002008c23a80328017020c00580010042058400980eb0521002e01081610032002c041403981d608f2005c013006a002c000403586460cac11e400ba6b2004c03d80350686232c06b8855015602c40578f5b01be00e41db81e70572059c286800b298a18448c18719143e033c3e3403980264d641a188590fe2215406f807b01ae02bc05588cb008201e4286800b0c220d0c42a8f5b298a187c36891830e3253cc06782a7149d00d611e800b0c4a077c1db8084801701ec286879711e623dc3f8885d269e03941a181df076e002a010c1610106070c00d81c10cb2004c0df933f0365006e0de81d503860064286801b26b206cc1a18f7310bd006e0de81c3003200040df935103a20edc174401985f6020c34780070f1e00640e181d5037a072c19783430a1a214c42a8c95108221d40d9801b02c215e44d29411037d006e000927f005a03fc0df802105d1006604182fb000201ec016803900320bec000807b005a01a434780071b524f845d880dd01ed006600c823b00020bec041807b00d2088c1a18855106e1a3c003801b03ca1b84046401b803200d4292800100f6020c17d821104e2080c00d8d031b360134469837c8033000417d808300f600d4034868f000e1434120802d000201ec3c78ea91b5209c404780c1006e42248a9832f288e37b473d88590162089464a804324fe0062034c02d0d1e001c000826f1d5236a4043806904e221ec0f48015105252f2043c00104f6276c0c14035800201ec041868f000e1e3c17d8161005a00d403682bb009621643f88087274a09ea043c02d000201ec08c8da92222393a036c2690016046470c81491c9d00d6016868f000e0004036803504e200da036d32d0d1e001c3c7877f057e012c429885510ae3d6443a880100d20fc48e38189040a14344d283d90a3a347423340698d1e001c010802a806f077c040803680c3059c0df81650409006e264801a80b31ac4764829e80a71b5c302403f9fba47748988fe91f39005e1e68017007d00ee05184fe8067027c0398138805b000c217402184e23aa200dc23b00360a32006c23d1db60702001c003000a00340168021076e0b62010c02d001a000c002842d0042004c94283030d363ac40148141211238bc6cd88e302560eb4019803a8043000c002802d04c610b40018021001a4cb41a18859048200662f3801880671084753402d801a4cb421680030042003413886ab005a09044368019800a00043f8881d10ee03fc03d80e501ce031c04a801905f60b149d98161006603b405880ad0516088c0c48165019e38248c181c510aa1c640ce80df152900ce11281e71292059a00cc01926ee02d200cc07b0162088c0b280190389))) (q (ReplayFast.packedGroup 5 0x7600584390342000417381df03f249ca00cc00d000a025c083801d022252344d5823b0a1200642928046803b002c0dd800d046212fc0028097020e00440c5868f028200741f4948d006a08f432a83450a16018c8de80531c02134c2b1802f018a1c247db80d2803b05040068015000a000411d850900320b6c1db801b014900660068005012e041c0b093330031006e1db8028801b002c480801500220d0c4298f59001a004c21c80e0801b0d0c42b880110a63d640058107120200540028001002200649d980c700365234006802d04ea0edc16d8e3080370d4c070400d8a4a0d0c42b87cd100221643f88855106e041c0008787291a009c289802d00ce2a5c25f83eb04fe04ec2da800d00ea007423f806a8033002c002800106ee133409d834500ea01cc01380031f7d0056008868f000e005400c868f2762001a00cc94904a1005ea7980f68023004481585270022494400286590caa0b5400584cd06ee3bcc00b8207020e38f40a08ed51bf609d4a0581db03ce3cfc10c8e7e802f0584293801124a2001400b82dd041a2bac56e83310e02245c07b4017800a0c140b04011800a1a3c003878f002200640059323083a45e429f8541265a532c0c0817f02c2000400d86cb002e0da43bd84a50996000c00f80750042008c31c81dd26f50086060806d05760cec42a885710ea20049b6802a803f00740f8866d2321005e0059323083a45e40c0817f265a287400b8073013e007c6e9401b800a1a3c003878f002200640059323083a45e40c0817f265a0584000801b21222874010801780064acc1e5805d002e078c16b402180e6027c6e8801f8762381c63a909c8037001434780070f1e004400c800b264610748bc853f265a532c0bf816106d23bfc6c986290ebe1e0c4d6809f1dd5006617e84cd06ee0b549064011800a49fc0088015800a1a3c003878f069500463478007120208342d88278801b00ec03e400b800a002c00f800d04fa09dca46868f002202e405f814100321e8c00d80010a2200842f3803102c200dc019801500be096c12b80d9003a3f442d6806505f6001c64b8092802b00cc0058001003e003413e948d0a22006400d8011028202fc05c82770042179c0188161006e4cb43d1801508da053c27983e50b960ea434e80251f3900ce00f800b0002003413e948d0a22006400d8011028202fc05c82770042179c0188161006e4cb43d183630822005435682550091005603f8e7b00c204cc00a40318a4a132425682e512c2017c33b840100d50086005801f001a09f4a468032801b002c00d8083291a0034010802381661072010c303063900360058083291a) (q (ReplayFast.packedGroup 3 0x40028009040a08bc10b8333001606ec006800704f20c9c285800f15d60cfc56f85e910aa216442b86dd0d9e3d6c438880105a653cca87860d00ee03dc32b82730d62000c039808b02761164050400d80020014004800b042e004400682070026523410684bf005a015c139801b1d8e029c3f98f81099900360028009042e00441028333001a003e10b8aeb041900360028009042e0044102800b0872005a004c005002a003400c8013001e002c17b8439003a058409293b321d2002416d8731034a01540a3401d801a005400c8013047a002c21c81a100221b84285810703160004945888510563f2c00e829b0475) (ReplayFast.packedGroup 0 0x4180110d1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41037 : (runProg 6 (evenMask 217) (s41037,get4 s41037 0) p41037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [12] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [12] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h40 h42 h64 h72 h76 h78 h79 h80 h94 h95 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41037 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1057 29),Z4679,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1957,(R Z5724 u96 96),Z1957,Z1957⟩,⟨(R u113 Z2713 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3684,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1255 29),(R (R Z4857 u72 72) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z5993,Z2218,Z2218⟩,⟨Z2831,(R (R Z7551 u64 64) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z3884,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5426 u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2329,(R (R Z6451 u24 24) u28 28),Z2329,Z2329⟩,⟨Z2999,(R (R (R Z7732 u28 28) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z927,(R Z4450 u112 112),Z927,Z927⟩,⟨(R Z1812 u103 103),(R Z5577 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6767 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R Z4707 u112 112),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u39 Z1996 39),(R Z5774 u112 112),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2752,(R Z7145 u40 40),Z2752,Z2752⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1329 u28 28),(R (R Z4897 u72 72) u112 112),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2240,Z6052,Z2240,Z2240⟩,⟨Z2873,(R (R Z7617 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4032 u72 72) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R Z5458 u96 96),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6512 u28 28),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3023,Z7776,Z3023,Z3023⟩⟩,⟨⟨Z968,(R Z4516 u96 96),Z968,Z968⟩,⟨(R Z1840 u40 40),(R Z5606 u96 96),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2603 113),(R (R Z6821 u24 24) u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R (R Z4788 u72 72) u96 96),Z1148,Z1148⟩,⟨(R u45 Z2096 45),(R Z5807 u112 112),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2776,(R (R Z7291 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨Z292,Z3810,Z292,Z292⟩,⟨(R Z1358 u94 94),(R Z5358 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2259,(R (R Z6168 u64 64) u128 128),Z2259,Z2259⟩,⟨(R u113 Z2928 113),(R Z7653 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4308,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5501 u112 112),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6567 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3045,(R (R Z7826 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z999,(R Z4544 u96 96),Z999,Z999⟩,⟨Z1860,(R Z5657 u96 96),Z1860,Z1860⟩,⟨Z2648,Z6854,Z2648,Z2648⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z4833 u72 72) u112 112),Z1190,Z1190⟩,⟨(R u42 Z2160 42),(R Z5866 u112 112),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u39 Z2793 39),(R (R Z7397 u64 64) u128 128),(R u39 Z2793 39),(R u39 Z2793 39)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3861,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1395,Z5380,Z1395,Z1395⟩,⟨(R u45 Z2305 45),Z6268,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u42 Z2965 42),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4378 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,(R Z5533 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6657,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3082⟩,⟨⟨Z1029,Z4584,Z1029,Z1029⟩,⟨(R u109 Z1905 109),(R Z5699 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2668,(R Z6921 u28 28),Z2668,Z2668⟩,Z3366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),(R Z4694 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1965,(R Z5741 u96 96),Z1965,Z1965⟩,⟨(R u113 Z2726 113),(R Z7096 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3710,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1281 93),(R Z4866 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,Z6004,Z2223,Z2223⟩,⟨(R Z2837 u103 103),(R (R Z7567 u24 24) u28 28),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u78 Z491 78),Z3939,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1470 29),(R Z5432 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z6465 u24 24),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3004,(R (R Z7740 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨Z932,Z4466,Z932,Z932⟩,⟨(R Z1817 u103 103),Z5584,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,(R (R Z6778 u64 64) u128 128),Z2575,Z2575⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z4714,Z1127,Z1127⟩,⟨(R (R u39 Z2002 39) u40 40),Z5778,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨Z2757,(R (R Z7172 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z250,Z3763,Z250,Z250⟩,⟨Z1336,(R Z4903 u72 72),Z1336,Z1336⟩,⟨(R u42 Z2245 42),Z6073,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2882,(R (R (R Z7635 u24 24) u28 28) u40 40),Z2882,Z2882⟩⟩,⟨⟨(R Z562 u76 76),(R Z4046 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5462 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R (R Z6529 u28 28) u64 64) u128 128),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3030,(R (R Z7793 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨Z979,(R Z4531 u96 96),Z979,Z979⟩,⟨Z1847,(R Z5620 u112 112),Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R (R Z6831 u28 28) u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z87,Z3578,Z87,Z87⟩,⟨(R Z1170 u24 24),(R Z4798 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u42 Z2144 42),Z5812,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2780,(R (R Z7332 u24 24) u28 28),Z2780,Z2780⟩⟩,⟨⟨Z303,Z3823,Z303,Z303⟩,⟨Z1375,(R Z5363 u96 96),Z1375,Z1375⟩,⟨Z2276,(R Z6192 u28 28),Z2276,Z2276⟩,⟨Z2942,(R (R Z7661 u24 24) u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4336,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5510 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6596,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3049⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z4548 u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1864,(R Z5661 u96 96),Z1864,Z1864⟩,⟨Z2652,(R Z6858 u40 40),Z2652,Z2652⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1198 u95 95),(R (R Z4838 u72 72) u96 96),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2197,Z5886,Z2197,Z2197⟩,⟨(R u39 Z2797 39),(R (R Z7500 u64 64) u128 128),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z406,Z3868,Z406,Z406⟩,⟨(R Z1407 u95 95),Z5405,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u45 Z2312 45),(R (R Z6292 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2976,(R (R (R Z7704 u28 28) u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z901,(R Z4402 u112 112),Z901,Z901⟩,⟨(R Z1760 u106 106),(R Z5539 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),(R (R Z6688 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3092⟩,⟨⟨Z1035,(R Z4602 u112 112),Z1035,Z1035⟩,⟨Z1924,(R Z5708 u96 96),Z1924,Z1924⟩,⟨Z2672,(R Z6975 u24 24),Z2672,Z2672⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z4699 u112 112),Z1095,Z1095⟩,⟨Z1969,(R (R Z5745 u96 96) u112 112),Z1969,Z1969⟩,⟨Z2742,(R (R Z7110 u24 24) u40 40),Z2742,Z2742⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3722,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1293 93),(R Z4874 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,Z6016,Z2230,Z2230⟩,⟨Z2841,(R Z7572 u24 24),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4006 u72 72) u96 96),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1474 29),Z5442,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6484 u24 24),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3008,Z7748,Z3008,Z3008⟩⟩,⟨⟨Z941,(R Z4472 u96 96),Z941,Z941⟩,⟨Z1822,(R Z5593 u112 112),Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1134,Z4724,Z1134,Z1134⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5782 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2768,(R (R Z7230 u24 24) u40 40),Z2768,Z2768⟩⟩,⟨⟨Z263,Z3771,Z263,Z263⟩,⟨Z1343,(R Z5329 u96 96),Z1343,Z1343⟩,⟨Z2250,(R (R Z6100 u64 64) u128 128),Z2250,Z2250⟩,⟨Z2889,(R (R Z7639 u24 24) u28 28),Z2889,Z2889⟩⟩,⟨⟨(R u12 Z580 12),Z4275,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1555 29),Z5475,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6541,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3034,(R (R (R Z7802 u40 40) u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z983,(R (R Z4535 u96 96) u112 112),Z983,Z983⟩,⟨Z1852,(R Z5643 u112 112),Z1852,Z1852⟩,⟨(R u113 Z2617 113),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,(R (R Z4808 u72 72) u112 112),Z1175,Z1175⟩,⟨(R u42 Z2150 42),(R Z5854 u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2784,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u39 Z310 39),Z3830,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1382 u28 28),(R Z5369 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6208,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2953,(R Z7667 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z830,(R Z4352 u112 112),Z830,Z830⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),(R (R (R Z6627 u40 40) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3054⟩,⟨⟨Z1020,(R Z4552 u96 96),Z1020,Z1020⟩,⟨Z1868,Z5668,Z1868,Z1868⟩,⟨Z2660,Z6866,Z2660,Z2660⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1231,(R Z4847 u72 72),Z1231,Z1231⟩,⟨Z2204,Z5964,Z2204,Z2204⟩,⟨(R u39 Z2807 39),(R Z7508 u24 24),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1412 u95 95),(R Z5411 u112 112),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2316 109),(R Z6408 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2987,(R (R (R (R Z7711 u28 28) u40 40) u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨Z907,Z4412,Z907,Z907⟩,⟨Z1765,Z5547,Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R (R Z6708 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3099 u128 128)⟩,⟨⟨Z1039,Z4612,Z1039,Z1039⟩,⟨(R Z1945 u40 40),(R Z5714 u96 96),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2677,(R Z6990 u28 28),Z2677,Z2677⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z4703 u112 112),Z1114,Z1114⟩,⟨Z1974,(R Z5750 u96 96),Z1974,Z1974⟩,⟨Z2748,(R (R Z7120 u28 28) u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z3737,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R Z4893 u72 72),Z1316,Z1316⟩,⟨Z2236,(R (R Z6028 u64 64) u128 128),Z2236,Z2236⟩,⟨Z2867,(R Z7597 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z522 12),(R Z4027 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),Z5452,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6496 u28 28),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3016,(R (R Z7762 u64 64) u128 128),Z3016,Z3016⟩⟩,⟨⟨Z959,Z4504,Z959,Z959⟩,⟨Z1832,(R Z5602 u96 96),Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R (R Z6817 u64 64) u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u94 94),Z4731,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2083,(R Z5802 u112 112),Z2083,Z2083⟩,⟨Z2772,(R Z7265 u40 40),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z282 78),Z3794,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1353,(R Z5347 u112 112),Z1353,Z1353⟩,⟨(R u42 Z2254 42),Z6132,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u49 Z2895 49),(R Z7643 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4296 u112 112),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1568 29),(R Z5494 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6556,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3041,(R (R (R Z7816 u40 40) u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z988,(R Z4539 u96 96),Z988,Z988⟩,⟨Z1856,Z5648,Z1856,Z1856⟩,⟨Z2639,Z6846,Z2639,Z2639⟩,(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R (R Z4821 u72 72) u112 112),Z1181,Z1181⟩,⟨(R u42 Z2156 42),Z5861,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z2789,(R (R (R Z7376 u40 40) u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨(R u79 Z343 79),Z3854,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,Z5376,Z1388,Z1388⟩,⟨(R u45 Z2299 45),Z6224,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u42 Z2960 42),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4364,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5527 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2520 113),Z6640,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z1024,(R Z4571 u112 112),Z1024,Z1024⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5678,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2664,(R (R Z6880 u64 64) u128 128),Z2664,Z2664⟩,Z3352⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3677,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z4853 u72 72) u96 96),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z2211,(R Z5984 u24 24),Z2211,Z2211⟩,⟨Z2818,(R (R Z7538 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1454,Z5418,Z1454,Z1454⟩,⟨(R u109 Z2322 109),Z6428,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2995 u106 106),(R (R (R Z7722 u28 28) u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z922,(R Z4425 u96 96),Z922,Z922⟩,⟨Z1789,Z5556,Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z6744,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u29 Z1044 29),Z4620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u40 40),(R (R Z5720 u96 96) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2681,(R (R (R Z7015 u40 40) u64 64) u128 128),Z2681,Z2681⟩,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3437,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1070 93),Z4680,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1960,(R (R Z5738 u96 96) u112 112),Z1960,Z1960⟩,⟨(R u113 Z2714 113),Z7059,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z164,Z3688,Z164,Z164⟩,⟨(R u29 Z1260 29),(R (R Z4858 u72 72) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2219,Z5996,Z2219,Z2219⟩,⟨(R Z2834 u103 103),(R (R Z7556 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z473 12),Z3885,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5428,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z6452 u24 24) u28 28),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3000,(R Z7733 u40 40),Z3000,Z3000⟩⟩,⟨⟨Z929,(R Z4451 u112 112),Z929,Z929⟩,⟨(R Z1813 u103 103),(R Z5578 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6768 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨Z35,Z3530,Z35,Z35⟩,⟨(R Z1121 u24 24),(R Z4708 u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5775,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨Z2753,(R (R (R Z7151 u40 40) u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1330 u28 28),(R Z4898 u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2241,(R Z6060 u28 28),Z2241,Z2241⟩,⟨Z2876,(R (R Z7622 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u79 Z556 79),(R Z4036 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1501 29),(R (R Z5459 u96 96) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R Z6516 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3026,(R (R Z7781 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z969,(R Z4517 u96 96),Z969,Z969⟩,⟨(R Z1844 u40 40),(R Z5607 u96 96),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2604 113),(R Z6822 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1161,(R (R Z4794 u72 72) u112 112),Z1161,Z1161⟩,⟨(R u109 Z2121 109),(R Z5808 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2777,(R (R Z7319 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z293 78),Z3813,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1359 u94 94),Z5359,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u12 Z2260 12),Z6172,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u113 Z2933 113),(R Z7654 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4325 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5502 u112 112),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3046,(R (R Z7829 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z1005,(R Z4545 u96 96),Z1005,Z1005⟩,⟨Z1861,(R (R Z5658 u96 96) u112 112),Z1861,Z1861⟩,⟨Z2649,(R (R Z6855 u64 64) u128 128),Z2649,Z2649⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R Z4835 u72 72),Z1193,Z1193⟩,⟨(R u42 Z2162 42),(R Z5867 u112 112),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z2794,(R Z7489 u24 24),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3863,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1396,Z5381,Z1396,Z1396⟩,⟨(R u45 Z2306 45),Z6272,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u42 Z2966 42),(R (R Z7689 u28 28) u40 40),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z883,(R Z4380 u96 96),Z883,Z883⟩,⟨Z1750,(R Z5536 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R (R Z6672 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3086⟩,⟨⟨Z1032,Z4588,Z1032,Z1032⟩,⟨(R u109 Z1906 109),(R Z5700 u112 112),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2669,(R Z6959 u24 24),Z2669,Z2669⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1083 93),(R Z4695 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,(R Z5742 u96 96),Z1966,Z1966⟩,⟨Z2731,(R Z7099 u40 40),Z2731,Z2731⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3713,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1286 93),(R Z4867 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z6008,Z2224,Z2224⟩,⟨(R Z2838 u103 103),(R Z7568 u24 24),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u78 Z502 78),Z3958,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1471 29),Z5437,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R Z6467 u24 24),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3005,(R Z7741 u40 40),Z3005,Z3005⟩⟩,⟨⟨Z933,Z4467,Z933,Z933⟩,⟨Z1818,Z5586,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6794 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,Z4716,Z1128,Z1128⟩,⟨(R u39 Z2003 39),(R Z5779 u112 112),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2762,(R Z7180 u40 40),Z2762,Z2762⟩⟩,⟨⟨Z251,Z3764,Z251,Z251⟩,⟨Z1337,Z5315,Z1337,Z1337⟩,⟨(R u42 (R u12 Z2246 12) 42),Z6080,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z2885,(R (R Z7636 u24 24) u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z567 12),(R Z4270 u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1507 29),(R Z5463 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R (R Z6532 u28 28) u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3031,(R Z7797 u40 40),Z3031,Z3031⟩⟩,⟨⟨Z980,(R Z4532 u96 96),Z980,Z980⟩,⟨Z1848,Z5623,Z1848,Z1848⟩,⟨(R u113 Z2614 113),(R Z6832 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R Z1171 u24 24),(R (R Z4802 u72 72) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u42 Z2145 42),Z5814,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2781,(R Z7341 u24 24),Z2781,Z2781⟩⟩,⟨⟨(R u39 Z304 39),Z3826,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1376,(R Z5364 u96 96),Z1376,Z1376⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6196,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z2946,(R (R Z7662 u24 24) u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R Z4349 u112 112),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3050⟩,⟨⟨Z1016,(R Z4549 u96 96),Z1016,Z1016⟩,⟨Z1865,(R Z5662 u96 96),Z1865,Z1865⟩,⟨Z2653,(R Z6861 u40 40),Z2653,Z2653⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1199 u95 95),(R (R Z4844 u72 72) u112 112),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2198,Z5942,Z2198,Z2198⟩,⟨(R u39 Z2801 39),(R (R Z7501 u24 24) u28 28),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u95 95),(R Z5408 u112 112),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u109 Z2313 109),Z6385,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R (R Z7705 u28 28) u40 40),Z2979,Z2979⟩⟩,⟨⟨Z904,(R Z4403 u112 112),Z904,Z904⟩,⟨Z1761,(R Z5540 u96 96),Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6692,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3093⟩,⟨⟨Z1036,(R Z4604 u112 112),Z1036,Z1036⟩,⟨Z1930,(R Z5711 u96 96),Z1930,Z1930⟩,⟨Z2673,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2673,Z2673⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,(R Z4700 u112 112),Z1101,Z1101⟩,⟨Z1971,(R (R Z5746 u96 96) u112 112),Z1971,Z1971⟩,⟨Z2743,(R Z7111 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨(R u93 Z1299 93),(R (R Z4889 u72 72) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,Z6020,Z2231,Z2231⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4007 u72 72) u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1475 29),(R Z5443 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R (R Z6489 u24 24) u64 64) u128 128),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3009,Z7751,Z3009,Z3009⟩⟩,⟨⟨Z953,(R Z4494 u112 112),Z953,Z953⟩,⟨Z1826,Z5596,Z1826,Z1826⟩,⟨(R u49 Z2586 49),(R Z6806 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,Z4727,Z1137,Z1137⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5784,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨Z2769,(R (R (R Z7237 u24 24) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z269 u14 14),Z3773,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1347,(R Z5335 u112 112),Z1347,Z1347⟩,⟨(R u12 Z2251 12),Z6120,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2890 u128 128),(R (R Z7640 u24 24) u28 28),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4276,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1557 29),(R Z5476 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6544,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3035,(R (R (R Z7807 u40 40) u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z984,(R (R Z4536 u96 96) u112 112),Z984,Z984⟩,⟨Z1853,(R Z5644 u112 112),Z1853,Z1853⟩,⟨Z2626,Z6839,Z2626,Z2626⟩,Z3254⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1177,(R Z4813 u72 72),Z1177,Z1177⟩,⟨(R u42 Z2151 42),(R Z5855 u112 112),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2785,Z7355,Z2785,Z2785⟩⟩,⟨⟨(R u39 Z316 39),Z3833,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R Z1383 u28 28),(R Z5370 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6212,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u42 Z2956 42),(R Z7668 u24 24),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5521 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R (R Z6628 u40 40) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3060⟩,⟨⟨Z1021,Z4556,Z1021,Z1021⟩,⟨Z1869,Z5670,Z1869,Z1869⟩,⟨Z2661,(R (R Z6868 u64 64) u128 128),Z2661,Z2661⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3671,Z139,Z139⟩,⟨Z1234,(R Z4848 u72 72),Z1234,Z1234⟩,⟨Z2206,Z5968,Z2206,Z2206⟩,⟨Z2809,(R (R (R Z7511 u24 24) u64 64) u128 128),Z2809,Z2809⟩⟩,⟨⟨(R u65 Z441 65),Z3877,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1441,Z5414,Z1441,Z1441⟩,⟨(R u109 Z2318 109),Z6412,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R Z7715 u28 28),Z2990,Z2990⟩⟩,⟨⟨Z908,Z4414,Z908,Z908⟩,⟨(R u39 Z1770 39),Z5549,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3100 u128 128)⟩,⟨⟨Z1040,Z4614,Z1040,Z1040⟩,⟨(R Z1946 u40 40),(R Z5715 u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2678,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2678,Z2678⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1116 u24 24),(R Z4704 u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1975,(R Z5751 u96 96),Z1975,Z1975⟩,⟨Z2749,(R Z7121 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z226 65),Z3738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1317,(R (R Z4894 u72 72) u112 112),Z1317,Z1317⟩,⟨Z2237,Z6032,Z2237,Z2237⟩,⟨Z2869,(R Z7605 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R Z538 u15 15),(R (R Z4029 u72 72) u112 112),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1493 93),Z5453,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z6500 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3017,(R Z7769 u40 40),Z3017,Z3017⟩⟩,⟨⟨Z960,Z4508,Z960,Z960⟩,⟨Z1833,(R (R Z5603 u96 96) u112 112),Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R (R Z6818 u24 24) u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u94 94),Z4732,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5804,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2773,(R (R (R Z7271 u40 40) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z283,Z3799,Z283,Z283⟩,⟨(R Z1354 u94 94),(R Z5352 u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z6152,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z2916,(R Z7645 u24 24),Z2916,Z2916⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4300,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5498,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u49 Z2505 49),Z6560,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3042,(R (R (R Z7817 u40 40) u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z989,(R Z4540 u96 96),Z989,Z989⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨Z2645,(R (R Z6847 u64 64) u128 128),Z2645,Z2645⟩,(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1184,(R Z4825 u72 72),Z1184,Z1184⟩,⟨(R u42 Z2157 42),(R Z5863 u112 112),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u39 Z2790 39),(R (R Z7382 u64 64) u128 128),(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3855,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1389,(R Z5377 u112 112),Z1389,Z1389⟩,⟨(R u45 Z2301 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u42 Z2962 42),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4369,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u42 Z1723 42),Z5530,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2521 113),Z6644,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z1026,(R Z4572 u112 112),Z1026,Z1026⟩,⟨(R u45 Z1879 45),(R Z5693 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2665,(R (R Z6882 u64 64) u128 128),Z2665,Z2665⟩,Z3353⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3679,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1252 u72 72) u96 96),(R (R (R Z4854 u72 72) u96 96) u112 112),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨Z2212,(R Z5988 u28 28),Z2212,Z2212⟩,⟨Z2820,(R (R (R Z7545 u40 40) u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R Z455 u77 77),Z3881,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5419,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2323 109),Z6440,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2996 u106 106),(R (R (R Z7726 u28 28) u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z923,(R Z4427 u96 96),Z923,Z923⟩,⟨Z1799,Z5557,Z1799,Z1799⟩,⟨(R u113 Z2553 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u29 Z1050 29),(R Z4674 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1953,(R Z5721 u96 96),Z1953,Z1953⟩,⟨(R u49 Z2682 49),Z7019,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1076 93),Z4687,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1962,(R Z5739 u96 96),Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z7084 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z177,Z3707,Z177,Z177⟩,⟨(R u29 Z1261 29),(R (R Z4863 u72 72) u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2220,(R Z6000 u40 40),Z2220,Z2220⟩,⟨Z2835,(R (R Z7560 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),Z3886,(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u29 Z1468 29),Z5429,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z6456 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3002,Z7734,Z3002,Z3002⟩⟩,⟨⟨Z930,(R Z4452 u112 112),Z930,Z930⟩,⟨(R Z1814 u103 103),(R Z5579 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6771 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1122,Z4709,Z1122,Z1122⟩,⟨(R (R u39 Z1999 39) u40 40),Z5776,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨Z2754,(R (R Z7157 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z244 u77 77),Z3761,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1333 u28 28),(R Z4901 u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,Z6061,Z2242,Z2242⟩,⟨Z2878,(R (R Z7629 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z557 79),(R Z4042 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1502 29),(R Z5460 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6520 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3028,(R (R Z7786 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z970,(R Z4518 u96 96),Z970,Z970⟩,⟨Z1845,Z5611,Z1845,Z1845⟩,⟨(R u113 Z2605 113),(R Z6823 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3228⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1167,(R Z4795 u72 72),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R Z5809 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2778,Z7330,Z2778,Z2778⟩⟩,⟨⟨(R Z296 u72 72),Z3817,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1360,Z5361,Z1360,Z1360⟩,⟨(R u12 Z2261 12),Z6184,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2934 113),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4326 u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5506,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2510 113),Z6573,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3047,(R (R Z7831 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z4546 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1862,(R Z5659 u96 96),Z1862,Z1862⟩,⟨Z2650,(R Z6856 u40 40),Z2650,Z2650⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u95 95),(R Z4836 u72 72),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2189,(R Z5868 u112 112),Z2189,Z2189⟩,⟨(R u39 Z2795 39),(R Z7490 u28 28),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3864,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1402,(R Z5385 u112 112),Z1402,Z1402⟩,⟨(R u45 Z2308 45),Z6276,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2968,(R Z7690 u28 28),Z2968,Z2968⟩⟩,⟨⟨Z894,Z4386,Z894,Z894⟩,⟨Z1751,(R (R Z5537 u96 96) u112 112),Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3087⟩,⟨⟨Z1033,Z4599,Z1033,Z1033⟩,⟨(R u109 Z1917 109),(R Z5701 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2670,(R (R Z6971 u24 24) u28 28),Z2670,Z2670⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1088 93),(R Z4696 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1967,(R (R Z5743 u96 96) u112 112),Z1967,Z1967⟩,⟨Z2734,(R (R Z7107 u24 24) u28 28),Z2734,Z2734⟩⟩,⟨⟨(R Z191 u76 76),Z3715,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1287 93),(R Z4870 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z6012,Z2225,Z2225⟩,⟨(R Z2839 u103 103),(R (R Z7570 u24 24) u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4000 u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R Z5438 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2337 45),(R Z6468 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3006,(R Z7742 u40 40),Z3006,Z3006⟩⟩,⟨⟨Z934,(R Z4469 u96 96),Z934,Z934⟩,⟨Z1820,(R Z5587 u96 96),Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R Z6795 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z4718,Z1131,Z1131⟩,⟨Z2068,(R Z5780 u112 112),Z2068,Z2068⟩,⟨Z2763,(R Z7215 u24 24),Z2763,Z2763⟩⟩,⟨⟨Z259,Z3765,Z259,Z259⟩,⟨Z1341,(R Z5316 u96 96),Z1341,Z1341⟩,⟨Z2248,Z6092,Z2248,Z2248⟩,⟨(R Z2887 u128 128),(R (R Z7637 u24 24) u28 28),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4272 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1509 29),Z5464,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6533,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3032,(R Z7798 u40 40),Z3032,Z3032⟩⟩,⟨⟨Z981,(R (R Z4533 u96 96) u112 112),Z981,Z981⟩,⟨Z1849,(R Z5638 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2615 113),(R Z6835 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),(R Z4804 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u42 Z2147 42),Z5815,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2782,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z306,Z3827,Z306,Z306⟩,⟨Z1380,(R Z5367 u96 96),Z1380,Z1380⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6200,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u42 Z2949 42),(R (R Z7663 u24 24) u40 40),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4350 u112 112),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5516 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6601 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3051⟩,⟨⟨Z1017,(R Z4550 u96 96),Z1017,Z1017⟩,⟨Z1866,Z5666,Z1866,Z1866⟩,⟨Z2654,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2654,Z2654⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1200 u95 95),(R Z4845 u72 72),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2199,Z5956,Z2199,Z2199⟩,⟨Z2802,(R Z7505 u24 24),Z2802,Z2802⟩⟩,⟨⟨Z429,Z3874,Z429,Z429⟩,⟨(R Z1409 u95 95),(R Z5409 u112 112),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u109 Z2314 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2983,(R (R Z7706 u28 28) u40 40),Z2983,Z2983⟩⟩,⟨⟨Z905,(R Z4404 u112 112),Z905,Z905⟩,⟨(R Z1762 u106 106),(R Z5541 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3094⟩,⟨⟨Z1037,Z4607,Z1037,Z1037⟩,⟨Z1931,(R (R Z5712 u96 96) u112 112),Z1931,Z1931⟩,⟨Z2674,(R (R Z6984 u28 28) u40 40),Z2674,Z2674⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z4701 u112 112),Z1102,Z1102⟩,⟨Z1972,(R Z5748 u96 96),Z1972,Z1972⟩,⟨Z2744,(R Z7112 u24 24),Z2744,Z2744⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R Z4890 u72 72),Z1304,Z1304⟩,⟨Z2232,Z6024,Z2232,Z2232⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z7580 u28 28) u40 40),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4008 u72 72) u96 96),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1476 29),Z5444,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2382,(R (R (R Z6491 u24 24) u64 64) u128 128),Z2382,Z2382⟩,⟨Z3011,Z7752,Z3011,Z3011⟩⟩,⟨⟨Z954,(R Z4496 u112 112),Z954,Z954⟩,⟨Z1827,(R Z5598 u96 96),Z1827,Z1827⟩,⟨(R u49 Z2587 49),(R Z6807 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3563,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z4728,Z1140,Z1140⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5785,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨Z2770,(R (R Z7240 u28 28) u40 40),Z2770,Z2770⟩⟩,⟨⟨(R Z272 u14 14),Z3774,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1348,(R Z5341 u96 96),Z1348,Z1348⟩,⟨(R u12 Z2252 12),(R Z6121 u24 24),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2891 u128 128),(R (R Z7641 u24 24) u28 28),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4280,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1564 29),Z5479,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6548,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3037,(R (R (R Z7811 u40 40) u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z985,(R Z4537 u96 96),Z985,Z985⟩,⟨Z1854,(R Z5645 u112 112),Z1854,Z1854⟩,⟨Z2628,(R Z6840 u40 40),Z2628,Z2628⟩,(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3615,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1178,(R Z4814 u72 72),Z1178,Z1178⟩,⟨(R u42 Z2152 42),(R Z5856 u112 112),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2786,(R Z7370 u40 40),Z2786,Z2786⟩⟩,⟨⟨(R u39 Z319 39),Z3843,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R Z1384 u28 28),(R Z5371 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2297 45),Z6216,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u42 Z2958 42),(R Z7670 u24 24),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4360,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5523,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6632,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3066⟩,⟨⟨Z1022,Z4568,Z1022,Z1022⟩,⟨Z1870,Z5671,Z1870,Z1870⟩,⟨Z2662,(R (R Z6873 u64 64) u128 128),Z2662,Z2662⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3672,Z141,Z141⟩,⟨Z1240,(R (R Z4849 u72 72) u96 96),Z1240,Z1240⟩,⟨Z2209,Z5980,Z2209,Z2209⟩,⟨Z2815,(R (R (R Z7521 u28 28) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1443,Z5416,Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z6416,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2993 u106 106),(R Z7716 u28 28),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z920,Z4416,Z920,Z920⟩,⟨(R u39 Z1782 39),Z5550,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2550 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3101 u128 128)⟩,⟨⟨Z1041,Z4616,Z1041,Z1041⟩,⟨(R Z1947 u40 40),(R Z5716 u96 96),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2679,Z6994,Z2679,Z2679⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3512,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1117 u24 24),(R Z4705 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1976,(R Z5752 u96 96),Z1976,Z1976⟩,⟨Z2750,(R Z7125 u28 28),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,(R (R Z4895 u72 72) u112 112),Z1327,Z1327⟩,⟨Z2238,Z6033,Z2238,Z2238⟩,⟨Z2870,(R (R (R Z7611 u40 40) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4030 u72 72) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1495 93),(R Z5454 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6501 u28 28) u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3018,(R Z7770 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z962,Z4511,Z962,Z962⟩,⟨Z1834,(R Z5604 u96 96),Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z6819 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3569,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1146 u94 94),(R Z4785 u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 (R u42 Z2089 42) 45),Z5805,(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨Z2774,Z7275,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z290 78),Z3800,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1355 u94 94),Z5353,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z6160,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u113 Z2921 113),(R Z7646 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4303,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5499 u112 112),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),Z6564,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3043,(R (R Z7822 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z992,(R Z4541 u96 96),Z992,Z992⟩,⟨Z1858,(R Z5653 u96 96),Z1858,Z1858⟩,⟨Z2646,(R Z6848 u40 40),Z2646,Z2646⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R Z4826 u72 72),Z1186,Z1186⟩,⟨(R u42 Z2158 42),(R Z5864 u112 112),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2791,(R (R Z7387 u64 64) u128 128),Z2791,Z2791⟩⟩,⟨⟨Z354,Z3858,Z354,Z354⟩,⟨Z1390,Z5378,Z1390,Z1390⟩,⟨(R u45 Z2302 45),(R Z6252 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u42 Z2963 42),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4370,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u42 Z1729 42),Z5531,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2522,(R (R Z6652 u64 64) u128 128),Z2522,Z2522⟩,Z3080⟩,⟨⟨Z1027,Z4576,Z1027,Z1027⟩,⟨(R u45 Z1880 45),Z5695,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2666,(R (R Z6883 u64 64) u128 128),Z2666,Z2666⟩,Z3357⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3680,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z4855 u72 72) u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2214,Z5989,Z2214,Z2214⟩,⟨Z2822,Z7546,Z2822,Z2822⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z5420 u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2325 109),(R (R Z6448 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z2997 u106 106),(R (R (R Z7729 u28 28) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z924,(R Z4428 u96 96),Z924,Z924⟩,⟨Z1800,Z5558,Z1800,Z1800⟩,⟨(R u113 Z2554 113),(R Z6756 u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3105⟩,⟨⟨(R u29 Z1051 29),(R Z4675 u112 112),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1954,(R Z5722 u96 96),Z1954,Z1954⟩,⟨Z2705,(R (R Z7021 u64 64) u128 128),Z2705,Z2705⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1077 93),(R Z4693 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1963,(R Z5740 u96 96),Z1963,Z1963⟩,⟨(R u113 Z2720 113),(R Z7095 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z183,Z3708,Z183,Z183⟩,⟨(R u29 Z1273 29),(R Z4865 u72 72),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2222,Z6001,Z2222,Z2222⟩,⟨(R Z2836 u103 103),(R (R Z7563 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z3930 u96 96),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1469 29),Z5430,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z6460 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3003,Z7735,Z3003,Z3003⟩⟩,⟨⟨Z931,Z4460,Z931,Z931⟩,⟨Z1815,(R Z5580 u112 112),Z1815,Z1815⟩,⟨Z2574,Z6777,Z2574,Z2574⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3533,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1125,Z4712,Z1125,Z1125⟩,⟨(R (R u39 Z2001 39) u40 40),Z5777,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2756,(R (R Z7169 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨Z1335,(R Z4902 u72 72),Z1335,Z1335⟩,⟨(R u42 Z2243 42),Z6068,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2879,(R (R Z7634 u24 24) u28 28),Z2879,Z2879⟩⟩,⟨⟨Z558,(R Z4044 u72 72),Z558,Z558⟩,⟨(R u29 Z1504 29),(R Z5461 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6524 u28 28),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3029,(R (R Z7790 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z971,(R Z4520 u96 96),Z971,Z971⟩,⟨Z1846,(R Z5612 u112 112),Z1846,Z1846⟩,⟨(R u113 Z2612 113),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3577,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1169 u24 24),(R Z4797 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5810 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2779,(R (R Z7331 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1374,Z5362,Z1374,Z1374⟩,⟨(R u12 Z2262 12),(R Z6188 u24 24),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2939 113),(R (R Z7660 u24 24) u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R Z4328 u96 96),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨Z1659,Z5507,Z1659,Z1659⟩,⟨(R u113 Z2511 113),Z6592,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3048,(R (R Z7832 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z4547 u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1863,(R Z5660 u96 96),Z1863,Z1863⟩,⟨Z2651,(R Z6857 u40 40),Z2651,Z2651⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u95 95),(R Z4837 u72 72),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2192,Z5869,Z2192,Z2192⟩,⟨Z2796,Z7494,Z2796,Z2796⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3866,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1406,(R Z5403 u112 112),Z1406,Z1406⟩,⟨(R u45 Z2310 45),Z6284,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2973,(R (R (R Z7696 u28 28) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z900,(R Z4401 u112 112),Z900,Z900⟩,⟨(R Z1759 u106 106),(R Z5538 u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),Z6680,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3088⟩,⟨⟨Z1034,(R Z4601 u112 112),Z1034,Z1034⟩,⟨(R Z1920 u103 103),Z5705,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2671,(R (R Z6974 u24 24) u40 40),Z2671,Z2671⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1091,(R Z4698 u112 112),Z1091,Z1091⟩,⟨Z1968,(R (R Z5744 u96 96) u112 112),Z1968,Z1968⟩,⟨Z2738,(R Z7108 u24 24),Z2738,Z2738⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3716,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,Z6013,Z2229,Z2229⟩,⟨Z2840,(R Z7571 u24 24),Z2840,Z2840⟩⟩,⟨⟨Z512,(R (R Z4005 u72 72) u96 96),Z512,Z512⟩,⟨(R u29 Z1473 29),Z5441,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R Z6472 u24 24),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3007,(R (R (R Z7747 u40 40) u64 64) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z936,(R Z4471 u96 96),Z936,Z936⟩,⟨Z1821,Z5589,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6799,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,Z4720,Z1133,Z1133⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5781 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z2764,(R (R Z7227 u24 24) u28 28),Z2764,Z2764⟩⟩,⟨⟨Z260,Z3767,Z260,Z260⟩,⟨Z1342,(R Z5322 u112 112),Z1342,Z1342⟩,⟨(R u12 Z2249 12),Z6096,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2888 u128 128),(R (R Z7638 u24 24) u28 28),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4274,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1554 29),(R Z5468 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6536,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3033,(R Z7801 u40 40),Z3033,Z3033⟩⟩,⟨⟨Z982,(R (R Z4534 u96 96) u112 112),Z982,Z982⟩,⟨Z1851,Z5642,Z1851,Z1851⟩,⟨(R u113 Z2616 113),(R Z6837 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),(R Z4807 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u42 Z2148 42),(R Z5853 u112 112),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z2783,(R (R Z7345 u28 28) u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u39 Z307 39),Z3829,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1381 u28 28),(R (R Z5368 u96 96) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6205,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u42 Z2952 42),(R (R (R (R Z7666 u24 24) u40 40) u64 64) u128 128),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u95 95),(R Z4351 u112 112),(R (R u79 (R Z776 u77 77) 79) u95 95),(R (R u79 (R Z776 u77 77) 79) u95 95)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z6625 u40 40) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3052⟩,⟨⟨Z1018,(R Z4551 u96 96),Z1018,Z1018⟩,⟨Z1867,(R Z5667 u112 112),Z1867,Z1867⟩,⟨Z2659,Z6863,Z2659,Z2659⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1228,(R Z4846 u72 72),Z1228,Z1228⟩,⟨Z2203,Z5960,Z2203,Z2203⟩,⟨(R u39 Z2804 39),(R Z7506 u24 24),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z434 65),Z3875,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1411 u95 95),(R Z5410 u112 112),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u109 Z2315 109),(R Z6404 u24 24),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2985,(R (R Z7710 u28 28) u40 40),Z2985,Z2985⟩⟩,⟨⟨Z906,Z4410,Z906,Z906⟩,⟨(R Z1763 u106 106),(R Z5546 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3098⟩,⟨⟨Z1038,Z4608,Z1038,Z1038⟩,⟨Z1943,(R Z5713 u96 96),Z1943,Z1943⟩,⟨Z2676,(R Z6985 u28 28),Z2676,Z2676⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z4702 u112 112),Z1105,Z1105⟩,⟨Z1973,(R Z5749 u96 96),Z1973,Z1973⟩,⟨Z2747,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2747,Z2747⟩⟩,⟨⟨Z218,Z3735,Z218,Z218⟩,⟨Z1307,(R Z4892 u72 72),Z1307,Z1307⟩,⟨Z2235,(R (R Z6025 u64 64) u128 128),Z2235,Z2235⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z7587 u28 28) u64 64) u128 128),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u12 Z521 12),(R Z4016 u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u29 Z1477 29),(R Z5449 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3012,(R (R Z7753 u64 64) u128 128),Z3012,Z3012⟩⟩,⟨⟨Z958,Z4500,Z958,Z958⟩,⟨Z1828,(R Z5599 u96 96),Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6811,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u94 94),Z4730,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z2082 u72 72) u112 112),Z5788,(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨Z2771,(R (R (R Z7247 u28 28) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u78 Z281 78),Z3793,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1349,Z5342,Z1349,Z1349⟩,⟨(R u42 Z2253 42),(R Z6125 u28 28),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z2892 u128 128),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4294 u112 112),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5480,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2495 49),Z6552,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3038,(R (R (R Z7814 u40 40) u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z986,(R Z4538 u96 96),Z986,Z986⟩,⟨Z1855,(R Z5646 u112 112),Z1855,Z1855⟩,⟨Z2633,Z6842,Z2633,Z2633⟩,(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1180,(R (R Z4815 u72 72) u96 96),Z1180,Z1180⟩,⟨(R u42 Z2153 42),Z5860,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z2787,(R Z7371 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z340 79),Z3847,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1385 u28 28),(R Z5372 u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2298 45),Z6220,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2959,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4362,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6636,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z1023,(R Z4570 u112 112),Z1023,Z1023⟩,⟨Z1871,(R Z5675 u112 112),Z1871,Z1871⟩,⟨Z2663,(R (R Z6877 u64 64) u128 128),Z2663,Z2663⟩,Z3351⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3675,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1248 u72 72) u96 96),(R (R Z4850 u72 72) u96 96),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z2210,(R Z5981 u24 24),Z2210,Z2210⟩,⟨Z2817,(R (R Z7530 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1448,Z5417,Z1448,Z1448⟩,⟨(R u109 Z2320 109),Z6424,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2994,(R (R (R Z7717 u28 28) u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z921,Z4418,Z921,Z921⟩,⟨(R u39 Z1783 39),(R Z5554 u112 112),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2551 113),(R Z6736 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3102⟩,⟨⟨Z1042,Z4618,Z1042,Z1042⟩,⟨(R Z1948 u40 40),(R Z5719 u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2680,(R Z7009 u40 40),Z2680,Z2680⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3527,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1118 u24 24),(R Z4706 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u39 Z1989 39),(R Z5756 u112 112),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2751,(R (R (R Z7127 u28 28) u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1328 u28 28),(R (R Z4896 u72 72) u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2239,Z6040,Z2239,Z2239⟩,⟨Z2872,Z7612,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4031 u72 72) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1497 93),(R Z5455 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z6508 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3019,(R (R (R Z7775 u40 40) u64 64) u128 128),Z3019,Z3019⟩⟩,⟨⟨Z967,(R Z4515 u96 96),Z967,Z967⟩,⟨Z1838,(R Z5605 u96 96),Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R Z6820 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u94 94),(R Z4787 u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5806,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2775,(R (R Z7277 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z291 78),Z3803,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1356 u94 94),Z5357,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z6164,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨(R u113 Z2927 113),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4306,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5500 u112 112),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6565 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3044,Z7824,Z3044,Z3044⟩⟩,⟨⟨Z993,(R Z4543 u96 96),Z993,Z993⟩,⟨Z1859,(R Z5654 u96 96),Z1859,Z1859⟩,⟨Z2647,Z6849,Z2647,Z2647⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,(R (R Z4827 u72 72) u96 96),Z1187,Z1187⟩,⟨(R u42 Z2159 42),(R Z5865 u112 112),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z2792,(R (R Z7394 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3860,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1394,Z5379,Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z6256,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2964,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4373,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u42 Z1730 42),(R Z5532 u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2523 49),Z6656,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3081⟩,⟨⟨Z1028,Z4580,Z1028,Z1028⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5698 u112 112),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2667,Z6910,Z2667,Z2667⟩,Z3359⟩⟩,⟨⟨⟨Z160,Z3682,Z160,Z160⟩,⟨Z1254,(R (R Z4856 u72 72) u96 96),Z1254,Z1254⟩,⟨Z2217,Z5992,Z2217,Z2217⟩,⟨Z2828,Z7549,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z462 12),Z3883,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R Z1463 u76 76),Z5422,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z6449 u24 24) u28 28),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z2998 u106 106),(R (R (R Z7731 u28 28) u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z926,(R Z4449 u112 112),Z926,Z926⟩,⟨Z1811,(R Z5572 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2555 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u29 Z1056 29),(R Z4676 u112 112),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1956,(R Z5723 u96 96),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41037 ok41037)
