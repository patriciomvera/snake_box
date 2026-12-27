import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s38565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 1071975468637208598) (lf 57349)) (node (lf 1035923583015338118) (lf 810731501447970840) (lf 9003056051943247773766) (lf 1035923583015338118)) (node (lf 98530627489893313900199942) (lf 963870381587415094) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911047) (lf 140746615422984) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268778631) (lf 918841536568459288) (lf 129749620490272) (lf 10268778631)) (node (lf 1071952929991475342) (lf 7527082316872943042590) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990904631520952460) (lf 1130485978969063432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 9003074032256896827400) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 963865983540813870) (lf 140748494864420) (lf 1220629)) (node (lf 105015777091735) (lf 8855256905078282829868) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 108856349032475) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994790460) (lf 8560027918612425900046) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 101715094462601) (lf 112155421147171) (lf 8781541992974418231352) (lf 101715094462601)) (node (lf 532541) (lf 95663149400110) (lf 532541) (lf 532541)) (node (lf 12986944728738600452128) (lf 140754334302278) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 891794095449096212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3162479) (lf 828752495148040224) (lf 1335435)) (node (lf 466953) (lf 7896071238244798824472) (lf 1099005860212703312) (lf 466953)) (node (lf 57729796874311) (lf 918839882737614912) (lf 57729796874311) (lf 57729796874311)) (node (lf 131957033566408) (lf 972868788104249352) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9887797121270128132100) (lf 864780749256523806) (lf 1071986461069115424) (lf 9887797121270128132100)) (node (lf 7717953587) (lf 864777995511398430) (lf 7717953587) (lf 7717953587)) (node (lf 44535523156041) (lf 140754333794312) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 1044912086343483404) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650343447) (lf 98961684193332) (lf 9076870031144286797860) (lf 30238650343447)) (node (lf 4362543159) (lf 7896125292435443646508) (lf 4362543159) (lf 4362543159)) (node (lf 123159866572952) (lf 138003206144036) (lf 123159866572952) (lf 123159866572952)) (node (lf 3162371) (lf 972885281181564942) (lf 3162371) (lf 3162371))) (node (node (lf 14765162636) (lf 123158389325902) (lf 8707908139066776682552) (lf 14765162636)) (node (lf 4228309023) (lf 8264961099116549947444) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130534363923857512) (lf 1925349) (lf 1925349)) (node (lf 3440955) (lf 118757322391574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 1062940778772611104) (lf 13221568645)) (node (lf 3020201997) (lf 1008889885857792024) (lf 1099008065946943596) (lf 3020201997)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315497005) (lf 882780299124572168) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 783720897659125804) (lf 9076545771971115532324) (lf 13758734477)) (node (lf 93091568025198314593337364) (lf 1008893184392675358) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 1130493675953225742) (lf 5839167571) (lf 5839167571)) (node (lf 16443654324) (lf 8560172032700990390284) (lf 16443654324) (lf 16443654324))) (node (node (lf 118209782161559) (lf 1008913531129298998) (lf 8560181054193896308774) (lf 118209782161559)) (node (lf 106115288719541) (lf 7527082325669036064814) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 1130538757541249062) (lf 1728715) (lf 1728715)) (node (lf 3522827) (lf 9076861011850404134926) (lf 3522827) (lf 3522827))) (node (node (lf 53330676293663) (lf 7526983234382605828120) (lf 118760409792580) (lf 53330676293663)) (node (lf 141300197728441) (lf 7896125296833490157620) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 6789068426640514777096) (lf 7047258181) (lf 7047258181)) (node (lf 3227975) (lf 1153011674626949142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 774708756306296856) (lf 1044942872669356064) (lf 4765048839)) (node (lf 1433647) (lf 7895981169550786134046) (lf 9076870070726705397868) (lf 1433647)) (node (lf 44535388921925) (lf 1008918473160163404) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856700463) (lf 118756383260680) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 9597722761) (lf 107213927120940) (lf 8707745998485074772004) (lf 9597722761)) (node (lf 9002839869819446395028) (lf 6715425585324827770924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509764628) (lf 1130531059751780372) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259766) (lf 1153002877996924942) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 13745439023113) (lf 963877535526600768) (lf 1153049059096592422) (lf 13745439023113)) (node (lf 352283) (lf 864786791201767470) (lf 352283) (lf 352283)) (node (lf 6510338127) (lf 138003206406212) (lf 6510338127) (lf 6510338127)) (node (lf 3375385) (lf 1062930883167911956) (lf 3375385) (lf 3375385))) (node (node (lf 55528894341157) (lf 8855211858086892765208) (lf 9076861041537218084932) (lf 55528894341157)) (node (lf 46734412161093) (lf 864791189650931766) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041038983332) (lf 8781325793804024987656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293523) (lf 882787995705966614) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3539297) (lf 8707908120375079010326) (lf 155659)) (node (lf 2617548809) (lf 7084369463003828371480) (lf 9076870049835984470086) (lf 2617548809)) (node (lf 127008023060679) (lf 1008906378532257846) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 7305649318299359805448) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490135177) (lf 107212584943640) (lf 17180524576) (lf 13490135177)) (node (lf 4362461229) (lf 8855247890182446678046) (lf 4362461229) (lf 4362461229)) (node (lf 1062970472097415308) (lf 882780298318929928) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194665) (lf 1153052355618258952) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801122309) (lf 819754099167117364) (lf 1098997067341004836) (lf 46732801122309)) (node (lf 135802102669463) (lf 864785692092792876) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 138004279394336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014640652382) (lf 9076536752677232869390) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119307280490633) (lf 963882476215304259) (lf 118759604486200) (lf 119307280490633)) (node (lf 12953559221) (lf 963865983540953134) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 130849266335771) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309873) (lf 118757188567060) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 118758261948448) (lf 7158066364012550996100)) (node (lf 1400875) (lf 900803493592891416) (lf 1099008059235991632) (lf 1400875)) (node (lf 44535120437257) (lf 105558754050112) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1153012773199069192) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 918821190502998046) (lf 1108016358136594464) (lf 11610988683)) (node (lf 16308936883) (lf 7527172388865490616350) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434569) (lf 1130493675819008012) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880243) (lf 140746883858444) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 1008905279020367907) (lf 7305739406784581795878) (lf 47832447049751)) (node (lf 466999) (lf 963864884029276204) (lf 466999) (lf 466999)) (node (lf 778323) (lf 1130537657895387172) (lf 778323) (lf 778323)) (node (lf 3326211) (lf 8707754993589701623822) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 123151745450051) (lf 9076861034940148318264) (lf 1302559)) (node (lf 516127) (lf 864790089736650804) (lf 516127) (lf 516127)) (node (lf 1925351) (lf 1071986461069115419) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 140747554947094) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3506557) (lf 891813885987192864) (lf 11074183301)) (node (lf 95119232770189) (lf 1080947480969510936) (lf 140753462034542) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 1008916274136858696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 8781532959386884407304) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879698046982) (lf 819749701120606252) (lf 828752496758816804) (lf 9961448981879698046982)) (node (lf 134702591025331) (lf 8265105202209998159902) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 1130512367651176462) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 118756651696140) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 900825483422728227) (lf 118758396526630) (lf 100615985488007)) (node (lf 864792845495992472) (lf 8264952088618760306734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810525) (lf 138001057972280) (lf 1810525) (lf 1810525)) (node (lf 3162383) (lf 6789077440436839301140) (lf 3162383) (lf 3162383))) (node (node (lf 10625756967207516225560) (lf 8264852997332330070040) (lf 1107993268392165444) (lf 10625756967207516225560)) (node (lf 140750441922748) (lf 963869282075787316) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 8559955857719852957704) (lf 7852564549) (lf 7852564549)) (node (lf 3424585) (lf 9076545764274534137878) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355786375) (lf 783709902542848024) (lf 1107993268392067104) (lf 13355786375)) (node (lf 61026049810471) (lf 6715398556030482104350) (lf 1153056760509939822) (lf 61026049810471)) (node (lf 44535388872717) (lf 8855446073854818779212) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 1098953083654373384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1163404) (lf 1008900885470511148) (lf 972886382169604132) (lf 1163404)) (node (lf 31339772698647) (lf 810742496161595436) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 140754333892628) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 882783596853854222) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 31337759301641) (lf 1080971125838446656) (lf 882806687403638840) (lf 31337759301641)) (node (lf 1548459) (lf 8855301942174068244526) (lf 1548459) (lf 1548459)) (node (lf 778327) (lf 1130537660042870852) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 7305649324896429572116) (lf 3359007) (lf 3359007))) (node (node (lf 810742502000967812) (lf 7379481339386699038744) (lf 118760544010310) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 7527172402059630149686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 738665108095631368) (lf 7047274567) (lf 7047274567)) (node (lf 3473749) (lf 1153029266813255702) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 9003074039953478221846) (lf 1204357)) (node (lf 860199) (lf 819738700702728216) (lf 127557845188688) (lf 860199)) (node (lf 963880284776317062) (lf 8855446061760190873654) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 925801) (lf 8707601867903835865096) (lf 925801) (lf 925801))) (node (node (lf 9597722763) (lf 1008913529116033048) (lf 134154915053600) (lf 9597722763)) (node (lf 7583834159) (lf 819741998834958366) (lf 7583834159) (lf 7583834159)) (node (lf 61028331806735) (lf 137997836746760) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419363565) (lf 1153003977374351372) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12147925139) (lf 878307492533633076) (lf 8781695104366632828964) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 7527172396562072010796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509721) (lf 138005084799008) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720439936224313406) (lf 8781397854696597929998) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 972861642219094152) (lf 1008918479804039244) (lf 1098979471933440056) (lf 972861642219094152)) (node (lf 1548469) (lf 8855401021365870575662) (lf 1548469) (lf 1548469)) (node (lf 140752589668572) (lf 17181925456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424565) (lf 140747421122580) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 1098968476816801824) (lf 4630585349)) (node (lf 11611234443) (lf 8855337958876459368472) (lf 140753461166160) (lf 11611234443)) (node (lf 119310502125765) (lf 963875879145603136) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943787) (lf 972878683709046792) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155205) (lf 86867056287774) (lf 140753998102560) (lf 1155205)) (node (lf 8929043885775664726162) (lf 8855337962174994251806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 137998105182220) (lf 62128917192781) (lf 62128917192781)) (node (lf 958579) (lf 9002749775282748817420) (lf 958579) (lf 958579))) (node (node (lf 87421443301523) (lf 918841538581725238) (lf 7305793449980110340134) (lf 87421443301523)) (node (lf 4362543157) (lf 1008900880974118956) (lf 4362543157) (lf 4362543157)) (node (lf 12765570287955020955674) (lf 1130511269750145062) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3482023) (lf 1062927584633421838) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798350) (lf 1008923977362178134) (lf 1153056756886061112) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 8855301945472603127860) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 140754334613612) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 7305649325995941199894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1062950674377408544) (lf 1543577607)) (node (lf 130304812884133) (lf 6420241643651337650206) (lf 8781713156148537688168) (lf 130304812884133)) (node (lf 5302231115) (lf 1080973869248577608) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152620) (lf 891787498379329544) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671480971) (lf 878307491996762156) (lf 8781478931584518651940) (lf 10671480971)) (node (lf 101716973625493) (lf 6715398563727063498796) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158341) (lf 1130534357884059662) (lf 64327135158341) (lf 64327135158341)) (node (lf 974935) (lf 1108004264985149452) (lf 974935) (lf 974935))) (node (node (lf 6715326495144419672198) (lf 918839882200670272) (lf 140748629082150) (lf 6715326495144419672198)) (node (lf 105565532897432) (lf 7527091332868290822190) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241820749) (lf 1130534360702631992) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 8781325800401094754324) (lf 3293455) (lf 3293455))) (node (node (lf 417827) (lf 6715389545532692463640) (lf 1071975471724216388) (lf 417827)) (node (lf 581699) (lf 1008905279020630068) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 1153002877594271752) (lf 15638241477) (lf 15638241477)) (node (lf 3440973) (lf 828744800177422358) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11208417415) (lf 819744752580083736) (lf 1044943972181000224) (lf 11208417415)) (node (lf 131403384971431) (lf 783713201815928862) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344237589254090412032012) (lf 1008923970718318670) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1080995317913796782) (lf 1071975467697684488) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1543675923) (lf 1080971124496269356) (lf 9076689887159191650340) (lf 1543675923)) (node (lf 65424633159703) (lf 8855247897879028072492) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672278) (lf 1130531059885998102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852597305) (lf 1107963581577822222) (lf 7852597305) (lf 7852597305))) (node (node (lf 31338296188937) (lf 109964249645128) (lf 8781532985775163473976) (lf 31338296188937)) (node (lf 2056383) (lf 7896107279136445759534) (lf 2056383) (lf 2056383)) (node (lf 778271) (lf 138001997496390) (lf 778271) (lf 778271)) (node (lf 3490079) (lf 828743700665794580) (lf 3490079) (lf 3490079))) (node (node (lf 8412526040113556504708) (lf 7895990173451506008088) (lf 1107994367903793222) (lf 8412526040113556504708)) (node (lf 1026932878649893058) (lf 8265042165009354391606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927719) (lf 891787497707929608) (lf 7449927719) (lf 7449927719)) (node (lf 3424599) (lf 8781541974282720559126) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 9076897045045469675542) (lf 1204359)) (node (lf 303113) (lf 7379562404179991855128) (lf 135254426697808) (lf 303113)) (node (lf 1646665) (lf 7896107289032050409536) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 6789149491433807593480) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624270987) (lf 878296495940796446) (lf 1071984262045827104) (lf 13624270987)) (node (lf 925761) (lf 8855256897381701435422) (lf 925761) (lf 925761)) (node (lf 100949364644900102929465414) (lf 1130533257969762312) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507124990184) (lf 882782497342226444) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 810731505810817156) (lf 918841538447507508) (lf 9003074047650059616292) (lf 810731505810817156)) (node (lf 1515577) (lf 8265042159511796252716) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1130504672546062372) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248813248) (lf 972878684111699982) (lf 17248813248) (lf 17248813248))) (node (node (lf 221195) (lf 13086916686) (lf 1071975470918910008) (lf 221195)) (node (lf 4362592303) (lf 7527091336166825705524) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 138005085618292) (lf 876647) (lf 876647)) (node (lf 3424567) (lf 9076861015148939018260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 891803990382395424) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 8265060162915189489688) (lf 1071984269159415912) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 8855401031261475225664) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584194637) (lf 9002839845076273135624) (lf 7584194637) (lf 7584194637))) (node (node (lf 1679501) (lf 1008893184392585246) (lf 972868789983297572) (lf 1679501)) (node (lf 64325255864357) (lf 8265060166213724373022) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716465226540220488) (lf 1130534357749841932) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7852433461) (lf 9002839847275296391180) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985504407) (lf 963870381587324982) (lf 8707745999584586399782) (lf 100615985504407)) (node (lf 4362543129) (lf 8855446056262632734764) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1130531060959739942) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 1098997065864609806) (lf 3211529) (lf 3211529))) (node (node (lf 122058542669974) (lf 6641539518842936737816) (lf 8707755023276515573828) (lf 122058542669974)) (node (lf 4362592289) (lf 8265042163909842763828) (lf 4362592289) (lf 4362592289)) (node (lf 1990819) (lf 1130538762775740532) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 8707601875600417259542) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 3539327) (lf 140749836845088) (lf 2617368583)) (node (lf 1062944631225090188) (lf 7379472335485979164702) (lf 9076870068527682142312) (lf 1062944631225090188)) (node (lf 15772262603) (lf 963882476215320652) (lf 15772262603) (lf 15772262603)) (node (lf 1080994217999302828) (lf 8781541966586139164680) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11745353871) (lf 918841537910636588) (lf 7305793448880598712356) (lf 11745353871)) (node (lf 134702322458773) (lf 783720898397323308) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544200348022960848916) (lf 1130493676355878932) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 7986667575) (lf 1153051256375050252) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026205551489900678) (lf 105558753960000) (lf 1108004266729979942) (lf 7896026205551489900678)) (node (lf 499739) (lf 8264961095818015064110) (lf 499739) (lf 499739)) (node (lf 1843421) (lf 1130512371275055172) (lf 1843421) (lf 1843421)) (node (lf 3162391) (lf 828743699054985236) (lf 3162391) (lf 3162391))) (node (node (lf 1466531) (lf 774702704026288152) (lf 9003056050843736145988) (lf 1466531)) (node (lf 1630403) (lf 8855446060660679245876) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 7305586267904576503816) (lf 15906676901) (lf 15906676901)) (node (lf 3457359) (lf 9002839852772854530070) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 900803493189935128) (lf 1107994367903711264) (lf 1122313)) (node (lf 131403384938639) (lf 8855220868584682405918) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1080987063388209236) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 9003056017858387312648) (lf 1974385) (lf 1974385))) (node (node (lf 14161191059) (lf 864786796906020910) (lf 1062939679261327396) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 819749695416352812) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 137999715434528) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715971502136) (lf 7231862345302922264590) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10330428900450345582600) (lf 1008916278633300040) (lf 891813886658396216) (lf 10330428900450345582600)) (node (lf 1126004373065187498) (lf 918829987132964910) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 1130533262130511942) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 7305793440084505690132) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 7084360455804573614104) (lf 1071975471858434118) (lf 100617059360903)) (node (lf 1026932878448541828) (lf 7896125297933001785398) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 1062924286098145288) (lf 16577798375) (lf 16577798375)) (node (lf 3440987) (lf 1062931982679932950) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 1098997066401480726) (lf 90117)) (node (lf 1035927981061849222) (lf 7896017195049270280216) (lf 1153049061244076102) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1008906378532208694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 6125057697579801018376) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004103) (lf 83568118751256) (lf 130849266335776) (lf 13490004103)) (node (lf 1071961176664260750) (lf 810734799580200990) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062962225558880396) (lf 1130493675550572552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584211049) (lf 9076861008551869251592) (lf 7584211049) (lf 7584211049))) (node (node (lf 46732801122323) (lf 963877534318641198) (lf 1044953871812460580) (lf 46732801122323)) (node (lf 135802505339063) (lf 7379562415175108132908) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 138001997414432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 208914994659388) (lf 8707601871202370748430) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 119307280507017) (lf 112163272900684) (lf 9002902921859335503928) (lf 119307280507017)) (node (lf 4094074925) (lf 963865983540903982) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457250336) (lf 16846094416) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326247) (lf 8560181044298291658772) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3211631) (lf 882795691481792544) (lf 1597579)) (node (lf 860217) (lf 8265006119719660945432) (lf 1108013059601662032) (lf 860217)) (node (lf 44535120453641) (lf 7896125303430559924288) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925227) (lf 8560036922513145774088) (lf 1925227) (lf 1925227))) (node (node (lf 1207006484530044938) (lf 864777994370547742) (lf 1099008059235991584) (lf 1207006484530044938)) (node (lf 92487031301390908245950482) (lf 7896071241543333707806) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 1130481581190922252) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 1062926485121400844) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 107214463991860) (lf 9076897052742051069988) (lf 47830836387863)) (node (lf 35737953558553) (lf 8265060173910305767468) (lf 35737953558553) (lf 35737953558553)) (node (lf 778333) (lf 1130531060825522212) (lf 778333) (lf 778333)) (node (lf 3187075) (lf 8560172033800502018062) (lf 3187075) (lf 3187075))) (node (node (lf 14765490324) (lf 131954482479182) (lf 8781695115361749106744) (lf 14765490324)) (node (lf 516151) (lf 8855256909476329340980) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1130537662458789992) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1044917583901622294) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3416479) (lf 1071947978161569824) (lf 10000375941)) (node (lf 7315234853) (lf 1080947480969461784) (lf 1108015265201700972) (lf 7315234853)) (node (lf 128107668906121) (lf 8855355999663247949896) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 972885280778911752) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1153012775078117412) (lf 1171471)) (node (lf 93091568025198314593222676) (lf 1080950779504345118) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 1130494775464869902) (lf 7718215763) (lf 7718215763)) (node (lf 134706416615604) (lf 1153029266142167052) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 100615985488019) (lf 1080963973643681827) (lf 8781541983078813581350) (lf 100615985488019)) (node (lf 101717107974297) (lf 810743595673223214) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 140754334040102) (lf 2056403) (lf 2056403)) (node (lf 3178765) (lf 1153051256509267982) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293657) (lf 711652309242986520) (lf 1044942872669454404) (lf 53330676293657)) (node (lf 106115624304824) (lf 8265060178308352278580) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 7305577260705321746440) (lf 7852630117) (lf 7852630117)) (node (lf 3260743) (lf 7305658333195195957270) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9597689991) (lf 774702703288090648) (lf 1062957271447273504) (lf 9597689991)) (node (lf 3154436111) (lf 8264916051025648255006) (lf 1153052362329145452) (lf 3154436111)) (node (lf 59928820162635) (lf 1080976068271833164) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960527) (lf 1044909887320621064) (lf 7449960527) (lf 7449960527))) (node (node (lf 9530605704) (lf 963864889196724268) (lf 9002893903664964468772) (lf 9530605704)) (node (lf 9002857884217955877012) (lf 7084360466799689891884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1130533258775068692) (lf 1761367) (lf 1761367)) (node (lf 135805928128694) (lf 6051207674188580175886) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 31337759301653) (lf 1008911876090257472) (lf 9076861025044543668262) (lf 31337759301653)) (node (lf 11584834534455200006170) (lf 864786791604420654) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 794719) (lf 1130531062973005892) (lf 794719) (lf 794719)) (node (lf 3408153) (lf 1071938082556870676) (lf 3408153) (lf 3408153))) (node (node (lf 88255274414894044026257412) (lf 6641611576436974796824) (lf 1153051260133146692) (lf 88255274414894044026257412)) (node (lf 55531042086981) (lf 7896071254737473241142) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 9002686722688942260232) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8560172038198548529174) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 9003056025554968707094) (lf 77978150488493595035746308)) (node (lf 7046750245) (lf 7379517368183718068248) (lf 9076897071433748742214) (lf 7046750245)) (node (lf 118210990497927) (lf 1080963973643927606) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 738665111048454152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900803497552822404) (lf 963853888912908312) (lf 127557845188640) (lf 900803497552822404)) (node (lf 7583686701) (lf 7084369466302363254814) (lf 7583686701) (lf 7583686701)) (node (lf 44535523139655) (lf 1130511267736879112) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 9076897037348888281096) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980840614172431630340) (lf 878301994975412276) (lf 1108004266595762212) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 7896071249239915102252) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 138004547862560) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 210014640652350) (lf 1153011674090078222) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119309428007061) (lf 963882483530252364) (lf 1044936275599687736) (lf 119309428007061)) (node (lf 12953559213) (lf 1008901980485746734) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 138004682096720) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326259) (lf 1044916484390387732) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1044925280483049504) (lf 1089541)) (node (lf 3154485291) (lf 900803493995544600) (lf 1108015258624950352) (lf 3154485291)) (node (lf 57729259970569) (lf 963875879145553984) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 13758472331) (lf 918841536971112478) (lf 140753461166112) (lf 13758472331)) (node (lf 12282388627) (lf 900806792127774750) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 1130494775330652172) (lf 62128917192783) (lf 62128917192783)) (node (lf 16309182643) (lf 6789140486433576091660) (lf 16309182643) (lf 16309182643))) (node (node (lf 84022336846697872777953286) (lf 1008905279020490804) (lf 8560118003799113007142) (lf 84022336846697872777953286)) (node (lf 3825655833) (lf 1008900880974069804) (lf 3825655833) (lf 3825655833)) (node (lf 778315) (lf 1130538757407031332) (lf 778315) (lf 778315)) (node (lf 3350935) (lf 1153030365788028942) (lf 3350935) (lf 3350935))) (node (node (lf 18144022421519) (lf 123158389325908) (lf 1153052358839484472) (lf 18144022421519)) (node (lf 12953575607) (lf 864790090139303988) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130534364192292972) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 6125057705276382412822) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221666949) (lf 3539325) (lf 101160438923296) (lf 13221666949)) (node (lf 130303739125925) (lf 8265105198911463276568) (lf 1108019663248212084) (lf 130303739125925)) (node (lf 1044953874296258696) (lf 1080973869248528456) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 9002893888271801679880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105863866925062) (lf 878301994438541356) (lf 972878685588095012) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 8855401012569777553438) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 137998239399950) (lf 14430134419) (lf 14430134419)) (node (lf 974963) (lf 1062926485121794060) (lf 974963) (lf 974963))) (node (node (lf 118208171532423) (lf 900825483422752832) (lf 1044926379995037734) (lf 118208171532423)) (node (lf 105565532897460) (lf 8855247898978539700270) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510321749) (lf 138003206307896) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7305586274501646270484) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 8855148807692109463576) (lf 140750642348100) (lf 303139)) (node (lf 140750441922744) (lf 1008905279020580916) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 8707529810309797806088) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 1153012774138593302) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10134610055) (lf 878297595049787416) (lf 140750642249760) (lf 10134610055)) (node (lf 61026049777679) (lf 7084333437505344225310) (lf 1153056760912593012) (lf 61026049777679)) (node (lf 59928820162573) (lf 117653516222542) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058031) (lf 1107960283043332104) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1163400) (lf 1008900880973979692) (lf 8560181053094384680996) (lf 1163400)) (node (lf 65424767508503) (lf 810742496564248620) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 137998775877654) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 78070694543374) (lf 7986913385) (lf 7986913385))) (node (node (lf 18143619751945) (lf 918844286085726280) (lf 972885284000137272) (lf 18143619751945)) (node (lf 2056381) (lf 7527172397661583638574) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1130538759554515012) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 738671708118220820) (lf 3408159) (lf 3408159))) (node (node (lf 1026919682631049378) (lf 7527055291976643887128) (lf 1044943972181082182) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 900819986267308086) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 747672307484590088) (lf 7047274535) (lf 7047274535)) (node (lf 3490133) (lf 891795194960723990) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 9076861016248450646038) (lf 1335429)) (node (lf 3825524745) (lf 7896026202248525037592) (lf 129756868477008) (lf 3825524745)) (node (lf 1035937878814244998) (lf 7527172407557188288576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 860233) (lf 9002749773083725561864) (lf 860233) (lf 860233))) (node (node (lf 11476770955) (lf 1080971123154092056) (lf 135254426697760) (lf 11476770955)) (node (lf 532525) (lf 819741999237611550) (lf 532525) (lf 532525)) (node (lf 61028197556295) (lf 118756382826504) (lf 61028197556295) (lf 61028197556295)) (node (lf 141303419363561) (lf 738667307118886924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876933) (lf 900827139937992756) (lf 9003056033251550101540) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 900814488709169196) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441666201) (lf 138005219033120) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303419248833) (lf 1153012773601722382) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 972878684850667656) (lf 1080976068271767619) (lf 1107986671322398776) (lf 972878684850667656)) (node (lf 1548461) (lf 8855446057362144362542) (lf 1548461) (lf 1548461)) (node (lf 140752589668568) (lf 138004280311912) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506485) (lf 8707908119275567382548) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 1107975676205760544) (lf 2483134469)) (node (lf 15772000427) (lf 918817892102406168) (lf 140753863868496) (lf 15772000427)) (node (lf 128106595147973) (lf 1008911876090396736) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613))) (node (node (lf 11610988677) (lf 107212987596830) (lf 6789149506826970382372) (lf 11610988677)) (node (lf 1482805) (lf 918821190637289502) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 138003205947404) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679253) (lf 7231952416195958210572) (lf 7852679253) (lf 7852679253))) (node (node (lf 100615582834835) (lf 107214598160438) (lf 882796791798988838) (lf 100615582834835)) (node (lf 3825639449) (lf 1080958476085788716) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 3547567) (lf 1071934784022380558) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572064459407374) (lf 1080987063388209187) (lf 891820483728162884) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 7527172400960118521908) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 1130537662861443182) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 738672807629848598) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 3441023) (lf 1071957873766367264) (lf 2617319431)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 9003074085033454960744) (lf 130303739076749)) (node (lf 7181279307) (lf 8265105225299742343240) (lf 7181279307) (lf 7181279307)) (node (lf 8855504637150434525356) (lf 972886380290555912) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11745222795) (lf 900827139401121836) (lf 9002839860469435924516) (lf 11745222795)) (node (lf 134702591025317) (lf 7084333445201925619756) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 1130537656418992142) (lf 46734814781461) (lf 46734814781461)) (node (lf 974903) (lf 8707908114877520871436) (lf 974903) (lf 974903))) (node (node (lf 7895918115861830975622) (lf 918841539252813888) (lf 1044953871946678310) (lf 7895918115861830975622)) (node (lf 105565532881048) (lf 819750794927980590) (lf 105565532881048) (lf 105565532881048)) (node (lf 761941) (lf 1130537659237564472) (lf 761941) (lf 761941)) (node (lf 3326223) (lf 9002686729286012026900) (lf 3326223) (lf 3326223))) (node (node (lf 1351843) (lf 7084324427007554584600) (lf 1098997069488488516) (lf 1351843)) (node (lf 614467) (lf 1080962874132299828) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 675614713043927048) (lf 15638241445) (lf 15638241445)) (node (lf 3457357) (lf 972878684648570902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355901063) (lf 878301993096364056) (lf 1062958370958917664) (lf 13355901063)) (node (lf 131403384971407) (lf 783713202218582046) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 1080981565829988430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957436268718) (lf 140751984984072) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5570224147) (lf 810743601377476654) (lf 1153030367264423972) (lf 5570224147)) (node (lf 93694038668630720082395158) (lf 7084369473998944649260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748167) (lf 1130533258909286422) (lf 119311441748167) (lf 119311441748167)) (node (lf 1693418338862825528) (lf 140747018076174) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10330428900450345598996) (lf 109956800512067) (lf 9002893914660080746552) (lf 10330428900450345598996)) (node (lf 1466539) (lf 8265042160611307880494) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 118760543928347) (lf 15101321431) (lf 15101321431)) (node (lf 3178785) (lf 972878684514353172) (lf 3178785) (lf 3178785))) (node (node (lf 1368103) (lf 8264925054926368129048) (lf 140750776565830) (lf 1368103)) (node (lf 918844288368394372) (lf 8855337975369133785142) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7986798663) (lf 74772159660040) (lf 7986798663) (lf 7986798663)) (node (lf 3490135) (lf 1153030366324899862) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1153055655092715542) (lf 1335431)) (node (lf 860197) (lf 7527136356769936703512) (lf 17181638736) (lf 860197)) (node (lf 44535120453701) (lf 8265042170506912530496) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957033582820) (lf 7231871349203642138632) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 909820592747806859) (lf 783715955963707422) (lf 1099005860212703264) (lf 909820592747806859)) (node (lf 1369155863667130412) (lf 7379562407478526738462) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 100948774286038799349235726) (lf 1130534357481406472) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140753663541484) (lf 891789696731185164) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237015) (lf 98961281540148) (lf 9076861023945032040484) (lf 1237015)) (node (lf 35737953558581) (lf 8855337969871575646252) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687640) (lf 1130511269615927332) (lf 123159866687640) (lf 123159866687640)) (node (lf 141303352131776) (lf 8781478919489890746382) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12684796045) (lf 117653516173379) (lf 1098997068683182136) (lf 12684796045)) (node (lf 4362592287) (lf 819754093462863924) (lf 4362592287) (lf 4362592287)) (node (lf 843811) (lf 138005219836022) (lf 843811) (lf 843811)) (node (lf 3506487) (lf 828744798566613014) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 91264834125856) (lf 9463472261)) (node (lf 1417261) (lf 8855355973274968883224) (lf 1099005866923688040) (lf 1417261)) (node (lf 128106595147913) (lf 8855446067257749012544) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584194605) (lf 9076626821371245559816) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758734477) (lf 1008913529518686238) (lf 8560036937906308562980) (lf 13758734477)) (node (lf 64325255864341) (lf 8855355976573503766558) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078771784) (lf 1130537656284774412) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7852433461) (lf 1153022669072302092) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171548823) (lf 963877534855512118) (lf 9076680881059448520742) (lf 118208171548823)) (node (lf 532537) (lf 6715425586424339398702) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 1130533259983028262) (lf 1827027) (lf 1827027)) (node (lf 3227913) (lf 8707908115977032499214) (lf 3227913) (lf 3227913))) (node (node (lf 122058542669966) (lf 6715326495137909162008) (lf 9002902928456405270596) (lf 122058542669966)) (node (lf 4362543137) (lf 8855337974269622157364) (lf 4362543137) (lf 4362543137)) (node (lf 8929278100447367282850) (lf 140754334679156) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 8781388851895389683734) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4764852231) (lf 13086916643) (lf 891820483057057824) (lf 4764852231)) (node (lf 1062952877763674252) (lf 7527046288075924013086) (lf 1153052362060709992) (lf 1062952877763674252)) (node (lf 13758980235) (lf 1008918473160114252) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 9002902895471056437256) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 94563235029036) (lf 882795692287361060) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 783720898799976492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879316) (lf 1130494775867523092) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805995245751) (lf 1153052355886694412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7896026205551422750854) (lf 107215269298240) (lf 140751985229862) (lf 7896026205551422750854)) (node (lf 516147) (lf 8855256906177794457646) (lf 516147) (lf 516147)) (node (lf 1810637) (lf 107757508788251) (lf 1810637) (lf 1810637)) (node (lf 3211543) (lf 891794094777696276) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 774702704428941336) (lf 9076843027138708570180) (lf 1351717)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 675614716265152520) (lf 16443547845) (lf 16443547845)) (node (lf 3178833) (lf 9076626829067826954262) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1677795335) (lf 900803493190197272) (lf 140750776483872) (lf 1677795335)) (node (lf 131404458745999) (lf 6715425577628246376478) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 8855446079352376918102) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856946281) (lf 9076842994153359736840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013723795) (lf 900827139535339566) (lf 1071946878650286116) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 819749695819005996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 137999849668640) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056435) (lf 7305649321597894688782) (lf 2056435) (lf 2056435))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 972886383511781432) (lf 84122774184073)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 53332689952801) (lf 1130534361642156102) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 882786896194338836) (lf 3162407) (lf 3162407))) (node (node (lf 127005875364007) (lf 7379508360984463310872) (lf 1098997069622706246) (lf 127005875364007)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1071931485487104008) (lf 15638257863) (lf 15638257863)) (node (lf 3490139) (lf 1107967979624726550) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 1108004265656238102) (lf 286725)) (node (lf 8486322024707295297670) (lf 8264952076524132401176) (lf 9003074066341757288518) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 1080963973643878454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 6789140484234552836104) (lf 16577781959) (lf 16577781959))) (node (node (lf 10268778629) (lf 107212584894488) (lf 134148203872288) (lf 10268778629)) (node (lf 1071961176664227982) (lf 810734799982854174) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097464460) (lf 1130494775062216712) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584211025) (lf 1153051256106614792) (lf 7584211025) (lf 7584211025))) (node (node (lf 46730922074117) (lf 1008901980485607470) (lf 1062968270321975332) (lf 46730922074117)) (node (lf 101717107859607) (lf 7527136367765052981292) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 16844980256) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914457788476) (lf 8781388847497343172622) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 119309428007063) (lf 112155823800387) (lf 9076689898154307928120) (lf 119309428007063)) (node (lf 499765) (lf 1008901980485697582) (lf 499765) (lf 499765)) (node (lf 1585320401323032608) (lf 138004279394384) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 8707754996888236507156) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3244399) (lf 891802890870751264) (lf 1335443)) (node (lf 860169) (lf 8855301930079440338968) (lf 140753058463824) (lf 860169)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 8707610875103090622472) (lf 7449976939) (lf 7449976939))) (node (node (lf 1207006484530044932) (lf 878307491057238046) (lf 1108015258624950304) (lf 1207006484530044932)) (node (lf 12282405043) (lf 8265006123018195828766) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434573) (lf 1130484879725854732) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662547) (lf 1071933684510359564) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447000599) (lf 963869282075697204) (lf 1153055656032239652) (lf 47832447000599)) (node (lf 4362543159) (lf 8855355984270085161004) (lf 4362543159) (lf 4362543159)) (node (lf 761939) (lf 1130533259848810532) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 9076680867865308987406) (lf 3195139) (lf 3195139))) (node (node (lf 14765490316) (lf 117653516222531) (lf 9003056044246666379320) (lf 14765490316)) (node (lf 4228243487) (lf 7379562419573154644020) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 1130538761970434152) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 1071939182068498454) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 3441021) (lf 1107976775717404704) (lf 11074117765)) (node (lf 7315234829) (lf 963853888913047576) (lf 140753327816812) (lf 7315234829)) (node (lf 1044953874296258756) (lf 109956800561224) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873101) (lf 8560172030501967134728) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794827) (lf 810742495423397932) (lf 7231952429390097743908) (lf 43432789794827)) (node (lf 101716973740197) (lf 1008893184392724510) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704933395) (lf 1130504671069667342) (lf 5704933395) (lf 5704933395)) (node (lf 134706416615604) (lf 8707754992490189996044) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118208171532435) (lf 1080963977066709046) (lf 9076689888258703278118) (lf 118208171532435)) (node (lf 106115288719513) (lf 810743596075876398) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1130511270958104632) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 1153056754067488782) (lf 3195149) (lf 3195149))) (node (node (lf 1297071879269629976) (lf 711652309645639704) (lf 1062957271447371844) (lf 1297071879269629976)) (node (lf 1153027620231151800) (lf 8855355988668131672116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 666607517010395144) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 747680006884605974) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 878296495538143256) (lf 1071964470836232224) (lf 10134560903)) (node (lf 7449468967) (lf 8855211861385427648542) (lf 1153055660864077932) (lf 7449468967)) (node (lf 59928551710789) (lf 8265105227498765598796) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 1062924286098538504) (lf 7449731119) (lf 7449731119))) (node (node (lf 9530605704) (lf 963864884029186092) (lf 1153029267752779812) (lf 9530605704)) (node (lf 9002857885867424645268) (lf 7379508371979579588652) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426781003847) (lf 1130534358286712852) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 1153003977508569102) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143619768329) (lf 1008913531800387648) (lf 9076897053841562697766) (lf 18143619768329)) (node (lf 1564861) (lf 7896071250339426730030) (lf 1564861) (lf 1564861)) (node (lf 6510338079) (lf 1130533261996294212) (lf 6510338079) (lf 6510338079)) (node (lf 3424537) (lf 1107966880112705556) (lf 3424537) (lf 3424537))) (node (node (lf 99517413499013) (lf 6715398552731947221016) (lf 1153052359644790852) (lf 99517413499013)) (node (lf 46734412128261) (lf 8265006136212335362102) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 9076473698983914684424) (lf 7449944167) (lf 7449944167)) (node (lf 3391829) (lf 8707745990788493377558) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 1153049058022850582) (lf 1106053)) (node (lf 466983) (lf 7527091320773662916632) (lf 1153055658313941062) (lf 466983)) (node (lf 127008023044231) (lf 8265105215404137693238) (lf 127008023044231) (lf 127008023044231)) (node (lf 1908841) (lf 972867688592605192) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 963877532842246168) (lf 129756868476960) (lf 1006739467)) (node (lf 532527) (lf 7379517371482252951582) (lf 532527) (lf 532527)) (node (lf 61028331806791) (lf 891787497707888648) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584161873) (lf 1153055654153191432) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268876947) (lf 864790095440904244) (lf 140751985213476) (lf 10268876947)) (node (lf 7010591510958326464662) (lf 8265006130714777223212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 130849265942555) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 210014640521278) (lf 7305658328797149446158) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119309428007049) (lf 1008918477656555596) (lf 1062950674377605176) (lf 119309428007049)) (node (lf 1581245) (lf 1080959575597416494) (lf 1581245) (lf 1581245)) (node (lf 123709958095064) (lf 138005084799056) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375413) (lf 1062930883168305172) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1062939679260966944) (lf 872488965)) (node (lf 3020251147) (lf 7896107267041817853976) (lf 140753326932048) (lf 3020251147)) (node (lf 57729796874249) (lf 1008911876090347584) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 7305739390291907379208) (lf 15906726059) (lf 15906726059))) (node (node (lf 11610988683) (lf 86866653634590) (lf 1108019656671526944) (lf 11610988683)) (node (lf 16308953267) (lf 900806792530427934) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1130504670935449612) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 738667310071709708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517438318590189256710) (lf 1008913530995081268) (lf 8707691956389057855526) (lf 84023517438318590189256710)) (node (lf 4362543157) (lf 1080958476085739564) (lf 4362543157) (lf 4362543157)) (node (lf 778267) (lf 140754334023716) (lf 778267) (lf 778267)) (node (lf 3416479) (lf 118756785913870) (lf 3416479) (lf 3416479))) (node (node (lf 86441664234464075638292494) (lf 131948912214083) (lf 9076897063737167347768) (lf 86441664234464075638292494)) (node (lf 12953575599) (lf 7896071253637961613364) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 1130537662727225452) (lf 1892547) (lf 1892547)) (node (lf 3522881) (lf 6789140491931134230550) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 118759604289568) (lf 13221798021)) (node (lf 130303739125901) (lf 8855401009271242670104) (lf 140753864687732) (lf 130303739125901)) (node (lf 1044953874296242312) (lf 963880277192114248) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057627309) (lf 9076680864566774104072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9961593105864873598986) (lf 864785697394393132) (lf 8560118002699601379364) (lf 9961593105864873598986)) (node (lf 103916265447589) (lf 8855446048566051340318) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309182611) (lf 1130531059349127182) (lf 16309182611) (lf 16309182611)) (node (lf 7986896983) (lf 1062968268711362572) (lf 7986896983) (lf 7986896983))) (node (node (lf 118209782210711) (lf 900827140743299136) (lf 1062940778772955174) (lf 118209782210711)) (node (lf 864792845495992472) (lf 7084369475098456277038) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321741) (lf 1130531062167699512) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 675621313334919188) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 6420241640352802766872) (lf 1044953873959944260) (lf 319523)) (node (lf 140750441906360) (lf 1080962874132250676) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 8781316786604770230280) (lf 15906709733) (lf 15906709733)) (node (lf 3375437) (lf 7231952421693516349462) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208351879) (lf 810731500307120152) (lf 108857020432416) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 7379481342685233922078) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 123151745450062) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957436268774) (lf 140746615816200) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1147016) (lf 1008913530458210348) (lf 8781541981979301953572) (lf 1147016)) (node (lf 30239992635415) (lf 7896017206044386557996) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672326) (lf 1130493676490096662) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913337) (lf 118756785520654) (lf 7986913337) (lf 7986913337))) (node (node (lf 31338296188949) (lf 918844280247222339) (lf 8560172056890246201400) (lf 31338296188949)) (node (lf 1564851) (lf 900815588220796974) (lf 1564851) (lf 1564851)) (node (lf 778319) (lf 140750642249755) (lf 778319) (lf 778319)) (node (lf 3440927) (lf 8560027921910960783380) (lf 3440927) (lf 3440927))) (node (node (lf 1026915284114751620) (lf 783709903281045528) (lf 1062958370958999622) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 900819986669961270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 828737101985218568) (lf 7986864231) (lf 7986864231)) (node (lf 3359063) (lf 8560181045397803286550) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1153051257046138902) (lf 1597573)) (node (lf 7046750217) (lf 8264961083723387158552) (lf 130856380121168) (lf 7046750217)) (node (lf 8486466154191170060422) (lf 900825483825446976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404873) (lf 9076536749378697986056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624254603) (lf 774708756708950046) (lf 17181638688) (lf 13624254603)) (node (lf 925741) (lf 7896026205547059920926) (lf 925741) (lf 925741)) (node (lf 61028197556239) (lf 138003205914632) (lf 61028197556239) (lf 61028197556239)) (node (lf 141303419347177) (lf 747674506507845644) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957909) (lf 918833290969448500) (lf 9076843009546522525732) (lf 12147957909)) (node (lf 9076653869361651826838) (lf 900814489111822380) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622395033) (lf 17181925408) (lf 123709622395033) (lf 123709622395033)) (node (lf 17248944352) (lf 7305739393590442262542) (lf 17248944352) (lf 17248944352))) (node (node (lf 972878684850651272) (lf 1080976073842098252) (lf 140749837041720) (lf 972878684850651272)) (node (lf 1564735) (lf 7084369478396991160372) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 138004548747372) (lf 140752589652184) (lf 140752589652184)) (node (lf 3522869) (lf 1153049057888632852) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 140748494503968) (lf 4630618117)) (node (lf 11745452171) (lf 918817892505059352) (lf 140753998102608) (lf 11745452171)) (node (lf 110514274869385) (lf 1080969471202066496) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742797) (lf 8707691939896383438856) (lf 7315742797) (lf 7315742797))) (node (node (lf 13758472325) (lf 963857187447791646) (lf 7305658340891777351716) (lf 13758472325)) (node (lf 29140480991253) (lf 918821191039942686) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901350691461298487368) (lf 1130531059214909452) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 958549) (lf 828739302619283468) (lf 958549) (lf 958549))) (node (node (lf 118207768879251) (lf 100061195821110) (lf 972885282792177702) (lf 118207768879251)) (node (lf 466997) (lf 8265105209906579554348) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 137999850012710) (lf 1810643) (lf 1810643)) (node (lf 3383707) (lf 140747018469390) (lf 3383707) (lf 3383707))) (node (node (lf 104464276177038) (lf 6346391613663047041048) (lf 972886384317087812) (lf 104464276177038)) (node (lf 12819226783) (lf 900818886755680308) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 1130538762373087342) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 972867689532129302) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764803079) (lf 3473791) (lf 1098979471933243424) (lf 4764803079)) (node (lf 846771849111306380) (lf 6715389548831227346974) (lf 9076861061328427384936) (lf 846771849111306380)) (node (lf 5167996939) (lf 8855401035659521736776) (lf 5167996939) (lf 5167996939)) (node (lf 1080994218401956012) (lf 8560181037701221892104) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10671480967) (lf 918828892922937388) (lf 9076626836764408348708) (lf 10671480967)) (node (lf 134702591025301) (lf 7379481350381815316524) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1130538755930636302) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986798679) (lf 9003074034455920082956) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551489900690) (lf 107215269249088) (lf 1062968270456193062) (lf 7896026205551489900690)) (node (lf 516157) (lf 819750795330633774) (lf 516157) (lf 516157)) (node (lf 761933) (lf 140754334187576) (lf 761933) (lf 761933)) (node (lf 3195157) (lf 1153003977911222292) (lf 3195157) (lf 3195157))) (node (node (lf 1368227) (lf 7379472332187444281368) (lf 1108004268743245892) (lf 1368227)) (node (lf 680003) (lf 8265105214304626065460) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 6789077433839769534472) (lf 16443613413) (lf 16443613413)) (node (lf 3490125) (lf 8707691947592964833302) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13356032135) (lf 864780748853870616) (lf 1071965570347876384) (lf 13356032135)) (node (lf 105015105872015) (lf 7895990176750040891422) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 1080987063388209230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436235950) (lf 8707908112678497615880) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10134659219) (lf 810743594935025710) (lf 118758262308900) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 7379517379178834346028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415315) (lf 1130534358420930582) (lf 135804250415315) (lf 135804250415315)) (node (lf 206716105818168) (lf 6125057700878335901710) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 10330428896601853558792) (lf 109964249694280) (lf 9076680890955053170744) (lf 10330428896601853558792)) (node (lf 2056371) (lf 8855337970971087274030) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 138003206422598) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 8707691946493453205524) (lf 3244321) (lf 3244321))) (node (node (lf 3691372583) (lf 8855220865286147522584) (lf 1044953874094161990) (lf 3691372583)) (node (lf 8412634141899923931268) (lf 918834384776822838) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 118756382867464) (lf 6912794663) (lf 6912794663)) (node (lf 3359067) (lf 118757322784790) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1153056754604359702) (lf 1597575)) (node (lf 3825508361) (lf 864774696573861912) (lf 1062977062656868432) (lf 3825508361)) (node (lf 57729259987013) (lf 8855337980866691924032) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 7305658325498614562824) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 810734798842003486) (lf 1108013059601661984) (lf 1155085)) (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 1130537656016338952) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541480) (lf 76971182915596) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 17044108140563) (lf 107214463942708) (lf 1153051257985663012) (lf 17044108140563)) (node (lf 31339772813337) (lf 918828887218683948) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311374549144) (lf 1130512369127571492) (lf 119311374549144) (lf 119311374549144)) (node (lf 141303352131776) (lf 9002839848374808018958) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14832279693) (lf 117660831105102) (lf 1108004267937939512) (lf 14832279693)) (node (lf 532543) (lf 819754093865517108) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 17181925592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 891795194289324054) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 118758396182560) (lf 10000343173)) (node (lf 3020251173) (lf 83568521494552) (lf 1108013066178445416) (lf 3020251173)) (node (lf 128107668906181) (lf 918844280381472840) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 1153022668803866632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11610988677) (lf 1080950779504255006) (lf 8707610890496253411364) (lf 11610988677)) (node (lf 64324987297813) (lf 86867056377886) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396716473473078755400) (lf 1130538755796418572) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443654372) (lf 7305793435686459179020) (lf 16443654372) (lf 16443654372))) (node (node (lf 100615582834823) (lf 1008906378532012067) (lf 891803991053746214) (lf 100615582834823)) (node (lf 4362543129) (lf 7084360467899201519662) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 1153049057485979662) (lf 3326217) (lf 3326217))) (node (node (lf 35736342749209) (lf 7084261376612771282968) (lf 9076689904751377694788) (lf 35736342749209)) (node (lf 11806208975238779568160) (lf 918833285265195060) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876069) (lf 140754334695542) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 9002749780780306956310) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617434119) (lf 711652308504789016) (lf 107757508788256) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 774706002561171486) (lf 1153055660595642472) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 1080976068271784012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7584211023) (lf 9076689871766028861448) (lf 7584211023) (lf 7584211023))) (node (node (lf 96217938911367) (lf 107213927071788) (lf 972885282657959972) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308434414017740820) (lf 1130504671472320532) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805189939383) (lf 1153055654421626892) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 963875884313002048) (lf 8707908129171172032550) (lf 1253401)) (node (lf 516123) (lf 7379562416274619760686) (lf 516123) (lf 516123)) (node (lf 1826911) (lf 138001863278660) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 81369229426708) (lf 3277079) (lf 3277079))) (node (node (lf 3557138469) (lf 7895981166252251250712) (lf 1153049061109858372) (lf 3557138469)) (node (lf 1728707) (lf 7527136373262611120182) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 972859992011096072) (lf 16443547813) (lf 16443547813)) (node (lf 3211601) (lf 1153022669743390742) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4899151881) (lf 900827138058944536) (lf 14496170016) (lf 4899151881)) (node (lf 855780147877691534) (lf 7084360459103108497438) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 1153049057083326472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 918829986596020270) (lf 1098968476817162276) (lf 14161207443)) (node (lf 101717107957927) (lf 7896026213243641315372) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 107756703186971) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056427) (lf 738668409583337486) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 8560181064089500958776) (lf 101715094462613)) (node (lf 4362575925) (lf 8265060175009817395246) (lf 4362575925) (lf 4362575925)) (node (lf 1585320401457348688) (lf 1130537660177088582) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 8560172037099036901396) (lf 3211559) (lf 3211559))) (node (node (lf 819750800901554310) (lf 7527082313574408159256) (lf 1108004268877463622) (lf 819750800901554310)) (node (lf 47834058006599) (lf 8855355989767643299894) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257831) (lf 1098953083653980168) (lf 15638257831) (lf 15638257831)) (node (lf 3318163) (lf 140747555340310) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 140751985098774) (lf 90119)) (node (lf 319525) (lf 8855247886883911794712) (lf 9076861042636729712710) (lf 319525)) (node (lf 98531217821735768159698950) (lf 963870381587464246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781927) (lf 7231862342004387381256) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004101) (lf 83568521404440) (lf 135247849717792) (lf 13490004101)) (node (lf 385069) (lf 8264952079822667284510) (lf 385069) (lf 385069)) (node (lf 8707854107422429315212) (lf 1130504670667014152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 9076870015751124008968) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801155093) (lf 1008913530592428078) (lf 1071975469576732708) (lf 46732801155093)) (node (lf 135802102669479) (lf 864785691690139692) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 14495776795) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1711431637323710524) (lf 9002749776382260445198) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 101715094446217) (lf 112163272949836) (lf 1153030368606601272) (lf 101715094446217)) (node (lf 499757) (lf 1080959575597367342) (lf 499757) (lf 499757)) (node (lf 141302345490649) (lf 138004547862608) (lf 141302345490649) (lf 141302345490649)) (node (lf 3457327) (lf 1153030366190682132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3285391) (lf 90165322481696) (lf 1597587)) (node (lf 7046897673) (lf 7527172385566955733016) (lf 1071986461069115472) (lf 7046897673)) (node (lf 57729796874309) (lf 8855355995265201438784) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535279146) (lf 9002758780282980319240) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1155211) (lf 900827138461597726) (lf 140753326932000) (lf 1155211)) (node (lf 12148170899) (lf 8855301933377975222302) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 137998104789004) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 1107962482066194444) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371463) (lf 963877534721294388) (lf 7231952430489609371686) (lf 47830836371463)) (node (lf 3825655833) (lf 94563637772332) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 1130534359360454692) (lf 761883) (lf 761883)) (node (lf 3293443) (lf 1153029266276384782) (lf 3293443) (lf 3293443))) (node (node (lf 120958896734348) (lf 117660831105108) (lf 1153049060304551992) (lf 120958896734348)) (node (lf 516143) (lf 7527136372163099492404) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 140754334580840) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 1107967979624333334) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 3473789) (lf 882806686598234144) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 1008889885857841176) (lf 1108016364713328750) (lf 90673421238057828838834188)) (node (lf 972888033719779464) (lf 963880277192065096) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873069) (lf 8707745983091911983112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 878300894926897196) (lf 7305739405685070168100) (lf 43433863667727)) (node (lf 101716973740181) (lf 1080950779504394270) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438002440724053245970) (lf 1130511268139532302) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443539636) (lf 1153030365653811212) (lf 16443539636) (lf 16443539636))) (node (node (lf 118209782145171) (lf 1080963973643788342) (lf 1153030367398641702) (lf 118209782145171)) (node (lf 106115288703129) (lf 7896017207143898185774) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126021967398977738) (lf 1130512370469748792) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3244301) (lf 6051207677487115059220) (lf 3244301) (lf 3244301))) (node (node (lf 1297089471455674392) (lf 7895918115857467949080) (lf 1098986069003206724) (lf 1297089471455674392)) (node (lf 1153027620231151800) (lf 98961684283444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 972858892499451912) (lf 7315693605) (lf 7315693605)) (node (lf 3342663) (lf 8781397859094644441110) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208302727) (lf 783715955561054232) (lf 1098986069003108384) (lf 11208302727)) (node (lf 7449468943) (lf 6641611579735509680158) (lf 9076897093423981297774) (lf 7449468943)) (node (lf 59928820162629) (lf 8855401037858544992332) (lf 59928820162629) (lf 59928820162629)) (node (lf 110620845065368920025317422) (lf 1071931485487497224) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9530605704) (lf 963877534184423468) (lf 891802891542118436) (lf 9530605704)) (node (lf 1499191) (lf 7527082324569524437036) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1130537656821645332) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 738668406630514702) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 31338296188951) (lf 1080969474624847936) (lf 7305793459875714990136) (lf 31338296188951)) (node (lf 1548467) (lf 8265006131814288850990) (lf 1548467) (lf 1548467)) (node (lf 6376054863) (lf 1130534361507938372) (lf 6376054863) (lf 6376054863)) (node (lf 3490073) (lf 140747420729364) (lf 3490073) (lf 3490073))) (node (node (lf 125906229502117) (lf 7084333434206809341976) (lf 1153055658179723332) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 8855301946572114755638) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986815079) (lf 1153003977105915912) (lf 7986815079) (lf 7986815079)) (node (lf 3424597) (lf 9076680872263355498518) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 8781713111068560949270) (lf 1138821)) (node (lf 319497) (lf 819738700300075032) (lf 1153056757825585222) (lf 319497)) (node (lf 1035945575462789314) (lf 8855401025763917086774) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584161865) (lf 8560027915313891016712) (lf 7584161865) (lf 7584161865))) (node (node (lf 80396297311661228071944203) (lf 1008889885857701912) (lf 130856380121120) (lf 80396297311661228071944203)) (node (lf 925743) (lf 7527091324072197799966) (lf 925743) (lf 925743)) (node (lf 44535523106831) (lf 1130512367248523272) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 1153002877862707212) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190675) (lf 864790088998453300) (lf 8707908128071660404772) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 8855301941074556616748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509769) (lf 138004682096672) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014103650366) (lf 747675608838094862) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 828746454143238280) (lf 1008918473160097859) (lf 1071957873766563896) (lf 828746454143238280)) (node (lf 12685058221) (lf 8265105211006091182126) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 138005219033168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391797) (lf 1071938082557263892) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1071946878649925664) (lf 1409359877)) (node (lf 11745468587) (lf 8265042148516679974936) (lf 1108016358136594512) (lf 11745468587)) (node (lf 12101532530700077023300) (lf 1080969471202017344) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943819) (lf 828737103596027912) (lf 16040943819) (lf 16040943819))) (node (node (lf 13758472331) (lf 107212987547678) (lf 140753863868448) (lf 13758472331)) (node (lf 16308920467) (lf 8265042151815214858270) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 1130511268005314572) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 972867688861040652) (lf 2007157) (lf 2007157))) (node (node (lf 84023517546404981246148614) (lf 864791194952532022) (lf 1153022670817132582) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 963864884029325356) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1130504672680280102) (lf 680011) (lf 680011)) (node (lf 3449251) (lf 1044913185855504398) (lf 3449251) (lf 3449251))) (node (node (lf 86441664369572614550798358) (lf 1008923970718318659) (lf 1153055657374416952) (lf 86441664369572614550798358)) (node (lf 12953575583) (lf 8265006135112823734324) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 1130538762238869612) (lf 1892515) (lf 1892515)) (node (lf 3547567) (lf 7231862349700968775702) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1044936275599491104) (lf 1105927)) (node (lf 103915460010125) (lf 8855446045267516456984) (lf 140753998905462) (lf 103915460010125)) (node (lf 1663051) (lf 1008916274136907848) (lf 1663051) (lf 1663051)) (node (lf 1080994218402152652) (lf 1153029265873731592) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961593105864873598982) (lf 864785690951942188) (lf 8707691955289546227748) (lf 9961593105864873598982)) (node (lf 134702859493557) (lf 6641611587432091074604) (lf 134702859493557) (lf 134702859493557)) (node (lf 1089988771729391762) (lf 1130533258372415502) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974951) (lf 1098997065730392076) (lf 974951) (lf 974951))) (node (node (lf 118209782145159) (lf 918839882200645667) (lf 1071947978161913894) (lf 118209782145159)) (node (lf 101717040857240) (lf 7379517380278345973806) (lf 101717040857240) (lf 101717040857240)) (node (lf 794717) (lf 1130533261190987832) (lf 794717) (lf 794717)) (node (lf 3260687) (lf 972859992816402452) (lf 3260687) (lf 3260687))) (node (node (lf 352291) (lf 6641602569237720039448) (lf 1062968272469459012) (lf 352291)) (node (lf 565315) (lf 963869282075836468) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 9002677715489687502856) (lf 16443580645) (lf 16443580645)) (node (lf 3391821) (lf 7305739397988488773654) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355835527) (lf 878300893584719896) (lf 118760543928352) (lf 13355835527)) (node (lf 96218744414351) (lf 7527055295275178770462) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 131948912214094) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080995317913796782) (lf 1044953869933412360) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 1080958476085649452) (lf 9002902910864219226148) (lf 1204243)) (node (lf 65424633258007) (lf 8264952087519248678956) (lf 65424633258007) (lf 65424633258007)) (node (lf 12617996332616565440534) (lf 1130512368188047382) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986815033) (lf 1071934784021987342) (lf 7986815033) (lf 7986815033))) (node (node (lf 31337759285257) (lf 918844288233209928) (lf 8707746009480191049784) (lf 31337759285257)) (node (lf 1564843) (lf 900815588623450158) (lf 1564843) (lf 1564843)) (node (lf 6375989279) (lf 140754334285892) (lf 6375989279) (lf 6375989279)) (node (lf 3473695) (lf 7231952420594004721684) (lf 3473695) (lf 3473695))) (node (node (lf 1026919682161262724) (lf 783709903683698712) (lf 1098987168514834502) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 7896107283534492270646) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 882780298318970888) (lf 7449927751) (lf 7449927751)) (node (lf 3408215) (lf 8707754997987748134934) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1153052356557783062) (lf 1138823)) (node (lf 466981) (lf 8855256894083166552088) (lf 134154915053648) (lf 466981)) (node (lf 1035945575395639430) (lf 900825484228100160) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789388489) (lf 1153011673687425032) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476787339) (lf 774706001822973982) (lf 1062977062656868384) (lf 11476787339)) (node (lf 7583834157) (lf 8264961087021922041886) (lf 7583834157) (lf 7583834157)) (node (lf 61028197523471) (lf 1130531058946473992) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153054011731837160) (lf 828739301008474124) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925125) (lf 918833285130903604) (lf 1153049058962374692) (lf 12147925125)) (node (lf 9076653868811560468630) (lf 7896107278036934131756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687688) (lf 1130494776941264932) (lf 123159866687688) (lf 123159866687688)) (node (lf 17248944320) (lf 828740402130911246) (lf 17248944320) (lf 17248944320))) (node (node (lf 253979) (lf 5637783619) (lf 1044953873154637880) (lf 253979)) (node (lf 4362592311) (lf 7379517383576880857140) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 138004682965102) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 9003074038853966594068) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 882796790993436704) (lf 4630683653)) (node (lf 15772016811) (lf 7896125281440327368728) (lf 1062977069904658536) (lf 15772016811)) (node (lf 128107668906183) (lf 8265105220901695832128) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742765) (lf 8781478916191355863048) (lf 7315742765) (lf 7315742765))) (node (node (lf 1417357) (lf 963877533244899358) (lf 747687703466000420) (lf 1417357)) (node (lf 31339638464533) (lf 7896125284738862252062) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502292552) (lf 1130533258238197772) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958517) (lf 8707691942095406694412) (lf 958517) (lf 958517))) (node (node (lf 87421443301511) (lf 107214598209590) (lf 8560172046994641551398) (lf 87421443301511)) (node (lf 3825639449) (lf 8855401020266358947884) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 138003206160422) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 1044953870336065550) (lf 3178761) (lf 3178761))) (node (node (lf 122056462221454) (lf 6420178589958019465240) (lf 8560181070686570725444) (lf 122056462221454)) (node (lf 1581121) (lf 900818887158333492) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 140754334629998) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 8560027923010472411158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1543626759) (lf 3506559) (lf 1107986671322202144) (lf 1543626759)) (node (lf 1062952877763674276) (lf 7084324430306089467934) (lf 1153051262549065832) (lf 1062952877763674276)) (node (lf 5302214667) (lf 8855446071655795523656) (lf 5302214667) (lf 5302214667)) (node (lf 1067481769849749676) (lf 8707754990291166740488) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222791) (lf 918828887084392492) (lf 1153022670682914852) (lf 11745222791)) (node (lf 103915996881045) (lf 7527055302971760164908) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509879364) (lf 140754333843470) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986667575) (lf 9076861010750892507148) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 105564055699520) (lf 1098997067475222566) (lf 7896026202252887867526)) (node (lf 499763) (lf 7896026214343152943150) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 891820483057057819) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 738671705165398036) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 7527046284777389129752) (lf 8707908145663846449220) (lf 1400995)) (node (lf 1614019) (lf 8855401024664405458996) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 7231799291609604079624) (lf 15906676933) (lf 15906676933)) (node (lf 3359055) (lf 8781478923887937257494) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7305658333200028598407) (lf 878307490654584856) (lf 1098987168514752544) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 8264925058224903012382) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1080981565829988436) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 8781695088973470040072) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 1044925280483409956) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 7527091331768779194412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 1130537656955863062) (lf 119311441748119) (lf 119311441748119)) (node (lf 206716105719864) (lf 6789140487533087719438) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 10330428900450345598984) (lf 963880284506996808) (lf 1153029269094957112) (lf 10330428900450345598984)) (node (lf 2056363) (lf 918829986730311726) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130531063107223622) (lf 14967038111) (lf 14967038111)) (node (lf 3277089) (lf 9002839851673342902292) (lf 3277089) (lf 3277089))) (node (node (lf 88859811120685952352403462) (lf 6715425574329711493144) (lf 1062968272603676742) (lf 88859811120685952352403462)) (node (lf 1026930679425286276) (lf 918834385179476022) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1044909887320227848) (lf 16040927463) (lf 16040927463)) (node (lf 3391835) (lf 1044917583902015510) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 747687700647411744) (lf 1204363)) (node (lf 7046733833) (lf 864774696976515096) (lf 1071984262045827152) (lf 7046733833)) (node (lf 40136939708425) (lf 918839882334961728) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033582792) (lf 747672310303211528) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 42334217674763) (lf 878300893987373086) (lf 140753058463776) (lf 42334217674763)) (node (lf 3691421747) (lf 864777995108745246) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644899552838074382) (lf 1130538755527983112) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140753663525096) (lf 118756651302924) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 17044108140551) (lf 98966985932852) (lf 9003083054849314373668) (lf 17044108140551)) (node (lf 3825655861) (lf 918828887621337132) (lf 3825655861) (lf 3825655861)) (node (lf 1008925627905540248) (lf 137999715794980) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141303352131776) (lf 1153022669206519822) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12617678988) (lf 123151745400899) (lf 140751985377336) (lf 12617678988)) (node (lf 4228309039) (lf 7896026217641687826484) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130533264412213352) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 82468741054486) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 1044926379994693664) (lf 11074084997)) (node (lf 24741897609229) (lf 963853888912998424) (lf 1071986468182671468) (lf 24741897609229)) (node (lf 119310502109321) (lf 918844280784126024) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315693613) (lf 7305793433487435923464) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758472325) (lf 783720904101576748) (lf 9002758795676143108132) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 963857187447881758) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 140754333827084) (lf 1728595) (lf 1728595)) (node (lf 134706416615604) (lf 972885281047347212) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879239) (lf 1008906378532118582) (lf 972886382303821862) (lf 118207768879239)) (node (lf 466969) (lf 7379508373079091216430) (lf 466969) (lf 466969)) (node (lf 2056415) (lf 1130537658029604902) (lf 2056415) (lf 2056415)) (node (lf 3490059) (lf 9003074035555431710734) (lf 3490059) (lf 3490059))) (node (node (lf 53328528793625) (lf 7379409281792660979736) (lf 1153030369411907652) (lf 53328528793625)) (node (lf 141300197744825) (lf 918833285667848244) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315726437) (lf 666607513789169672) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 9076536757075279380502) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764917767) (lf 878288798956634136) (lf 118760409694240) (lf 4764917767)) (node (lf 1062952877763625100) (lf 774706002963824670) (lf 1153056760107286632) (lf 1062952877763625100)) (node (lf 1679437) (lf 963882476215369804) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 1153030365385375752) (lf 7584210991) (lf 7584210991))) (node (node (lf 783713206178758790) (lf 94563637682220) (lf 8560172045895129923620) (lf 783713206178758790)) (node (lf 9002857885867424759956) (lf 8264925065921484406828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 137998642053140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928259798) (lf 6051198666989325418510) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 18143619768341) (lf 963875879145463872) (lf 9003056034351061729318) (lf 18143619768341)) (node (lf 417835) (lf 7527136368864564609070) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 118760409694235) (lf 6510338135) (lf 6510338135)) (node (lf 3293463) (lf 118757188173844) (lf 3293463) (lf 3293463))) (node (node (lf 29140078338053) (lf 8264916047727113371672) (lf 9003074065242245660740) (lf 29140078338053)) (node (lf 1613893) (lf 864791189248278582) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8559964864919107715080) (lf 15369543845) (lf 15369543845)) (node (lf 3244369) (lf 7305793441184017317910) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 918817891968114712) (lf 127550328799264) (lf 9740205143286557491204)) (node (lf 1071961176664260774) (lf 7379508364282998194206) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464516) (lf 1130481580922486792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211053) (lf 8781713103371979554824) (lf 7584211053) (lf 7584211053))) (node (node (lf 945853788350218387) (lf 95663149309998) (lf 1107975676206120996) (lf 945853788350218387)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 138001863180320) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790492) (lf 972867688995258382) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 119307280507029) (lf 1080973874818842696) (lf 8707755016679445807160) (lf 119307280507029)) (node (lf 4362575917) (lf 8855355985369596788782) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457348640) (lf 1130538759688732742) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 1153029266679037972) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531652258) (lf 810731501045317656) (lf 8707908146763358076998) (lf 1035927981531652258)) (node (lf 98531217821735768226848834) (lf 100061195911222) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577847527) (lf 1107960283042938888) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 1044953870872936470) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p38565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5436147bd80aa0f440ea85fd263a080c7d9830721fe4efc3de883b0e6e43d402a802b278201fa9f3c2650ccd4c56183820282fb05f498a46718d1e17dc33853e58d1e4c129eac3d727a9440634a9100a7c708dc1bc53e18bf60f6421b8412a7bf1a8c36f53d580964f529eec5fd26394f6e1dd9026a7b30c2c9ebc4ff0dc500ae015803121b60f5c2e893d5887a0fda9e9d0fb0d2644029e8c7b30f7d4f3e3d187c6a79b1ff43c053cb831a43d29e4c53d08fd4f1e2d88676a78b19449a8c5b10d79142e1ec843526a11426284853b0a154bde03a92f68bb71a8c2ed85ba8ebb0f3c02f841d09d64efc3ae812ea787176c9a953c182ca409a3e1c3d1080a04b43aec75d0f854efe2f984eb08094ef60c193bb80ca022a18ac60500d21052189c31306da0c529dcc5cf0c391d36417874ca76f13f420a53b5802200340a853b3801a054a207c3d9081d1d76413875c85cb01bc20942e185ca0d9c17053b18ae61632970c07525c14ebe09d85770a0d4eb627d840ea7570e041c38ae2a75341340acc16f1ebd05560ac801902a94e9e19686c6a74b074c02281e88d8f0cfc19d89f88d831b1c2d186c08cb3007c05792908cab19642d086548f0b20b43c253a3834203d494853a18e2e164a9cfc5df03e14e76314866ea7370d949ccc57503754e5e2ac937c840b0ecc1da8204a72b0ec4186539381ea054a9c8c59f0b4219ba9c7c5d7259d1b9e07a81188dc71b8c2d586e6a71b15642c6459587ae155c1fc45938b2a14cc2c9538b85ee214c3ccc8370f314e261eb85db07f14e1e2cf866ea70b0f5c2ef83f8a7071b8436f830b0a094e061848504a6ff0eb4337537d8aea16329bdc1d7046200a29bcc5f70cd94dde1d683c2a6eb006c2dd53738bea100e1e88402a6e3492c378919ca6df0f440308404a6db0a941bc536b8dda465a9b4c1d50c0616ea9b3c3bf0e2d4d9607e84f7099d4d8e301806704014d86045806301d14d7e9a387daa6bb1ef441d8736909b213442787e2a6b736349acc6eb1b1d339e2168421191d0ade6a982b719cd4d5e26b9355908a1f9e41b87e6a6a70f5c21f935180820fda99cc5bb0df61a9c2a352858baa1a44327928508fa4ce4328534f8bee186a420c32b067a2f6a396c8410e5a20042bf4835908a1bd4397c72f10694d361c08700a697153c37f5349879e0fa21ffc3d107fd4d1e41d87bca68b4d1481f820720554d1610d8211203d4d0e60e8ab1037a28c27a4c16b02ca05c47a4534184fa19c299fc50d0a394cf61c28700a50b4cfc34885d50ca2193c34887150b12161c38b838b0baa4d0424085450ce64b0c94292b7045e4cf29a0c5d508f21a9435e533f8d221754328864f0e2e1c541c5855726721634126853f0ce64b0c94292b7267b1afc1648378a6770f3c2e0842707d14ce638b838b0ce64b0c94292b7045e1afc1698254a66f11442a684708ef70ecc3bd5335832e0e8409081aea667065c1d280c703614cc63688708a65f0e1c3208704a65b201440387aaa657152c2be532989e24c9e3f8876c879b074c01f85dd05a607ba1e5c3cd06ca0f2a992c04b07e5105e0398416a6471604990c70f0ecb49e43ff4501906e1d9220bc3d90a02181420b531f8ba20fc298ec1d5060a080a98dc2ad06f14c660258118a62f007c0a9531581ea055a989c43326154c4611782548eab20f43aa482190762082987c5df009a0fd2986c7fd0f714c2e2fd93068ef303dc1bc472b8e561de2984c3d908214c1e1ec8412a6071804304827ea5ef0f649814769a5ee1da2946c65b05051dbe398876e8fb34a343ec53058c5219b2981c60908254c063038202a5ff075410252fd81f6054297dc0f502a14be62ac926ea5ef213c3ff52f58b621afa979c22f05054bc630292ef87b2105a976d2df0b014bae1ec8609082d4ba60ea860904094b9e1c683c8a5cb1ed43a3c82f0e8d1f5e42787d6a5c71edc3abc8270ead206e417881a8f2b155c24047338e661e523d9c83d0f654b8630482028fdb213c3f647318e621f6296fd28110014b763f6884f107d1fce40387f28fe31cbc3f852db8fe6201c3cd52d98ab64b5e1c681a4a4e3156c93852d58d6e0e1438152d386324b461c683c2a59f18a432852cda4f21c32965c791106e2112352c6fb0d4a151a964c22f04fd4b1e2fc8618a58b1b4c85646218b3e1b8230fc61f0b3e1882961c5ab0b6219b2960c59f0b4219b295fc56d250d4af62ff86e08e6b1cd4426870ea57749e441f52b98ada197438452b787160f0a95ac34724ed4ace0eb81d906f14ac6198856d073a1974956d2ad07794abe117825aa55b49cc38752ab88b6151a954c7350f2e0bda953d29907791e3e421878ea54b0f6c1ee8546a547130426d52a1898213c294fc2a5253b08bc1c78378a53704040b95299a5021e9a94bc33d066227ea94ac391022a068a949c38f04b54a460d281a107220462947c29f05ed1dee09c81b88ceb20ec3bd46738ce616a433a47ad8e661eb2405c65d0ada1b4c38447238e46202c2ce528d905a21523c3c82d0f0d4a2e32f92898ae21c3a943c65d0e1d4a161d68716a50703d401452819086210293fc7a524fb213c3b4527b90ae1dc64038770a4f3213c426527787120f0a93ac38f04ad49ce426884f0f4949c6060926f87260692936c4ab0ac216022c2c45908fd160e2c285230b05) (ReplayFast.packedGroup 6 0x175c9fa50fb87624a7a86dc06703aa4d8c301827104ee4faa164c2c921e91e0e03390f685930b247b5475d8f461e0a164ce0b0592062401e90e70056019c87d8fb327b2432487b879d21fe10fc37590db21fa0b541a7811905ce03bc3ae50fb805643ec86493cb8dde43fc30384ff27954fce07a80290172156c22d8484a7d7080c9f0c2fd06f10b261648f6b9ed642da813c5ff0dbd3dae108802a8f87010421f93bc859343d470593e100ce439c015818d0592106420e808b0082436a164ce0b27c2063403390f721fe07547b5802b21ce17a468f86eb21fa4f0c86d90fb1f6603c427587c30eba0b9c0fe834f06a20e2416483ad06f2409c13793fea1f700ac705806721ee43fc37590fd031a07548738d1f060a07f4101834f06a2180c1c482c9075a43ec1bc826f1dfa125c3698a0ea6471f043a680cea603158c991430b83aa0c2c98053e1a1924f66111802a840b075410281b4a7af0c1c1a846598ab6196287bc1d521ed4eb630293aca7ab20043f2c8430fc94f4e03a92ea87d70f3c1f553cb861600ac37886e50d4643f2970c1d525c14f0687f86eb21fa4ede16a86c0a5c30c149705315812a151a880c06f25dd382e7058225005543e618493d6a1ef181c98a44138d460a6e30386de825b18a4327402ba1ee04b42fd83d90056106414d84131c151e260c387888537083c14d4ead80e64eda14dd0f7025a17ec1ec802b08320a6c85b482b8cce20362ce8823107a2032412c5fb0eff0f64209c06908250a6e03a8412825b04b402790e707a243dc7568e0b00ca019c0318fb3216e3bf40e685f50efe17dc2fc90fb21fe09ac24b84eb05e20a6a3bfcead1c1643dc01590e7083218742e690f90c3e04b40318efd00ce42dc0328fb3009e4f4c3a9c2630bea07341e8849722022094415882f0f461f043bf8753080e07dc09480cea203125c312867f0ccd3ab6096802b21ce107c86d90f7083217441fbc01d001a0fda40cc83d10310a6e0fb93cd080d04b6873829b025a43d23a4c83b0e911df64178824825b0f44015841921ee4f040c6861f0f3a022c33c8f6b008200ec86d8ead025a178c2fe85f70bf242dc87d90ff039a099403086d303ee1df441e881922021ee612285c508da4fda096c02b083243dc30f86790c3a16f42e690f9048a11b409687b90ffa2074321862527a54f0687b8e0b278217f49f553c19c1643dc0158419083e4f8486d479d83121e2601e808a8eeb17449ea412d8ba2436c2de812d006e0fb214dc29b0f110026004812a853743d486490f70eea3ecc14d90f70bfa0754864802b08321e74705861d0402080c9dc83b121fa4f04045803d1ed60b8409682bb02c628029e0d0fd1f663bf48648189204e06d47b582e1035604b415d8a848f3b08848644775a7b243fc3ba85cf280d1dd687b85fd0056106430e4759848a029239bc84f0f3a0d8a14dd0f70bfa0754864802b08320a6c30e82012772173413790fd21f21d6401e803b0e6d1d6687b85cd21f243f4864802b0832022c07081890e6f3ab412c8f6b05c2091409682bb15d50a6e86482211c1500ae14d802b00d2382c03a93ea80570a6c87b90e70e6e00ac03390b700c6019402790f51dfa3ecc13185f527960734221940f03ee0b9c17890ff0bf218742d186e08e7726fc3ac89e8805743dc14d802b216e083c705412d8ba2173c9f990da8057382c39b804f00e201b439d90f500e23ecc9e08737005601b477e80711f6617f4873804f00360f4468f807f0e7a1e8c3e393bf0b3643fc87d8307069e0d440ff8389075a09c41bc82c705523dac37284e302591cee8738fb31c163bf439d90f48eb30ed40da412d805e03c4096807e8e770574015818b1ed603c403f812d09c613ac87f83070dc51cde39b80670f111cde70590f521921cdc0388213216d1cde8648213216e43247d981690056013c0368efd204e06ac03f873b105e1dd4a0e472585761354085459b8bde125c201412d8e6e20ec3ac873d0f461f1c39c883d0e4a0f44202812d0802166c062800aa83f0ebc0da541d877607123dec6a30dc10a6e3de8e0b21ee0a6ca0dc3d90bf610ec209541983aa4b82a08c38b04a94ffe0d58efca79f3dac0af9026853743dc3de8e0b05364ffca084729801610149e78728a82f15dca0ac3af03755046a0893cb011600f487a81a10ab21482a09c3d707ed504601d93cb0115503e1e887830f461f1c20284e30a39502e1d9939885370a6c2de93ff28155036065874d0f81502e30e85fd0f1150262fc861aa80f1bb487e53db871a067a14dc29b0f1342dc10690c887d30dcc13e429ba1ce501c75690c927fe4ff486d80350bfa0754100826107a2187c30e86790b9a43e423683e90f721ff43c4824527b60a6aa03d0c9280e083485b5407a7fe17f40ea820104060ec401d90c90116187407085cf204e3bf487e83bb280e3ecc18586ed21fd501e08d81ab036a2a6c95a833514fd50161b4827ca80718742d186dea8030eac186836707854ffe22190f4a7fb17f49fdc44127c14fe641d8758a7eb0f5c02393f4a7ef189432153b78bf60f6421b93b6a79b4f343e253f588fa0fd223dc47b08ee151a9f9c4d521f9440688090f88f7b1ef487b53f1907a20342ce53ef83aa080a3dec7bd21e94fb62fd843327c3174430e47bda7c2439c11090c90f7a4fae10790b6a7d3)) (q (ReplayFast.packedGroup 6 0x4d967d88f69204a431c0d594210bfa4ccc9dc82e121de0aec53f5363831a00ac9b2848f26c6019c9d393dd284e2aaa9eed3a71556088ca1553a7836a0ecc1da81fca6c70634a205323871a068a7d7ceff1f5e50e409590ff26464ccc01590e9091e3ed481481ab15554c8e87f812b287200ac874848f00b63ed481490b90356408e97e826326453ebe77f8755287204ac87f802b26c61e0c874848f188e3ed4275910a90773eac1088fb690230ecc0da475b854e03fa3aad103042242e2095c15d21fe00ac408882f03120634a1c93a7281e3ebc02b883b03564f7481180670bfa4ccc9f793b905ce0b849fd848f21b23da487780f1006e0aec26a812b02161d543ad53fb866a2a0a811c82f031a50e4a079023091e5082811d3a720464fae2fc9402a0474f747d7940f107606ac18990232876145a9eed0c708364312811c32915213db629981a28c331a4c30c483ba046106c8124811a1fe00ac41d8ee310224f7477d8eff031206349e193fd1dbe3bdc78382e11dea0aec17493eb10863db29f5c5f727f520460348811286520ee074803b005650e441d818928854cce03385fd040920ee074803b286e20ea7b6cb9b062617e49fd483b810251149e190ff005650e40c682e127d650b499981ab1eda06d41da83b303fa20ea7b6cf6d084250a2a23c2ab01fd5116a1c80e9007600aca21d4371079510641d90cd042242caa1fc4d5187d3ebe7d8841b1f5d50f629e858c9f5b1f7c3da482f905e01a440890dd084e440a7a3cf471f5a0aec7de5363a6c6432aa1dc575036d43b6248848f21d950e60349308a86f1744a09543580d22042a19cf011dfe06349e18ef70de23c1a7b6d0eb22263db424782bb150550c622d809aa85f34742a3542d9f6e10847d8542b9f6e06ac81554298de243ba80fcfab0356407aa13cfad03564082a12c03b01d1508e23493488b2f4d242cb8402a84342d410690c6a81f3bec20d8ef8a1ff503c03290ff0022055c0a983b3007600f40dd853303414d969b290c6a83b43ac10890b4a81f021487f53a7a74e43ac21390d8a1ff019487f808b277a060486554078a3a3bfa9ffc36903454fd62f48402a7d7433421090c6a7bb3c042108efaa7b317a4346840327974d7c25d53c58d1a1a1488850ffa77a43fc81453bf88d24cea9d3c4210836437a416c5e90d1a20b29cfc68d0d16443a9c2c3b1061d4cce8158421204943fe032802b26124ef499990ff26c54dce992861ea1ff4c2487f9372a7071a4c30f537386320eec1068c15217217f4100936b875a4b429b2c22321d54d8e1119102a66f210c77d849121d94cce015883d105e4ff410690b8a663029c01452c3a586409a992c71307954a162ac8391034943fe874848f1dfd213e2ac81a09087123c2468f04907b43a421091029077088c10690ba906f180c100482fa1d2106c86e482d88061f043ef84bb104f15e428f481585ce0552409c609082920462fd8414901f181c9c1480780e243fa3a9c0590ea5201602693848ffb18a494247b98cfe1ee22edc3d70bb51fee1e893be8ff30edc9d347f78dd64daa0acc17102b11fd62b493308f5f128c99b41b1832e06c20f1c1cb03c50f9e1e783e687db0f3c1f641b3832e06ca0d7c197035d06b60cb81ac83ef07340fb440587a21012200c3d10801101e1e88406811f1ebc047478b900e1e2a390c8070e411fae40388048fab201c3f547a3900e1f523b3c8070ecd0a8e3d182a28e7b1e8c39e44c78ffa131a393c7fd0e4d1f163fe87c48ebf1ff43af47518ffa1d42313c82d0c4d1f4e41687d28f9720b43e547c9906e1f223c8c8370f211d0642187408e7f210c39f47cf90861f3a3cfc84f0f3d1e5e42787968eef209c3bb47df905e1f7a3a2c83d0e89002e41d800a8c4f2054313459d902616723f0c8110b391e86407859c8a631fe4298479f8fea14c23c5c7fb0a611d063fb8530898f1f8426343638f420d8a39fc79f06c50a8e3c582a2811f1d0404747218e7e023a005c72100151c9e393800aa63f17549e2530f8b62194297ec5f500c2123c201459b80b6166a172c3d905c94ba60e9939ea56f07549b150fd87ba4d92873c06126e543262b79332a16f0f5c9924f6b875a4ada77ec3d7263d1ab637d86ac8473075c11c420183aa08020ffc1d503fd11761ed845c83e3074c0f841ef83a607ba0f5c1d303d507b60e981ec83fb07540fe43f387ae0fca1fcc3d707f110561ec84148563076415844cf87ba133a0f4c1d303d10fd61eb83f487e30f5c1f8430b80e20c2a705c07127b9347e03a92e888230f5c987402ba1fa1044873802b00c242dc0ea805b1dfa382c7b580651a3e4f64864830503fa036413a826f25fa0de49e0c34f07120d4287fc1d502aa03640fe50fd8822439c0158061216e3dac70581812796432287ac131005110467058f6b00ca0f6487a843909fa10427d9c0d10051097e0d480ce84b309641b4825e9ed743fc70590f51ed6019c7d9805f21fa439a87fce0b21ea3dac033802b21fb182421c9306a1f301a4977431580d20b263009306840710e41ec84fb062900ae87a802b21f243fc1018211216d080e9e082c92192382c01586eb21fa01940ea830504064f3e2d5859f0d7943e616490c921f24f02164c33f05914f2e01593cb21e94f061648fb3279e3dac705802b27b243243c193c0a53f) (q (ReplayFast.packedGroup 6 0x16c20c902b205206343bb425f8f8e07143c1820500b600ac247812b0832097c22186230f82100c20086d52215188e03385fd040209843a6862284bf00ac3e381c50f06081402d848f00ce04ac20c873b031a097c30192b727de098418287fd080610042f486d522291ff602d848f0f821d3485d8fb70eef43fc9ec425f8056016c24787772242166c13387c10e9a097c85d8fbe8eef016c24785f308061f043a6825f274e104c7dd8267019e3edc9ec81bf0e9f1b4451f425f860a07f40aa826104bd1cee01581c5040a016c24787c70256106488185e908061f043a6862304c2099c95b91068c4742ec0678fb5035206041828154882706ac2758abe838b1f1c09581c50826176e22190288827408481586ef0de240cc2099030838b00ac102848f0f8e019c0958419038a110c2fe844104024fbc13083b10bb60c2c9d3862326ca43747da91052176119c34587490fb612e2311c02b091e0a0c1b483c321963ed41dd81ab153d176e0958419040a071422184410056016c24785db26ca437488591050be6119c34588110805176e09587c7040a071422180670bfa4fbc10083b10056123c14183690786432c88583bb0da230aa0e2c02b040a016c24787c700ce04ac2ed873b219a0eec31191150c0e0c2c1008fb7285609840b380cf0e9e1ddc0e24623825610fc86f802b040a016c24784190be61bb42019113222e1f043ef86230ffa4e7c88784670971188e0158205091e016c09584190be6100c3e0874d22223be413380cf0da250ac0df86228e7704ac3e38067040a176c21f802b00b6123c20c85e908061f043ef90230d1a088c25c90d5218a435c23386eb219e434c3fe873aa047123c02d85e908061f043a686070616080413080cf0446509a39dc48f00b617a420187c10e9a4f6411190d521a2099c0679427037e1b44311c183147d176e02d802b091e0fec0ea8419088a432c88186ef0de217a4346910b2212100c30385db0e761f0431191070efa408a876d3d10b35408e13386669ed31ddc3a74ef9891e44449e293cb0b3520b62d4864e840b1f1c033812b105a408c1ef860d1df23474812844525d606343c190f10dd643bc8798f6927de0c147d8820521da436c167c2cf07820d4a876c1ab005643b43688abe9ed304ac41690231df21f1c01592eb0f0643c437590ef07be1834222818d204a019c2d5859f0c064fa48768f6925fa3ec49d381ab02be270a97ec18d00ce0c140fe815506a24f041d68f6d03754bae86386ef0de243c420990eea5cb18c4049c09304713be6015868d0f8e019c09584190872182477c902925ca432c97087831f6a5064100910b05fe098437590bb221244343a487db0972117c23391050ffa17541418237045e195a972c6ef0de2442c9ef9108a177015c9995023a04643ac22190e8a04710e421d91029deb11843cf48158f8e019c97547c78f8e3bd40958eff0886084478047c7a04600ac9b1812b0f8e20549df90ba902b016c24784190bd21a3420187c10fbe12ec2bc851b21711f1e015902300b6123c9b1812b083217d497e87c10f8e1d343ae92e50886098c0678815205206ac7da52e582561064811802b25fa1f1c3ae87c10e9a17d402d848f26c6098c0678815042250aa40ac815019d1d2e2e2808d006a091405092e5269101661318059011a00d423480cb0e961d243a287db01420a5425c50238256408c09593dd088610ec87453e5a5824d3a9eec12b283a10e41089102902b06a440a81f6a77f110c85c53658bee4f929b1c08902554cce0d580cea1ff15e428d50b588ce4cea811d0b5087242e2416d023087220b2811d0e9086a43727d7d0e726be12da7d5c5cd0c353d5e55f812118013c0e1b481a49df312449778601220d3b7e30092ee90771a9c813482d887e436228fc55708fd04ae28f806702563eba413c4d5189920469af84b88ea700d49df473b8d46409a28fc753025643fc015882d286a1cec77d851f10863bd42fa8ee300ba00ac7738811145a10140af87c11dbe3bfc3ef8775104e3be430f86790d1e12f42338f02902317dc27594031e11147e39d882d286a3bec77a87530256439c3e087df0056147c77f473b8ea604ac87f802b0e76123c41d88111f5520ee39d802b025643fc3a9882d107600ac2478811902228a2623c5c907d520ee97e87c10fbe123c7da851f8c3e147c33c93328e7700ac41694351eae20b4a1a90b521fe04ac3a98fb1204a06ac39d8811988e04940918beb10222aaa416c82d0256501a416c02b21fe1d4ca1c883b00ae04aca0e9345091e06ac81190bb105a42e2811c48f00ae408a39dc9bf0e7606d40fa83b314154cce2bc84baa03f070c5574fafa84a022a1fac5d107e93d5e876938321e520be29e85908ea704ac28e812b005620bc3a98efe905f20bc0208f4780ce022a41ec5f90c391d4e01590ff287220f441785d11f6a03a494f90e9217244143a991070bee1872095c12b1f5e06240c68f471dbe3b9c77b808107763d5c80f8f010bfa4ee410093ef05c23c1c1d882bb25a22e9280fc2231ded3d5e77b820d1de93d1e7d7818d031250e409590ff00564d8c9b2848f203e17f499993b905c23d1c55581ab1eae40c45da82bb284d3d1e1708f471769407e02d802b091e407c85994272045407e9ee820d203d4f7655581b507660ebc5f583211829) (ReplayFast.packedGroup 6 0x11a4a46c8490fd615f2a45c6d328a25092a40c38b06de0eac12d8a0b0c6651eea1286b528df2144940934aa8db06f40df839328da51bca3d93bf016e15240cf8c4f0ae252041e183ab17e25226195947ea9030404a44948117e1522618c8c4f24ee2ee435d8385290f4b5442294858f221cbc161948384361be2a40c5710632313ca3fc6d3284a51f635a9450a8f7057438983c906de02dc07480ed04aa500e0319402a8f31934a3bc0bb04b551d62a992d4a8df51aca3754738ab24efaa38c6b50dfd51be0ae80b7033e313ca3787150a421ad49db924ca8df315c2b883a907863dac1d58b7317e2197c090870f10ae1dc40d980c7189151b6a348559183551ae05b931899ef32740b28cf6a8d30e4c9df54678aea1deaa10c3b52841519693d81b0a8c715b422887d8a8c318cc12d545f8cca1c3aa2ec85128b74a0496a545987164efa3ecc70f0fb21272a2bc2e306e6095aa2ac5530d6a1c0aa29d2bb0e05514637a944f8e5e214aa26d32f28974aeca1247a38f46215aa24c78b10ad51163f384d6a8870eb41e45429a8521e32a1ac56d07fa1b6426084eca8670404a16c559264550ae36c870ca85349e4a1254278ada50961d194238da61c32a10c0d92731507688793a51da5503e06c8282a81b17f40ff54078e5e2112a01c03f01154fee3f98856a7f318143bf53e9908a4f7e39786f8a7bb0eac97353d99e6e422c0d58ffea78b211c3e98472a77f02dc0d2527787560d0493b539f866a2eea9b1c04903d14d761d481b30e1a4cce08d86c906214c762e981eaa633156496b52fd8ab20692975c07326114a0e1d58345078d014e028805300aa3f0a930c17b272549562e99243807e07b2915c06b2505137e3cf87e309bd481e06f809101d9458e26084d69d0701bc1644c47808a03b202bc4d5188d00be903802f059e015c8b142cf80da0b3a02bc057041e3a0a903c05701d5478602281ec9daf012476b51a98aee06ea004c1ab001144860f6820121f64fba88dc07126390b6602485dd05b207ba88aca430946293a85dc7ef09d9429602383f2a02708e41bc4f998c6208e27a0c5df009a504a27cc4f909e6151a782c0bb03e13c060268efe9daf174c6d7c2d103dd172e2e593488f03172ca11474d854a0c422cdc5fb05c903362e8843d0c3900be93080571d0600bc2cd92550e9a1e0476b804501991f1e2e9861c8f03166c92a800d00ae3a0c10782210432458c8d4911b1c1601248098f9902c248ac02b8e83005a481c985843724851d363a6911b0ba6106402b8e83041e458c3a8c5fd0c391d3602b82191d051d0e18083508b37015c1128e8280b31824100402d8bde0154016848d00b2100a017c0571d0600bc066c219223500be02b8e83019a46a4017820f22c5033602b82211d0500be930922b00ae3a0c6d7822524aa174c77f8e0b03de013c03a806d20260b449038f411f32108c01781610b3601669ae807e80af36bc92191152352015c01d80590886495410d82112236458c12790db0199093e166824e819b490c02c8439240e106402b911523520634221925501c23d0402d85e92456123c20187c10e9a3c2c852868d24c21a641338a43037e033202cc0570076490c88a91a9031a022c9de804f00d2019c0319013240e458c7a0922b214a17d413182070422123c88d92552176174c3a8874d0c3a07b43c087c10bee09240fb8407050204944f64057a456490c88a91a9031a015c020843f26c1015e76b87c7202647841e7803508d23c047828f41011a015c3a1806900ce481c8b1841b091e01623a1c7c720263b5c9219115235206343c4808b1f3200fc078911b03960904005874301413c169219115235206343e3901300c61e2404590a51f3200fc0af8f0522353c0692184190872110c903925500be1a34108859722c61234247806724c20b3c7a047c79dae44548d4924300ca1f0c8f08f01083210e422192072456495423487530d1a1ed43ef82110972458c246848f060a49843e38f409e03490c9de803f1e02446a88ad1151b5e085c106911b1f6a458a88ac22324a944463f38530a21717740f750f3854a0ec418850f18a66141a86ac59f260d43361c792aea18b02ec2415023826a03fa7dbc0650302022a7dac03f00ce3bfa7d9c5d303d93c2e24793d88013015c3a493f900120322784c53b0b193c168f081db1dae0964241824108d2275a780c21b040e085c92a91631c1646a2127c24f03d118662fb86189dff17f42e98efba7de08040f790fb03d93be62ef81ee9def0e2c1e18ee786de096a771c5df03d9330601f81e8908701a4a0d4837822a20561c884898ab6068a241c4830a6e12223fec64d0d311f1e13c860325fd1aa607a8fb327250b3e13c8836838b133435480fe8257071477f802b02561f1c0e288151df64d8c77c8ee31982019c20c84431e0217a47828ef70f063c242758ee7274e1bac7838f0b059e436c42187fd147e06fc55f4f05838a04ac22182231e013be60e2812b0f8e3bfc2218f0106163c2403386ef1dee0c140be92fc8ffb3c14421868127960ffa3bbc34507850936126862d01250f161d583c48e7700d423485968c4715fc3a088008b2f12e43ee87db0f664d1c2cb45db80b6166c133940c84bf03d498c42058c0e0802067c2370b750336067800701990716095802b040a071412f85db091e)))) (q (q (ReplayFast.packedGroup 6 0x18f633c883f24f21c3c34286198d06187c90e42c792f220e44be9503037e18f41c685592632068c96c8101013a0b1c32f8ad516d60e1c2aa8705108a211c3f387d316de1ad426d852f0d0a11ca163c979107225f4a8181bf0c7a0e342ac931903464b64a4886790caa010c04e857107521c3c42892812a364b94163951f0c324632163c679077e4dfc33786fd06f20b1c07b8118a6ff19e432a86030bee17fc01786d32a320d04308915d040e507230cc67907861a348d085f70c3216849bf551f86560f0c1d59518aa3725f44bc92d90cf21954a8d9226aa3b0eac1e1551b8cf21954346861f24a1546657a8be9070e545e2aa8704a92319e4a2194910ce61954931463d8cf22c6496c8c410c7a1c5432a8521248954560fc834eaa07275496c8a270aaa15c4a81544d8dea513c386501f82521c4493d81b292fb25e441c944d071a25f44ea8a310e26510c14389e892fb25e441c944d2632029c96c901f1636310c3208555070e25f44bf9319071a15640d1804302020ea42b88705107e211493c8791284a1c345f986c9075654541a082a502220c4418780710051545662886b5070e2eec19b951383ba0b0a80fc5590e26407aa88c6d320395136a888b19071a4b646208571070e19042aa8705107e211442392790f221e14a128bf1075649dc1e1944d177154462b281bf13aa4b64513854d2a0719041c3838d0e0a20fc422884724f21e443c2942514160eac93b83c313f6513618c86b703ba512e16182bf02020d7c0cf809d048d4a36061928c95570274a8641eb8bb207aa41ccaab1536544c55888390632512a53fd2bb28a920e6a898ab112f229645558a9b107226fca818aaf14fe158ca26883f24f25094546950b87564b42a26c97914b20e1ca264a7f8a9e0e1c1a3834514fe2a3414f81dd0d6e4b54965d2cb057d540e4df8a59070e1c4c9928347068a29fc546829f03ba1adc15f878d0f2249e442295011552155c2c8855d284920e6a898ab115562a6c41c944ba8964c94557544b92f229641c38aab1536153ca818aa9071a19041e183ab0ac61c14a258a8c907325e452c838715562a6c41c8a8d2a161e44422944da8aa2ab241ccaab1536544c558897914b20e1c369883914fe0e24a888713155e153ca818563289a2aa2a88d443050e29b241cd5110d6e0a7c41c550b870e0d04a858a7f2a221adc161551392f20a5452c5511820e2ab2a87c38d2a1b04040cf550b8682077453f5509853e0c7c15f55078d6e4cf2a82c3470795540e5558a9b25b302e496c54238ac6508aa80c6410aaa1c1aa7fc555265d53f63f584e108ce15f211ec35f047a0afaa7dc35b058153e62288472a9ef1ad437a54f58d8246baa79c51d28b315cc2c8501f8b22164c2b9851c955725e41498a5892f325e45559459137e51cc80f483985821bd4399c733107153c63f384daa9df07e49ca54ed8e4e1f82a75c6c1249951664bc94588c8f192c32385baa9d3021407654e7873a53962b494b2a9c71b44a70c39d0e1951664538393016e067c08a94dd01d91dde1d58776955725e454d9271155251642a48559155e2ab454d856329c2538c53f94df10921fac555857ca9c749dca128a8c95572aac55754e18ac6215c3f5857d1557128c55554df870a1aec38154bda7f613c2a36c7ff24f24efe2b194249d9f1b4c37a4979a8da4efc4bc8a19072649c460994731836527c2b294bd016e3b3c0cf54dd872602dc0cf810d022602049bd94ac9d9f2e9460b86bb070a15443608703108a21243f387eb09c215f42348ecf031203b2a6dc4c1109b1b4426d884d0e1953661d494b2a9af114460a40b38aae1632054c0b30151535693c92878ade0ea494354d3859e0c4aa68c65f0e1d02a60548028a99f14f4242446188c2135aa66c45b29971214a5ac4812963175ca0954af8f1621224bcd3bf28da51cc1c981c1295e02dc51781a5033e15240808115022604346278bb90d760eec1c08703108a1e444bc94a905860a7c0ed8bf1296a52c2a64c29f0d7652a2a63c83f24f253162b89424a80f154c37a94070e05530e2a08484a9831144237549f871e527a056c559015952fe2b5812925f31b5c95040ada5f2068c02180ad021a00a2a5ec101293b0e4ca4e54a9870a52a2a5dc5110b2552e630181fea96f15640d146f38da61c34a2786f2a8e70e4ca3954b5845e0ec412a80a9005207e406b827ca9671b4438654b1851a2dcaa57c94d038225eaa56c0b7033e096c12a8113295717640f754a985821e44a53c8450e05529608a82dea9370e2ca21546b90a61cbc37b53bfa8d64efc1c5949b016e067c0c380eca9471ae437a549ba94615c41d4838b07860eac7b58b3f293620fc93c870f284a19945f5549ba902526c62794751771526ea4d934aa9470e2ca4f54a183ea0bd2a4fc115293b02dc0cf549b8c6602dc77b5499853e1b4c0fa82f50f32214ca124bef8da21b4c5f7549788a21272a4ad43d0909524e30886f2967f2cfc5b78b4f289651d2a48c65f0cba2db2a40c6b50d6e2eda9dfd46d290228c41c5946b145e15949df92710a92289c51584b10c721ad4a4686fea91f018c06f5481a8da52041c5871307920eac50593250ae228ac18c947ea9030e2c2b88a2f24e24efc05b8a270a92067c51590b729020f0c18c85210d6a522c50592770d8227ec76791d325aa) (q (ReplayFast.packedGroup 6 0x551e2218502aa8b13ac4ce554380e20c140fe55418ae206c2a9fc00d01bd54f67d69348aa7701b406f5539a4fe0ef202cc07500b154de87b85069e17108478555358ae2531493d9334aa671a0c4bf5531a4ee4fbaa97c0890c391d16246800788d2001a338c6950c35078608381e0814318a43384007883600d425c873b0fba001c3a280a0aa5b1a1424684b8a9ab17f430d526da4da53543ff45db8b62195a046c08d092e176a202c0550809537e3149368a9af0c1c37054b38b52195a3a5c46d0e954f1640e930d26914d0e2b2844ea65f17f41005297840e00aa324c39b077906b609181ac8c8b191432485baa3871bf43178546945b075c0ea827c93ab0dac0d24979828a052c014494b846a0a0a4a4c3d707b611fa43dc54d29f121e62b193bf0eca15fa426c3b30aee05340dc48398b561d7e2cf86c28e53113422385fb25dd1bce1d981390369189e2bb813b036d179e2bb813b0371130e1d981490369127605f81a6889f06c4163c7690afd08f68e18e63083e47aa0efc1c110bd04be20d84291c59023e047844f12f220e40de89d506fe0e6c16394d7093a15640cb8a2b03be213c0d1809d01720e44513864113f61aeca80883f108a211c93c87910f0a4a5c379823d048e0ad4514812f0ae252ca0efc44f1072023c0de82c703be289c05c8a2b0aa6535c24e92fd072227eca6f88450f221aec080897912fa27520efc1011072023c0de844f14560e6c2a881df0ad6130435a884c83bf077c41c808f037a113c5158101025e28a20efc44f12f220e404781bd0c822752097c451107215bc163844f29ae127404781bd145a15cc2a8845f12f227541bf887b10f20e6c0cb829726861ad4a2a883f108a49f493c879f0fce1c349449425097e130c26284e10d921b3c32d866307c61f843af81df092206cc08d812f0a1a013c983930b0937167c2d482a18cae1a620efc4510aa24f1424d809d018603a2047c2c7089e20e4a6b849d12f22c0c04781de83c3154c35d870726aa4a8a0efcc1301724bf41c88ba5109e04041bd8a191292252c35b8337182e154ca2a94a9108a211c1af82a10f221f9c39782c309c2136c37a86f903be07841ef93490a5e179c39487b1182a1c8c3318626811f20e416385710752113c50c89791606535c24e85590aaa4cbc41f8847109649e43e9870d25121b4436586cf183215cc2c68c170d6a305493e85550ae20ea44a4894b032e114433286630f3e2d74262808f013a213c07680e901ae1e72047c4510c8215541c38197278a11d424883e507c606cc3f0811f0e4e08b404754fd8c5611729e2c555278a5402a6bc1bf0382286224ecc1b037a28ba227c2c7107225e4227849d0382535aa6cce11221e085485e54d785262c6224dc4510ade065c41f884724fa1f5c3cf87d308de11cc1f2809f093512765818c1b070e1274609855b017206840808115182e2e942a794d729b2537c394884507be1f9c27054d98a9e1c1c422879112f91ca6319848289cf15343ea94fc893b306c581849d050b128c60a4281850a0dbc140449d8aca532a24dc1b30936127407984e700be17bc39454d7822a305c35d8ba48cdf0e4433754cb8a9a52349974b178ad65362227c2c71072065c4bc855928962c5c5818ba52a5a305c3c68c190ad61304a6b8c132996113c3c5884929bd535e5d28c170d760e0ca808849182e065c2b584c129ae1e2aa96c553182d532e2ac80b92996213aa95c5d303e154a62ac878ca9471c34a2794a2a997044ca655527a5025152a51c3312945526636892a0a897156494a542990a61c32a11d4d50f992c5e1c0855910720e6c4bc82930f1a2c5c2b886d10e1a2144940945516292e5e04e8101109d2cfe05c81a08f1b15cc288858c8de71adca80883f108a1cdc3c8823c858f0e3416343638f2e1e32163c97910720b1c3798b970ab2068c0808115167e0c641a283630e26062c2c94363832e2c6c6288bbb17e60ea42b883830d7225f4369829f0f1a1e441b192790f2e08a4115871105ea2dd49cfc65b03e60eb413f4b3f8ab2068c08a932507861ddc9cf8bbb072a0eb45f9857129322cfa5cbc38d28461ddca1483cb07920c641a38395075a2e5c5f88b73177215c4a4c4b97a8962e5aa14c77728520eb4a938329050e2d3aa93c77728520eb41df952706da512c5cb94a5822a52940cf82db016217740f65527850e2dcaa48c60703fd50a63bb83c3256a0c645cb838328962fc435b8571053e0774a1482bea8970e0c35b949125b2153c0ee8be90e06190442288470f221e14a2554918d6e0e0c1d0829f2922077415f5491a9221e32a3ec54f25a9508e58c838d162a1ddc57a83a90652508c369947c972f2ee45cb8565070e153ca12948128a5549626580feaa471954932501f8ae20ea436c901e8de70b1c41c8979052a1bcc1478ad48de715c41d4863d15ca1adc30883350de62bd4a90c38d0eed547e03681fcaa37184492d5519a01206ac79d54f1a9e22112944c3a92511540e38a83caa92349e4a11541d8cf21c529bfc71524c94a2e1d2928a92fb0e0c0ee8335058519be08a819e8c7b0eb495a42c792f225f416392d90c3318ec31c8b10858f0e344bc883912fa15c41d4867925b2195416383ad078618f430c870f10a61cbc30883190dee1be4369951924ee0a5435b8ae48c331a1433c86550c31) (ReplayFast.packedGroup 6 0x56d6b2786392b69593eb278b38ad1717643275689908a4cf2a48c3a929215a1e1d892c8a55b0e749565685899a03fab41d27d24f24a32b40c6bb0aa6041ca544c718ad215b4638567f8e2a526ab3ec37d2ac559162b4964484d30a7c13455f3abe62e4cb3dc65d170957ce32f95f2acf304949c5567785560c42134c6d304d1558e1ce9562aceb1e94b39d27929c957ee2fd85baaac70cc41de409784e6025a9c5c3a30db24e2ca1541398de604e4afd9562ace31764b35566f808a59b62e981eeacd700fc0f75333a4fa49e49998373251959a695d94e4accf0e5c1de528d87524a32ac7c3a12b1d5996a2e94c4acc7013477c56618b9e1afab2fc0452215597629e8480ac231b4cb08565b873a4afab2ac571075206baaa0c3a92a81570eae19654acb30e44a5256578832172ab28c3872bdf1844b289454ab87570caf75655ab862f92a48c3bd24fe5242b29c38926ed594635a93e8ac9f190463444f18a4a13c2204c409089502be11a80af286159362e985cf05c1592e1ce856d077a49cca1256498cb6030c14042ef85de20fab23c1d703aa09faa32d289075215c4a3256458db21c429f1c6fd27c54e561379394ac87173430d96418b521942177d27905de196c94442ef8742065c93e92792a820bbc061873704520a0a0a4c149028600a2b1fd63d00e209f2177c3a30ae255ec17781aeab4b1becad2563d850609f47ccc60327dd025e04b8f988d631ac4391449d8ab60e4424e563b8d46188435e5639a7f613b2b1bc4cb0a8d58d63b6850102e526364c68991005152f62b486d92856130409294bcac674a942ad8990ac634aecafb562fac56478416d53338ae20ea4999562d907e5152999d27d24f24ccab15c2db0bba0b7ab14c391022e0b84022819eab230a94ac85627870e5152b12c8570ee255ba134c39f24f21e5c1348736abf757ec18856238a521f9426d5329898215ac99447d98ada1f62b10c13d29dd587e19d833f1445094e12981a6ac170e3c162960aabc30e3c0f295e0ac3b16b42d9866cac370ca419f8a14abeb17e4afa86e0ac330884112820f2255585e1068e1a82ef05dc3b656158a72562ab09d11b2b4e06d2b08c6d11819583e20e8e50abcb0ea4af2560d9c52084473e41778a0205dab05c24b06f158261038de8ac0f06e403581baac0b0e3c08b80bd033d580e41f9279285558066438223192d57fe35e82dcabfb1af417155fb8c0e01b410055f98bf21b82aeac56b075250ac09495d4abef0e9ca7255f58b46186aaf9c66518e90b2e1658378abe301940ab55ef8656288aaf6c79905f15796117827d2592030c32d95e52a8157ae3f28762abd30a0c13e86032bcf019c9f755e5a4f64a22aecd5d921f5578e2b494d0ab13192cac455e1817a095217bc12105ed52462b893349a3f524468f81fd00e21422aefc39706460ef2aeec14b036d576e1c08702abb31c6468a426984d21c2aaebc64d04b1517e2b6945eab2b018c035819090b3565442c55d5a4f606ba999d57b266606baae9c1d92b6557460fd92c8ab970e74ae5528da5124a34aa055cf88da45a2a67c533299d57362a49294ab9720fc4259579aaf2565287ac13721e909a61af826905e957269408704a53b0a9c94e55bd81ba56f2a03c6b5280d127608b849cab8f1af416f55c58222045c01455c3867a0c9450a55c192f206e2adfc37306d2033aadec0db005156ee0878028ab7308dcad842a985521ab2adbc8e911da16ea3b3c7670f5556d631d8b22ab670a9c014557580ce55d2ad8c27f2b4e0a0aad7c45908b608e2ad6c0470899033e95980cf06f156ae0228fb2ab5301b487b55a780da4fbaad2c2a906f11b962d1859f0dc9097612e82e284670de495982330b75079e0f38258ab4754e499a55a1808e0fe2acfc6a70b7543e622690f90889567603381fcab37025c11c5599858a0de2acbc2d104b156563d683bcab270e6c0d85477872651daac8c3b306f1563e094856b035d563631c951684bb0dcc12e46b38d664fc2ac5c391034556261c781e7045e095a334c6690cd616ea782c0431e095376a4f94dc8e77106c39d55878a96136aa3dc56328f519660078658a9a30e9ca68487b8abe4a820f0c38503c11e06251887a835b15ac0d6402d884600b2019c0330f01131e1ea84c68e43066439042a383a20a8aabdc5712af550ae1d1942a8b9700e42e54057806e015a930c06524c154061c39500849f011412753ad87b24eb23fdc05f0ff556161d79398ab07125c33f85ef04ce18943335371a6e21bac377919a85f7176417d4ee3809a3b8a409c07510254ba602692e8ab030ebc2f3557f8ae220fc93e9279036255f61339288aaf70ea4386542b8ad250aaabcc57124fa49e40d782eb0e1955de2b1857e815b0e4c056557580c60a02ab9c38f016e43ec29c81a6a6534ca40d7557186ca095aab7c56b024606baab6c5752ad71c4c2c855698afe559e3b2870caacb1494291839d0da252f4386556382720ecc18655618376023aaafc38128a955762ad81a489cb13943a042fb808a094c0f842f985f60d6c17c555b8bb209440f6555980ca03d40bd8156aaaf13ec3715555801a4c1aaa9c06b01bd4dd600e9374a63f1a5498f55518b824d22976d2ed0e095536022954c8ce31734338554f8c26023aaa6c5d904a607b2aa5c1bf037a2592aa4c4d51701))) (q (ReplayFast.packedGroup 6 0x177c99c8d8e89f71bec6b08d6909f635aa6b4c6ef0dd63514b4d8d689b6736d43758db2a1ab013cba88c8a8bd71bac64e404fae4e013c21385ea9903084464245eb83a65bac1088d3484d71e740c682de809f5c9c21584190bba17642cf85c1079e0b9486a804f00e601d40348c81190a325464c8c9d18fe17acba98c9b0c4a09ac3ae975f193d1d760e686a105e216743ae81f6ae4f57ec20c9755192e01a486a95fb2eaa325c20c8069007e022c1ec86fd0a8a1bec29f83710a720dd40e996eb267216ec6d286011b264ef40c68cf1062235341759726abf7074c2e995faaecb4bdc18b56eb8dfa1bec1ec96eaaec719945b257618c061bf4247867704f231fab95c6fb2e550a6e37d829aaebf1bec27d575d883a015abadc68d192113ee30284fb0dbd5d666be86eb1afd5a6e37d82d32d355d5e3008d76aeab10a46c257538dfa0ddc1b886011d0609f433b575188323d02ba7c6d11b795d364208a0b064a2862ba5c4291ae15d2627f86deabf71bf437d83d92bf55d1e37e85450a7e14e46b58d5907b24ce2ba2d56119fd1bc63788d8cae871bac9e78d52ae8311b49a4573f884a10ac6ac573d8da22d5ab9dcd6f083e328249dc6d112755ce61b5837107861c5aafcc6fb2bf15cde6b084271b055cd66b586ef1a895cce27e92eaae635cc421084271ab15cc66b8841d1ab95cbe6c786ef1a915c76b8e8d4aae5b10846c1572b8bba1af2b93cd3906ee0dc413f8da104ca5c9ab94c49116a55c9e6a6836b06e20f0c68483bb16995c962c68718ae47167c36f57218dfa1bec0e983d70bbe16eab8fc4391b255c763778d9aae3735dc6b1841f192d54f623385c52a7a12f2757c2431d5d5c66258863925d95c5e20d84670b8a100c0009348ae2b17ec30e5577873a153cabb5713870e18ec97657118372023ab87c3252ccd5c362ba83af0371597e169965eae170eec83557098172120a9b7c5f526dd4f162368035278a1ee2b5cd6b929c15a46b488bd8ae0f2ccc3208c62aacf158cab3570580ce0802ae0c3af2b815c0e09083a1058d5c062ac81a6acf30a7cb3c5577870255dcab4880110124a043d695db0dda0ef2b7fc8352bb50d6635a85550982157c99587ff10021f9494084d70e061bfc1ac84650f3d103e2fd840ea9e351d435d94f0adfb01b499741b3875206cab05c3a72ad1094eb05853904a53c2e02d8f0aaadf06f4ab756a587425a92638c56318e1517e1d3945ea6bb15c49ae54db8ad2536aa56c3932959165e20d85968d5301ac35452ed8a9e4bb2a51c39d2945585616896152b315bee1c895c52ba60b8ab7cc3a316995bde10d8207229555fe1cc957ea643158c990857eadeb06fc45256f39c86109c73756f1870e1c0ab77c365062157261c095c8854f21e4579410f821e0a9ab0bd617224e083c71556178442585aab7c39b2add5bb60398414add718242dd55a188fa5682b74c30b0a05097612e83f284a70e3c1688252adcf167c20a56b9ad72215aab3d5670b013a762368e9c9c3f081c10c8e1eadb3074cb6c56e5900a1122b71c39d26015b8621591c0ac03580411082251a995b7e1ee85b70b5a1b8428156ddab8a068ab6dc3dd0b6e16b4370850cadb3075c12b56d78a9a152c5bc56d58bb2195ab69cf41090558ae1c895c52ba658aa153c4cb054d5b461d493429d97090c1208ecaa6a317549a88656ad9f42e41f956cd8dae401212ec04d04b95b2e2a6854b130d55a62b19568a1730e4408b8047033d3886b0c8e210422088c70c4e21ac32388c1068e328bb7168c2ed4e0da17238841038e0ca173086410790b8ad93156c23f56c7887203aa05ac0b500515b162d385b50cad408e2ec9242854f0a9c81154b38b3e52ca119c38f04655a160999684ab9f573c8c655bb808656eab61d1e9242210947305457871e515ab59c5d707e156862eb95a0ad630cecb584a5194a25aca163c565058e06baaccc2cd2b315b062af857ea207440cb60820b043e3882b60ce0d042a42e2881d1031cde08248a9425d871e011c025825cad7f04ec2898504ad7b174c41e55b387224accad98378ad7701a407556b98fd61602affc1d92bfd5ade30b83f8aabb02e4aae55ff8b72169caff56b5870e1cdab59ca6b050e295a953d55f07024a9a3b4d28129fd06c62c087690361566e1c885b12b365692b58c32915155abe45594ff113152861cf94a0ac57069c014853501fd2946146829314a1113e2b2839b089d571eb1595c6ad57153cb5556ad8702501ab55c3812abe1c144ed864114695aa62af84ecad4f0e1c569528da4f249f411783b125195a962b5812903651b0e2db85a50d8552460de949086c70d8c16044f189e24b52b51c25b009252aa0f5cee303d64e9424156a1a9a24aecac6569fa5761c12b4ed3a526c6067a0d6c1ad024605dab4dc5dd0d7d5a3635b968cad3317640f840bd817a044c0cf559fa54a567c2a3569783fa5674038818e817f156c08980bead2b531ca3a5693868a0f2aae0c5772b8159161d19644a6670ec4999569183ba2ce2b46c6b517a146c631d968c8f7b0df416040bf817e06823afc3810e0909a693c82690a5a5092351d1b1235e1ef4351875ea673181499c544fa89e1c22b47c55525a95a3635b8700a8ef1934a3b42f7853e0c7417b4707870a1c1a9e3c5ab278d58961d4962529c9593e007801f0231) (q (ReplayFast.packedGroup 6 0x1c0278679044e12e4aa68cb50eb21f1465144b9844e19e40038635009e20446cf8cb5019633341678d39041e038464b40cb8b8a016c24784b90b2e1f743ed800310321ecc9a387492e2e032c2cc82870c85204600382270cf2013c3e28759080a08941118c7f198a1e0c1e68cd50dd6334a3e2c2cf0f8a084411280e119091f161088caa8eb3123c40893f489f7180c33b4227844e18d433c87c5006a0274003804f0d3e19d41128753044608443da87470fbe12e425e85790e321d6416786032ec23314af3803f068213ea3acc7591a7519d637d8d9f199a1714ba082cf0f6234e49a3936f09c61b448138da4844f001c34890d50bb2001c1138d43041e350c1088c97009e08441068d4d079a36bc6d1933f19c219d46d247c580b6123c39d4405999a084466142278df60b3ca6f8983091e335a003c63521aa1bf40e987c5105219e41138dab2a9a176432b8cb9047611a4003848f19a2101464d8c4b1b42088c1088d511a7a0f343c18db298971a546db440587f61bec29f8543044a08841078da11aa234f470585fd2b52143467a86471b6a13ac4c542278f8a18d402785c508ce312c64d805500624d243d887bb268e1cf41138221041e01fc6a88d3d1dae382c672816119e9089e64d8da10bd2089c10a84051aa234f436890e71b69312e31a84670c6620a43e290d50d3219e402786fd06ee1bec1b581d30ba649546b5848f18963342414c7c507f618d486a804f0dfa1bec29f854303a630f46d58467105236842e9868b132a310c2dd85f90bfa36d469e820f0da2326caa38c66905318d43e290d5187a36ac23383fb009e18343438c5d1886123c2248cd1007e20a42cf81ed06ee0dac625c0e104b520a630683fb009e435462184490a7e150c11182111aa234f488d87830a1a33d46da84eb18cd1f1631a90d5091a1f144148d45187a367c3408c5d21aa18d41fd87c5091a20a40278d45187a367c3408c4b089211a465b8c7d0b3e0ddc1b88cc700ce0804070828298fb18d423490d5187a32dc1118d4f1b5e597c6718dad09aa31ba61ec6fd2d1520a686a863507f61f14246804f0dfa1bec0e98679105255342ec86570476560c61e864712e2260c2248469044632b46d783cd19c632ec26a8998987b18d4246954d21aa1bf42ec86570476560c2d68c3d08d2088c1128211195a31f465583cd0c0e32ec3758cbc987b18d4246954d21aa1bf42ec86570476560c2e0804f187a32949a487b327cd560e0038cb4994b1764aa68037006a3294ba88daf044632b29f3c48d009e1f7425c4829a1aa18d434c87c5891a1bf437d81d30ba620a42dd898308d24dd43e284670df64f9c35e8daca7cf1ad44cc53758d0a268a414c5d3091a1bf42fe88290c9e3514663c37706e209fc6634d4588ce19f462e4cc79a761a141328b86905317f42e9804f0dfa0ddc37d837103a619e430a8d6b08ce11a43e28d3b04fe09945b647c5aa9a5cfa31ad0d50dfa35146b185d30c6a359432786951add18d66a28d631aba1bf431a86790cfa4de46b346359aba4f9c6b3848d27ce359c2f78cc71a8a358c2e98d5d21aa013c37e86fb03a635ac31a846b105232bc3e2840300aa4dd29f3ccc70c6635146b185d30dfa0ddc37d836b03a617dc2dd801503da096c1678d31041e4dd60708c8a8c6b35146b185d321aa013c37e86fb03a635ac31a85e30bee17f46b38d310c4a4f9a31ac6fd0df616ec9ba89a30c6a35bc3498d670bde199c1308265265e34c26b5cc5d187a260c30a85ba998f35146b18d5d009e331c2478d6b2b061f026b5c05b0df6100c20085e30be6138c36f8d6aab071bf43be95831ace17dc33686931add35161118225042235146458d3100ce43dcba953f580b6123c9fa57539ad235aaba8c6fd0df6074caa685d9196a16ec30a864eae971bf4ba5864eae8300d4ba0574b8d2a3642b9fc695197d444626091112545338e233846919c655346525737844a3262a6bd63d2b39124e249879e8ceb19d46b150e78df6181ca6b467580ae1ec433a93472e7e178c30385ff1a723684030936f21ce138cb9b86e2ae7f1bec36f86e109c60c1c9b78d38ae6f0b9c33281f69b5f01246d7533f9b4e1bac6dd46b18d621ec2135c20f1a85013e20c826b267e1044027972dae5a108c20f8d5cae5b324420d8c8a809f09ac20c933f0822013cb94cc8f2e96356299fc4191e8243562a285390902553423f4cefae7e323c20e8c8a99cf339c64884251ae109ae1358063009e0194033801d08321bf41bb86fb06e20dd40e9827d2ea25cc486a8d71199234cc6778d7704c6174c41e85bb062e35fc2fb82f12e5235ea86ac26b0102013cba8973121aa019400e84190dfa1bec29f854303a65cb42e985bb0b3e20f499f49d58a722752b9acd772e5b358c20d8d8484d7106401f808b06d60dd4b9a972d04d6598ab9ac419009e43543ce836b0a72068ab96c419009e0ddc1b590d51dc61044a3c861f1aea5cb46c950d59ac235d420d8d8289f70ddc1b581e903de176412d404f8832013c27d90d52ea600fc034808b2eaa5cdc0c682032e695d5627d90d50bbe142a135d3c304d55d4e01f8069011657ec6b18ee3293e598a27dc04f2bf613ec6b19743abf6074c2ef96eb2e4f083c69c44fb809e10b427d97212e4e1bbc37597432d363632b93c53f07b2074c29c86fd0a8a) (ReplayFast.packedGroup 6 0x9ac0168d8284d718d4016826b1b0918d600385bf887a3d02135c26b005a3524b9586f084d700b400397212cc60b4c135860726b6001cb90826b0bfa00b46c2426b805a001c771837706d609ac6c2843d08221016a3c861e84d709ac01680071b1e598c16986eb1b1909ae00397210bf200b469a82111b09084e6bc848d1b5501d621a9438805b001c2ef802d26a6084c37e83d70df64da46cb80070bbe00b4285935300ea12346ba407580ea001c2ef802d0a164d4c40297210426181c37e83d70df64da429f85430a061a34771860d0ffa31ccb31826b03f6301436c8d9a84d756745c3828d24ee30ba109c0070bbe00b49a98075042234da065c211044634ba03ac02d000e032c220843f1b2500b6003802d042609acba180072e4235dc2fe820f1a65013e182951e805b001cb90804f0bfa580400385df1b5e084c37e83d70df6013c9b497210bfa09ac03a8d9f1b423384684954d02d600b465a426b844a084e03a8c992a9a03b2027c0072e42013c109975b0d0a325c2fb8c9a8427013c34686850426001c31a9720809f013c003972104d610142df86358bee5c9a2dfc055000e5c842f1804f041e34e469e848d08061f043ef952d08be34dc21e8410880b0ddc1b88c85192e17dc13f8c9b091a09945b68615170d09ae1128c80844f123c2468cd08427083c69e40cb9e82001a03ac007100a3b8c2a285390c660304242400783a6001c11396eb0b7a01d430482132bf609ac03c80cb009e10146b1803108ce4d243dd873d25ee4bbc22684fd19e2014403f81651a1116660e19576844f09ac00395fb044a5c9a109c0072bf60f6413590d50df6074c112820f1b3e34e461e82270c12191a003c007042635dc202c22504d5084e13580071ab200c406590d5009e074c2e984051af2171423393490f6a206c109823b07f635ec2df8679269d0fee33e93f68427001c6ac80cb080a35e4233826b0062013c2e293490f62174c1e786fd0df6074c98e8fb3002a16ec2fe85991a6635f410982d31a8d09ae06590d5000e013c37e83770df60dac0e9826b0ba657ec6ac8c8f24aa0fec2028d7904b6119c2df8d7b1ad6038425c45bf8dfa1bec2fb85bb132a1a4c6c04405800e57ec86a8c3d0d2a36021fdc00704d657ec06590d50cf21a2c61e8d7884d7001c1358c8f000e35dc1fd84048973124466443fb800e35dc1fd82231a8d0fee00383fa880b0844699426b83a6101425c826b19321764b758c8084d7001c0e9826b0b7e5cac1ec86fd0a8a14fc29c81d31b2a36642ec86eb2672366a2dfc03f01964354027853f06e20dd421c82030c8616fc9de9711283211a46758be919f60bc468945bf807e013c29f837108724ef4b888d0b2a9a329a25cc40507b2032c86a804f0dfa0ddc37d837103a6367c6b18c972a9a176465a96eb0b7611a469c86011b4209fc132971f16d510160278405097216fc6d08d930a7e0dc421c8e832ac234222dfc04f0a7e0dc42df8d671ac210e474197448b7f00fc1b883750b7e506431a864380d210e4101808b277a063418846358b7e01a430492ef0c6a088c6a546358a7e150c97095368b7f032c23383d921aa013c37e86fb03a616fc30085bb0bba084469b8d3f00d210e43ce943f19b517ae0c6808a8b7f084469e44b9880a0f6437e86fb03a6325c64d86010b76177464e86eb193e5d7c64a4405819616fc6458467192e19f432d863321aa0ddc1b884b90d322dfc202827f2c0201bc87b969b0bd6327a2dfc0cb0cfa196c31990d5009e18d42df86990c86119c9e28c43087210140708cb2880b196c1bb8371050601645bf82670809190e33e865b06ee0dc432180e1050601641088d308c8718cc1bb836b04b632bc2358245164918d6065867d0c66358c233865b21aa013c34c971f188516662f185f70bf217f46bd8d7f1a66189435081cd0e4512e6130826500b232121fdc783079a5d62135cd650bb235a4ba340cb800e35c4afd8d850196001c6b895fb1b0a0f6437e85450a7e14e40e985dd26725a6cb9742278dfa5b52065cd8d0dd6363cbaf8d82800f001c0658d85044e36341128223042232446a48d350f064d62113c225044632441e68d488197001c86a85d32e96174c0038635009e1bf41bb86fb06e2074c6c380cb1b1617bc31282270b7617e42fe8d8f1a6a09ac658827f04ca083c1068c911a9203841e68ed71996363466f84972a9109ae0e685c507a25d043d893470e461b349b74227802a3ecc0038d870196362c31285ef0c6a17141e8804f06ee0dac12d82271a923b5cb2f8cdf1b1a135402b885b0d61089e00e837706e208841068c911a6a0384141932e8197001c06586931b21032e37e9378800f18d486a804f0dfa1bec0e98007044e174c2fb85bb002a3ecc1fd866d06ee0dac33c869304b612e423380cb19ae0b3c13580e1194112e63498db087f71bf4347864e844f18d4113846708d20fec6cf954d19690fee0038635044e119c23483fb097255343488cbe897318d411384672e6e088c1088d4f1a761e0c1e6802f0dd636b21fdd0d5187a367c3e284b8844f001c31a90d507f6013c1138c3d0b32367c25c80c30d16310c22480e10cea32d22ccd0d5044e30f400383fb009e0ddc1b584b90f8a027412d8599007e4b040f64599ae6e11243438c4289731bf41bb83710cda19cc301827c844f))))) (q (q (q (ReplayFast.packedGroup 6 0x1224670892c891304044c8958b0a7214ccb1989ab0d6a156c2db85a50d7a0e440cf8ccd112205ac2d980b7197e195c2448e809323333444881010b4a16dc66d85330a72156cb1989ab020e24b41c886bd0d6a26424d0d2990c9126462d985a5033e02dc65f8657214512260808ccd112226ac083892d072212244c885b30b4a067c05b80e10cae32fc4d089ab0b4a0f642db86bd0d6a3cfc914848f2409336e0808ccd112226ac0838cda99a70e7466943c586820f12670c1071355337e37086b52589336eac5892c999b04046638ccd19af259459f89910aaa335c4a0832519b624b435b86d32dfd336ea4f829311d9335e59f89910aaa16dc4bd8343054a0e44ae3497b92ca16941ec85b707ae24b435f83310d6e4b54422872f0df2183466b818d0c2611244bd4cd78c1a0f641eb918322e610744bd808908912cfe2ad8b3e99ab0bc48c24cd386fa59d4ab14ccd8202331ca9085ad0b6e250466a8cd30dc21b4c6664cd5a56a0e241a385b71991334e2d685a5003a00542db818d068e0d1449686bf12824fbc0f786b719a21b8436982191d15334685f820f1c2533362d285b7125a1afc35b831f235933261b695c6998f317462b897a998b15dcb5f48a78d6a229a661c3812bbd32fe32088ec9947128ca65492387b241ec651841d213d09ae13592a4914f1adc491426b86ea0dac0168d9d04d632fc661802d1a5a0f5c6b788a719d1330e0168d2d07b236041b883d7031205fc0c5973b1aaa345415c97110a26331265fc2e303160b72135c6b507ae35bc2e4802d06d60dd465f892305ba331c66184e307ae35bc0168d2d07b236042d683dd04d61ec49a3936f1a86439c88d850c998f16b42db89a70dbe5d3a662c5ad0b6e1b7cba7892699870f646c083d71ade106c6c84cbf805a34b4013801505660af408c8ce8890f0f6c1ee8dbb0a8d03062ad80c1090d32f6940947499731d942be4c7d8946255262bc3d907ae31f247dc5591972164c47d87130c1a16349be857318ae22dc452839d067632be368946b29c9315e2c9937d0b1a15cc62b8007195e0f641eb8cb9088e1c4c013801d0112054c64e8cbb10ee1b440919004997706f4a39829310c932be62e855926fa32ba65cc8fb0b5a169430d4cb5996a125c2468f0e996b453c2478f10932b00b4692821b1b3d25fe2b9850291f725fc62e8995129a001c047942112e223ec4ba8cb3a8be4aecaaf499587b20f5c22248f19966265432088f0996718e431d88d8995f023c003497f98ba16cc2d283d90b6e0f5c22285930e2625fc003808f26fa155c4ba86bd12de193c35a863924521a349294cad8436081c8a94cab8ae61412653c3b50bcd32964a983e112b532764468961037a22da645c20d2291317620c85ad0b4a0f6462e8c8b0c3a47d2645c3d918ba0f5c8da842723d1317620c85ad0b4a18741eb8c5c98ff09047664c5d98ba470420e921098bb108420d91cc914f135415e8922880f4f3420347598d6a428a358c3b50375001e2ac86b118ba1d642d685a5004e007400a85b707ae229c62585150a1e0dd41b580070d7a1b7c38b8d130346046416e834127de05f449d8cfb05e233aa453c6b10eb216342b98c7e8eb31d642d985ad12fe156464588a70cda25c432e9082991725fc2d985ad07b219b44b8865d20e9229e3ac897f07b60f744538c9d0a8d31763ac83d907b60f7468a907b2112164c62e85590a8e229e2ba88a698bb0f6483d8d150b6616b4013801d07b616dc1ee85150a1e15642a386df0aea42c4336815321563ea424695448d63156462e859321120f6483d86b10eb216b42d28027003a0f6c2db83dd0a8e15cc2ba88a70a2a1b7c35e8153216242bc7d484eb0d6a269a453c971114e123c246946498bb1ac464586b118ba312c1ec83d7088e1114a3992549293155c4a44c5d989619e43ac857907b20f5c62e8c8b088a1a54349908320ca428481780392a79322e625875907b60f742ac85470ae625dc62b86d12125317662583d920de0f6c1eb83dd1916317424685590a8e15cc62b899d0da241a2645c759194a322c83e4ca587b60f5c2468971194a18cc23396c9130532961ec83db07ae0f742ac85470b0e15cc2228c57133a1a54368802e8d6316941ec85b707ae001c68a8d0319f234143588d0f091a266435e86b51a211ac634986b0993b25c42d985ad0cda19746874759994a1d641ec8d03083a328c6844759993a0f6c1ee87590b0e16242a3475987b2328c3ac4c9d993a322c84a4ca587ae33fc8358c4b20bd328e20c8c9f8b5a169430e4c9d87b20f5c835841b20f50746215960e839f073c0e8873e992b49e4a2f4c8b9a0a312c8444c81876a06e263fc5ad0b4a0f5c30d90f898fb02242234c5d87ae417262bc5ad0b6e1b7a625c5890b0e4a9261ec38907912e1e235906290b71ad44c348299102128c4424827904e260c25889a2904f128c2558994903713541f64819807656b217fc2ff27c1204603387888ffb0e34a2147c5870e18ec2a787048f771a6412c8b1a8eb3422c83e842120dd1a1e0708181031a022497b8067274e023c3c487830a121a1c83790291ebe424c7d08f41079a13ac82f882721211d2620880bb1dc51cf610d8217209d1bc610b918a8d63086c68446878436422a33ac217232d18d631493870c9d0fae308861318ad09ae01c83ea805b) (ReplayFast.packedGroup 6 0x122447d85ad004e00742db85730b0e15d40a988cb0dbe001c47387351976217a39ac2730912121c47d85870aea15cc013801d02a6232c2d685b70dbe239c003855d0cb6238441f839d0e69239e452887702461b4480e48e184e612242ba81bd28e6338cb5748cb84e612242ba8573090e327400348c78aa6130408394f0911b0ecc0dc4487890e09cc244944b11f61454288894d12ea244c4bb88898da215a4a514487911a2222135c26b090d223613984890ab223ecb0e83d907ae1a4c625836b19de06240d1488984e61224a2586c307b20f5c45391e72466106c90648738432081c10d8e2290df09cc24485b30b5a508433b47f5a54a0dac1bb802d04a91396859820f1c0909de2348ed284e709cc4378ce30cb65b2c2728d7f0fea0ed413b8d6a8feb077cb71930107522292272c5b30b5a19dcb0e8ce32d9609cc43785630cb616941d687fd0d22353c3fa80d909c91fd6b658cf10af913961c69377075a158c2d28027003a35ac0da94170a66055c99192770afa36bc3ff802b24f21fd4446427790de158c671865b0afa1ffc27292790aee077c6a2427390de158c671865b0b6616b433b82770186036413c827304f621cc44488c7293e4ad46b048c78b5a169400a85b7295a07bc01588e125a20e341a282b10dc2232c1bc86d31b1d22262d280151a0a40ec103820d0056352c82548738ac60e7438788570ee221ccb7195410a9a22aa439c39d076e31f40e09463115d09de2d685b30cee21bc671865b01d203ac044887311120e541d682770b4a00541eb80b703da5b2c01588e7118e081c89948e78ac65b8c38781c110ae22cc3f5932a9113338c2d685b30cee03ac439808910de158c687888891c324440ee88d0918f32944a648898b66169400a83d703da00ac32b888920ba420412188d911a60f844704889811e31740c692d11ac121ce00e83b51ad61bcc31381b50a6658f4aac93fe90df338c2d985ad10de19dc6cb80d911da21cc67188290386136cb0e85ad0b6621bc33b80d919c60ed46cb91a90af20f641eb8888911b249c0ee88e690e7338c437865b0b5a16ccb0e8677076a03646cb91a90af20f641eb81b5023621cc26d8889a5ce1a4c28d844490e70e74990854d2aca262a437c919094622bc32d928910ae1dc442892811b2606fc48c83d9004e007446381df111253fca3a886510de02dca34927701d214cc439815101865a94b6d888c918f196c94488512502364c0e08919095a023cb0e83d907ae0224224869301da53fc05b88e129fe51d44689505118d24666c98ce30cb616dc4558c7d251206fc428888125020e344c3947512320d1c95a81151991365e6cb8983095a25c26cbc4a3094e25ba6c9cce30cb636441d496cb2641364645784a31155139632d87ff100249e43eb870f0e120d741ce895312c2255422884e509310f161c483c49b07445c10890c29aff16cc2d686769afb1ff433b4d7581865192358c0d90d6135ae06c81ba9ad30e1c6b3d69f2511359623484671d4535862a7857d10024a0463e96af299607044684d5191e248b2158c0270b6e1ddc95a82b09a9f0e4c05b819f04b236bc9684d4bab3207ba6a4d05d1d3a420249dc6d31275351e01682569a8b4c849448d4499df33bcb8d4d45873a2292268c4d10e8133c63ff880124f24a0494496ae99bf00b41bb836b04ad335e1c0958c999b55bc93f864883bf33340ef8876999b070cb7a490b87b60f5c23f88269197242c0ee88ca92470f5c491906a997f15342b281c10afa532c4ad880111a24a04a4f9475122131f64a981c1115526c62128e40935726740918884931b146c84a4965883233c24a0d32d077924b6251858091db022407546f184361bc245dd45b10011b16a4692d4878f0d041e344db98fa254a244c6c512ca136c24489ab002a009c011801d071a55744c6855111da21143f386b5254626c4ac088bb107e49e466648ed93561ad4362896509b626ac00a8027004600741c6955d131a16cc2d685a50b6e5404adb949f28ea24b226dc6c512ca0e34013801d002a008c4d585530d6a55744c684db25aa1bfc4968633197e02dc670819e89b71b144b289ab0d6a154c244883f108a49e43c887e709b614a4a12894124ee24b4672897d11d9331e2d285b70d79241e369802e912300b477d46c58d8a24b41db8cdf120e22ecaa58891022a335c6634d2f87b215dc09d884d2db5241e2d985ad0b4a16dc1468293120e56dc68ac0d91a1f02dc074497b816e4aba362c2b3091216cc2d28027003a00542db802313561b1435d897b0232339459f8657131a32fc7cb497b93561aec2a982b3076e12241ec83312abe52a4422829f0fce1cbc4a092a31a1e25ec4d886c902821422687c3310de9340e35c92a299eb183437c4cdf935600540138023003a337c4b28ce3131a155419d838109121ad4a2a884510961f9c3d692a32e1e19244d88941109a22ea678c52118b903061ed83d70c9a0302672c027002a0e4c6784ce387b60f5c2ad80b90901337e1c685b30b5a169401380150b6e338c67295b719be33c605b8ceb8232067a66fc38d0eee337a672cce3125a16cc2d28027003a0054011823b03e2077496c898d0cae32fc8164ce3a4ee337e4a089ab0b5a16942db86bd19bd3386acb8ef699b71294a7c4ccd8eee53144a049918e2a0f22244cccd1122)) (q (ReplayFast.packedGroup 6 0x77e0118486803b122413585ad0b4a0f6430d801d215641ec84f868311e2422200ec5ad0b4a186c011826b003a070c4b488772a3500761358893110a1974a8d4015803a005424481df10d620a243bc02312d219744aa48298046338c39d8e6d232a05c419d88768e77008c41481c309b5077e00a801d07b20f5c0ef886b20d641ec70089070062015413590ab0cf24224246873b0b2e08747548467206a5534853486b802a239a0efc02304d60f641eb9047209237b482c90530062015438e86790892412c34a848d20a2119c2cb401591f6143c00e81df002a21ac457c0230b5a16dc2ba86df115e12e43688c9c804f14e429f8590802b16942db86bd11f6009c00a858918960dd41b5802d05ba04640d141df8b4a16dc35e88fb004625544428999067a1ad46a98c4b235d007601185ad0b4a0f6400e85b707ae0d4c1a882a5088e077c07588e70a1e161c35e88cb076603640dc8c4b0402046c1b5802d05c6040448c891312aa26744cc839d2aca1ad4a6d4919805a09ca465c5a5002a001ca398c4b03da242c48988cb0055244e13583d9122624642468219191d246610c8c9a9217008c498895491cf008c38c41df87ae0f64223802306a2242c473850f0912077c243d089090e55dc4aa48e780460d441eb83d9088e242c47388af804e00740a990891f52121c4d588ae91cf009c00e8153004616b42db8c9d0dbe239c48c8931910a06f445749198da212e2485c84d21fe22ac24449078b5a16941ec83d70c361122478c48d134522ae2ba886b8ab21642150c717004721ac01182a10b66169405b92d90c9e0a842d280151dee09641a381ee90d70a84011838b0b66169405b92d90c9e3b9c15080230b66169405b92d925a233949ed864f2b2d1d8e2a494688e9b0eac3a640c18ac65342011c0c105420e2c13585ad0eee008c1d6822f2b61008e2d685b705420e2c06087770dc2169400e801525fe008c1d79581256a24ec0f786c3114e4594103912280470a8400e802301be343a3b0c0b704a91ba665c93be81831ba424482a104d616b41ec85b707ae030405b92d7198e339493b85330dc225943b096df1276491c8ea924b249e3b442e493c5005e1a5490c84451b2d1d8637484890542339493b80b725ae14cc9ed810101825b2c1c5826b07b2009c00e85210a365b6c07685630236054403c8443075e22ac34c83c30c660c643b0857d0ffe200c93c850102ea21aa3b0d6cb105205d43b0876324f24a04a3888f08e9b0d043a648f1a77e24da470d441042e086c103912a8ecb1d9499548dd9166158c99548d9a91a1f12150d2d9054122ae1d7826b0b5a0364141941f05020da488d83c290d72214a2f886a9103156c240485b892e3baa243c26b07b241ec24690aa85631cb438242a18dd212241588d97056216b42d2861d0b66169424382a10ca5121e24382b104d60f641eb91ed244e471490e841d054254ca243c487054223c2243cc9f0563121c15886e90e290ac62d985a5090e194c1588d50904f17149e24487871a0ac420c82a1090e110c2d985a50cae09ac1ec83d7238247a490992150b8a4f1445584971d9203847964487856200542d281ed005622042d6801d01d6387c10093ef26ee09bc17f42b18dd21224413826b0b66169424386e90912209c150869511b2110c07588810b6616b42db8023071a23741d780d925a208e418c83790562238442686e1120e128c498885b0ac2522a483c8ab120e24ca470c6e90a3523760118cc7071a030c37484892d9609ac2d683d9003a16dc06f8d912da206fc41485130c7a1ddc36f893b114e00bc933920b091a22aa150c26b0b66169415048d98b66169432b83d707b2111c22292550dd2122413588dd1156128c46c88e1091a090c87448e18486441a46ec26b0b5a0f6400e923f23ee441424688dd03ba081c48e953122a922062d985a511024b6432b8d950dd2122496c88e091a700b4690489992de1904469488199c61ba424488810b66169432b889911c322ac47088d91216090c489c02d0a7e14e413583d907b60f74693848d285d242e016824300552386016826b07b20f5c251802b1b1635746b8849708da332c468ccb101c2232e10c8c909157260c32088dc913309ac34c802d1a4a361c6cb844304323262440c5b30b4a195c29c890b11e2361a374c26b0b6616941ec88fb0dd21c4c2c48587110219444a488f1254a35e46d58d87091a4dd2440c38b11f61ba42c385890e2616cc2d2888124e2193a440d2a506ee351a374c5590dd121be210842d1c7d12e613583d9246a49a4246920e844f12e41138d8b092e332a25cc26b07b235ec25c8d7090cb5cb4b94473581761202374c73525b251cc2d985a50ca623c42d685b725ce0dc41d592a50ae61ba449d802e8e6b09ac2d985a528e6338c243c6570d3509ce70f802a84d716cc2d6961d04e6122413587131af909ae1398489090e156439a92a5005a0ddc1b5961d0cb609ac348886f04ae252445288d112a64a2442fd2bb29fd09ae13984890ab21cd4135448790de121a135ccc704d5121e24382730912156439a92a52c3a196c2d985a5073a217c0de947319c6164444c865711565abc3498641107e331c6cf8dad24f21bac385485f84e6001c2444487890e196c42f928910a24a042438273091251cc671886529fe220239ac48704e6) (q (ReplayFast.packedGroup 6 0xdac29f83710a72086c1088d17102e33e42408255011e5c44a5983052c25205e016853f06e233e407095608f730894016821b19051d7601682110436345a391c00700760dd42a181d51022019c7db80ff015116f6016821b1a3511fe02e802d08fe346c10d8d6288ff14e42a2847f00ba00b44ca85bd0bc21c8c2f880070e461a2401686fd0df6119c2138c43043625ac34c8d290b7617fc3758d2a8e47001c016837706d6095c37e86fb1a46361412184670d162c4459288d508361a64bab85ba8b7b01744ca85390a8a11fc2de86af005a0ddc1b5825700ba0c6429f83711a46361412184670d162c44592841b0d321be46bb865b1d0620c40dd92792512296a2dec5390a8a11fc016837706d6095c2de84270be3086c01545bd805a086c01584671622091465482250422320c68b806700761a1c045405d800e1b0c01686fd06ee151437d836b0a7e0dc429c805d03aa17f470585bb0c3e19c49dc85d10d26095c23f85f10b7a5c4467f8d0b005a33e41218b110432119c2368c9101c232c22dec06d0b7a1d74b9692f71ab116f600386fb0dfa07542dd85bd21ce20a46c38d8d1b1e1a846c5802d0056072c1e786250bda1c8c40b87b911a120a620d842900da1d7497b8c8e8ebb0dac29c878901c2069a31fc245195117c602e86c30c3e0ddc349837105064cbc03380ea80bb1b0c37e837706e218fc02e85fb1d061a4c9a0405d80ba209444288d280bb5d7c75685fb005a0ddc1b593ed0ce24ee430e82570b7a20346938d171a4a34ac6768d1b1a5209942f8862500ba0f3c3ae480d8a72151423f837506e20c5c1038d351a8234ec698824308ce1b4c57b463f8d8600b41bb836b105221ac43b861f0cf21a4c34a8257112607341b88375040e34d46a08d3d1a7612341218b1308361b4c6988af90f860c5a0e6c02d06ee0dac12b837104fe0f44693802b1a2e349469585ef091a0734132862515b2199c365863f1019224e01688851a2e083c6414885840e0864642487d90fa199432e8b9090fb2e0c32f8c7290ef34dc01682071a4121ae699802d040e3472414c02d0a7e150cafc887d061214144148d1d040e34ca414d5f9061217e441480cd10d6081c69a841b1a6121ae016802b0836346a414c02d0a7e0dc4b888cf9040e33ea361cd9d005a34b4361821919411b0e4358da710521b0c0168d2d031a081c6a188770a3921f637d85f90dbd21de29f85431c16439c286486b805a086c69646c3805a34b43618da7041621aa361c6c319d221dc6de802d1a5a0dac1b883750bf64ee46dd82e3057a21f46b784d51b3a3ab43699765173921f60668d9c90ef5d7c6ce486ba5ee350a432c6fb06e20dd4187830d0bf25d2242dc6fb0b9e1af2414c02d105234b2361c02d1a5a1b0c414c2171aa91b0e0168d2d0432081c65088111a8502d60268ee3219a3be2055c007015602d22dbc00701624cc22d9c5b31f3637b40b08f588b673d246e0815f1ba916b600385d929bd169600893b289b7136c2d28ec908ce3afa2d2c46b08da470226dd2131d9a11a48e7448987b237dc107903e87b308941088dea8047517c93d90c8802b0d0c8794007800e122401180152aed0f5e18c9332854313ac8374007800e005600a85ad0b6e0a8447d85110ab2512c36186df07ae519c2ba893b254a229c6dc43d7854216b42db88fb002a144436f85b307b2023c1eb89a719c61b444c3899909420ff48f843d7854216cc047801528961b0c47d851107ae136c4938ce30d72262c4ce84a107c2471a26dc4db0ae2008c1cd82a10b66023c00a944b09821b44a7294a310a61fc427683fd1239136e15088fb002a512c2888023116622dc444889e89731b44a5142a189120a8401181c119c622cc6c888dd07bb2004940955e85430054697856319c65b2c01182a1133a262c251857d0ffe49e4a70945f12060364379893a85430a842b194e300450a8600a83d907ae214c42b872f0fd60a8404484490c1a008c368833b0ded0a862b18ce32d960a842be402380460f641ee80150b4a136c662896112aa16cc2d685b70dbe1b4438c84b889b7008c45285a5002a136c3ff92792af6315c28986d112c1136e01188a50ae2169426d85b38b66005226dc4890046256c9958ce309b51696011894d0b4a1224414871912451696011894d18ba005428885a49053008c00a8ce312a6253462e8579095a145c6978cbf11491fd606c86f28e771f9c3e845b38a2a23ea249c5690982152c2be87ff24f21fb4386870909da0d7424945a58046258400a85ad0b6e512c36f89110d86256c36886b91b72312c93544878d6a154ca6d444fa106216c83643db81b20ed497942a199c6365a135c37d065e0ef2113c6652641084e1da940e83bf113c1339320803b15dc3584015802a008c00e848903be25342cc887c83bf259400ec015003a23ec2c3826b28e6338c625837106d6001c97e821303be03840dd8226842716cc2d2865704d60f644b888990426361a0efc3d907ae219200ec8fb002a1564a79401583be005400e88fb088609ac34e826b11f6312c1b8800705424e64113c22712150a8647d85870b12110c13585b30b4a0f6c1eb80e10d321fd43ca865683bf077c003801c83bf007447d850f0542009c4558559121622bc952401d91ce122400a801d03be338c39d84870886486a243c26b0d39) (ReplayFast.packedGroup 6 0x20fc93c8781129a2fca3c0c50f0f01253649189370ab2031420c871729e5248e0628be70ab224dc50b94731602248c9d88c0e9247248c54c828928422d6a49bc9371815251e2ba886501aa06da49bc0c517ce0e74a258ba30ab251d441f92790f1a1e06a728c0e818b0e3449b8a99018a302c96c8bfd0aa20ea43c08c110ab2068c080878d0d6a536c60747818af21e024a1d47525be4caa499c4610f3d031606285590f031c544a640c5942e24dc54c838d25ae068c04e8101126630440df92d917fa15340628b5b074a4d0c0638c04818b4ddc18c854d037e15944a389430afe1ffc400880324fa49e43e7850102e605e408f811d2a8255ec94486cb0d9e301406287af0f02198c01885c529d924ce49b8a9907520e340d1810125b251cc5fe8b010aaa53fc41f884524f21f9ca728c0f0ae6302c2c686b50a1e24cc270494d926e2a641c6895b129a285c0df8c11288615642c88b5b0ce615cc6028c0f02aa19940919016929b25341e58c0b068e2e8c35c86c11d1a0634926494d8796302c1a38ba30d720c641c6896103464f6c2ad9475108a1cbc37c80b7043e5a744a649618796302c1a38ba30d72062ca75495b926e2a641c69443180a008c5ad4955870e190402e494d97fa2c0432a8641223925161f091c4926f4b645fe89451292304460583af071a24dc4009281128a51d4a7f8ba3160251a405b96050a66067c0dd81b901a2001a4a4c38d0ab24bf44a681a2926f302c4a489550a9624dc2be49558ac230124a9c48b091a1d044288708929b5c34483958492934b645fe493b8ac6152c39694748b5b08bc13e92af0b5a095249bc4a318091d9e0bc8767077924ce1f08bf2926315d49cc80070371249e0de839b2c6a06ba491c12303520574271815509c61b8c3689004923b0cf41c081bd1999246693e90c892271adc19896fe9223048c994490b860a5672128c24b04a20de2483c0910086001a481c1bb11f70d940d248f1845e55c496448e780de4c2246ec48325d200aa46ac54b0afd234e260855f09dd23462ab8590919704cc09e80aa812b18ac04a845c800f001c91548b7800e5702459c0072db922be00396fa8467001c11948a7800e574a452c0072c55227e00395b29137001cadd486b800e57120a4c0070291219600390f48f77001cade40cf800e033a361c0072b7d1aa600394de815b001c0564647800e191a334c0070cd1191600389788b7b001c32240a9800e02a22ddc00729b913ee00386a886eb001c9f942dd800e4dea158c00726d10a6e00385ba8053001c014425f88424f2c9fa41cd80923bfa065c17f04bd01762a785630561013e02781cd01962194033805d0536013c0e682dd06e20dd410284fb00ce08049de87c300760ddc1b5802d04aa18342a28539090252cc4ca85bd0d121eea343c84d0a39017614d86c3009e0734435860d25ee0174b9c80410d0e13ee37e84fa90d7073497b8ce685370a6c432c1cd0c1a013cb00429b8d86013c16e81cd06d60dc414d83c30e3200b4a10808f043633e214dc60d25ee01740209739053609e4343d4b10d310a6e97b837106d60f0c38c860d00ba0104033837106ea1a1c3e1808b0622144414d485b898220962a994f0901f01041f94205840a0c440fe4543992a20fa16ec2dd039a013c41286fb0a7e150c407971c904b4bdc16e4723a57655ea16ec04f0196073215dd3f90a090ae615c8ae70c722bc215cc6410c762f120e6c04f039a00b415c8c87042e320a15cc02d0432088468c41cd8e46013c016836b06ea073442d82dc839b1b0c027872306d614e40e6806505761e740d141cd8d86013c1b8836b07860ae40e685d1056f0104a0941cd8d860dc4027836b07861c5c41282b70bf217f40e642b78d86013c15b837106d60f0c38b86950d26209437d802d06ee095c9d5871906ea2194186831100ce4cbc36486df0506144407085bd139e2bac571833d280d2196afc95e7039920361919490839b1a4c1bb802d06d61a5412b867910d620340e642b786e20dac1e1802d06ee1bec29f85430566598415b82bb0eea20a40c4871710ca1a54afc82571132226c03480630a1a2034095489b8f3a0ada44cc03d0dcd0aee1b8836b07860ae629f85392e490ade01682b71a3234a415d8cd8856f0adc15c82bd19b922162e6876890ef0e1c52d482980ce1e723dcc5fd2bcd1da634a86508e47013c0168d23042e3532343c06706ee0dc4a6b463f8ed21e9a02ed7312e69013e027805d253e275202ec04f0c7e010402e85450a721ee4414872301161a1c43b472380ba013c31f847f0e4520a602e804f0c7e1c8c033847f843611fa3dcc05d009e18fc3dc806900ce20a410387228f731ee431f4877890a0fca414cd391a66108469a481791360a1c44a47b986d614e43c481a28e47010401685450a7e14e42a18d230e4650bc690975f278634ac3758d288e4700b4015853f06e210847db971119f118fe02e863f0f72086c31fc02d1a46089464145bd805a16f431f8d248b7b090c1208cb6809f017401685bd1a46013c39187b98432325a391c37706d600b412a8d230e4611fe1038d38809f01742de8d631b0a11fc027841b085235dc64b806906d64c1caae94b2809f017401685bd1a4614fc1b882071a72342404795612e221ac402745bd805a17c423f85bd0f72109c01683770a8a)))) (q (q (ReplayFast.packedGroup 6 0x83482b40518832014481985d3043a5c5483c421d819a0b6203fc033041e4112028c5e5006709046ff90870066415c10e903300a201b46238c9e80a309040754033848237fc7058fa700a2033483484290bd61d247b2803700fe1ce43d98057215a00cc753965f104100ce0669069006640cc16986c08bd709046ff87491eca05bc0b090571c163e9a120c5eb01d217ac7538b112066019c16790a9210e090406690690d0a1d143a845eb807617aa3a8d41b20f117ae0339093088617ac5889033042e415a3a4c7510e9237fa3a8c7511dae208610c90328ea31d246ff822120ad1d2641490928d67081c81945e5840e41122e5c5df1b5d104611185e4819b033481985df08224d4c8494411882237fa2e0c2cf2151033606685c08b7f086c8194411819a1016112909c819b033421e9092819b033420285d10ea110168228207206603ac07484410e910336066806d208a081c81985bf212503362e59033009a424c21e841119424c4c83c8fb32cda03342029086819b17dc0664405871e411485486b3045e1012359c265091a2db4211820d1bfe17962f590568b97081c82293fd043237fa2e0c21b21390b66834841b210d001623386250d02179421385c1079e12344109717216a172c1f387bf000a00dc81986b31eca0b648564821891a18943d887b510421f7c33384b5074e153cab44cc98a9e1adc41a92d4998f0d1437148fb836e06d429988fa998b0b4c8854157802200340ab47fb8ff64f4402b4a2d807e3d1a2d6c30505fa03fa158c3b1145a08bc13e81f9056216b2474c8e90c9132feb318482838b14440c481c50dbd0ac61d8822f04fa4bcc37d86fd19be0ac432592c08de31bc40154cbbaa4e200265bc331119932c6a4f94ac84a300b41284ca98ac6538a0e6c02d0399206e01b881a83a3109c0e84ca5863a59e2650c02d1e01327e0168efe9053110c4144c5d8ae206ca1bbc36f06ed2c460168fb4812b11e404a49418ba659aa48cc31f28a10976b59825c91670e4445946c3870646c217bc3a105ed0dde1bb86c291d34ccc3d248e3845e51da466c9410afd232648c87fe918702ecaeb4895912a22fe0eb81d30ec30e4c3b048958eba233414688bf0eba233440b886107020e7444a85af03aa16e40ec833b12120704474855928961e3446188e30dbe5394429879912d223241d88317130e0604588490998ba1922430c75d119a22540ea81d710c206f448483b104fe09f432d8d74993b55f4aa04c9b8a2a4df264cc2070436458264bc1d503a613962728207043238623dec31b053e1ef2647c1d503b21b2436986d1125e25740a08c8587620c5a641d6d90ce211fa12fc48f04bd31f62ba81b898bb1e9493e927912f1315ea63955e9897153c4d0c1c107020cc44d092d498174b7cb604c058a1e164a4bbc9771d4609141218e9296030a7cb404979aa825924944490990c22324a9a889491ef4a04a3e48f38aca219e2a7857e902f07540eb83b516011d762dc875d075616bc37088f711e60eb41d7801b004a24241a38151102e07540e986d312f2219c0908fbf040e3f224bcc1d5050e07d443081211f9124260e9875d06ca57fc47948f78eba0eac46483ab075a23da479c75d075a0eac47988c911ef0a1c47b48f38b4e16e435f875d075616bc3708909075a074c4bc88bf11e60774369912292f3169c2dc86bf03aa07d43699164923f153cb7849158cca031c80f49098eba25e448492d92d8924261d592d90b7216bc37089150c8200bc35b86d31211245635b89148ebb169c2dc897506d61d7435f8c050792247c2da81d31a52090c6d688850436368a602c1d30eba169c2dc89750d7e25e469481d5040e34fa3b4c1d503a630123aec97506d60f0c3ae834112ea16e42d786e10b4e186c0ea81d30ed230166a182071a591da62da85a703aa075c0e986930ed209fc6028d271a2e34ac13286d311ed30160ea82071a8234ec369824311911d764ba847f83aa074c3ae847f1a452d6e12282431d612c462d385b90d7e07540e98979134d247e35b891e934f269c6684b0181b209f24eac1d503a6444c10890be9357433c1208eb6934f08641038e2682b30564718816d1b8d05660ac816b1ee5268e4d1816502d63d3a4d1cdc702be37724cec17102ca3f4a4ccc1dd223926562ab94949317046c9c5498783aa07649c24983873a51d494c826a924f15ac091892692f31adc4614977848a0904816491f8d6a247a4bac38d256516b61d8822f05060e4c1bc82ab055a02a42d64971894a525a4b7c5fb220125ae2bc896b222a28ea4b5c4ab096228ca3ddc2832c8e1eea4b4c129063e1b5c1d0928e92cb54e40d74947854a53ba49bc017001a251a16fc2a506860b7a3c0c5530e810316602893712ca285c3378ba3181651d441f9279018a517c5ad40c5818a2f9c3c08c1112d2070454c839d126e259450b866f1746302ca3a88490fd620fc3f692790a9e30142b0894d003a046c607870f11a612342be4969926e259450b866f1746302ca3a88490fd61e046088c050ac223524b2cc0b018a2f9c3c08c11038630142b083dd87ba23524b0c123058d256e65c945e929b0ed406c81b4926f03145f380b705262c02491c3e10aa213823c0c937142e03145f387812aba0e445d1832f0e2e0d3435b94f48f0303145f3839d124651cc5808bfd29fe) (q (ReplayFast.packedGroup 6 0x22c40cb85590b1a332c49748af915e42ea3ebc7d70fc5320e486897284bb09746418511121a221c0de88b1284251cc47f828911bd320e4868ccc927320fca7f425d99b224e412e474985ce1d2249cc511190615d43bd86e3000a332c369893884bb240428e8cd9073a117c2aa8381121a22c466e833d077a1e9c94094ff2bb64b5446f86af124209741e783d1109a416caab840512693376668888699b315c40cb83d507a633643d285550f3d33662aa8571032e0f541e9879f115e20fc42889072af533462888ccd99962692650c60f085d320e66588b492af143c9d049019202320c48689969203255c2ba86b11202143c9cb49019906332c4808cb31349255e6418957073a32842878cad1169332e1ce8cac8e931b8c3a44cad87aa0f4436894e50ad258e2650cc8312ae4e5c48688b0930f1d044c34c9f894a1f6264ec8af0fde13ba641c95716da0f3c1e98c830ab251cc96b92d9112e02744548555192f53fc3208c8f908e1f4c23a4c838b7a2db25c3cc950fc52db61e783d512b251cc4678553070e1ad49ab945493ab1fbc3f284d8914b15ac0cb83d507a61e04452498790a253924bdc3810c9122963f788a492eb0cf4953458b8aae162a4b3c3cf07aa0f4c2a984df8d6a137a4aec79f2c59255e4788937129315640664937832e2694498c571117d24be2ae8573117e2692486c3cf07aa1ad42a993572abd241e1c095db0dda1922292c7410a4922fe2a988be91e315ac1ea83d10da223c427648f98d3a110c07548f18fe2214c58b48cb8d6a154c26b48bf879e0f541e986b50a63511429848a587aa0f4409184ee8a4b1fbc45244dd89ba14942704755995a1d52124c2492c2922de15291e105c5095e11783670556095c9578045005122ce93e9279193922be1e983d50e81229636884ec914351d441288490a521fac46a489b8cca1f6244ac39312f521d6192832b063e27e22e0c5b71e06026a2dfc5bf0b8121c608685b690d715d4432c149037121862a7945d277d205e10782192181055e0ab8fb68ebb08d404d475181b20a0239cc65d17d51b8635685350a82121440246bf8baa18ac0ea40138026241a334c013126d191e00988ca8c8b004c49845bd802625222dbc0130b6d02ae00980aa800f004c00345b9802622da2dac013116516be00988ae8b4f004c45244fb8026567a23fc01311350dd6009886a8293004c0a4436b80262192190c0130c8d0b6e00986688537004c322423b802616f2054c013015102b600980ac83db004c27d41d980260dd20eac013053500a6009802883a706fcb81402584a207b2010c04d1989006e2ab858d0a7a02e4a5a89948027074c00d887103b2008443a80250762591c349847f0025074e00d887103b20d42012c895003621c440b829512cd006e16d81d503a6238430681d9004216bc2d3801b004a186c30e823b0d2a1a4c4c3964711e20e541d683b5064205444308c97052610ec22185090ea10b6e0ea81d311c200842d785a70b72186c349823b2c8e0ec4370423b912a21d411d875c83b3076419d81d503a61afc47085af0b4e54bc64b41d983aa074c35f88e1004216d42d3836b03b21d7439c96d901761a5432741d9917e0dac0e986bf03b2045416d436b83aa074c35f88e10b5e169c2dc836506d625d430e80890d7a22844d348bf921a07540e986bf11c216bc2d3861d01120cd464b48a18d6a255a43ac81710ea23e235fc6bf0b4e16e40ec81d307220454afe4875850e225235fc871102e225414a8967050e23e443a890d03ba169c2dc86bf121a275435c895690eb21c4010869306960ec4b234871804216bc3ae838b190600841df89749053067c0d08365104f14cc0dc4817852622523b4c2191c511d161078e1680431d140ea81d300421da4106821721851da60ea81d321ae081c89741d7841a085c7014021912a1da4149828711f20e1c40b88a10026323cabd8851250251544ab40138026075c00d802106a20d4c1d8889e86430c84497832710e920862a78561094e1b123a8ccaf12b91d2e05c80ec8e931b5c0024745917e1d7239cc1d703a650443ae46b3a9b21acc8ae82091ce91ace10f820b1c4917ae1c8955c8bcb06f499a45c19aca3a622dfcd491aca2e1a208d15b221a0824739432186420ce443844058da6001216cc6d100090b4eaaf883f24f2539a127d453162d092e0ee9030843b5064b7441e58d3a18a434f40cd8a1e4ec2046c1e5114d00ce033803f0bba2242002c033213a03348348005084e421a03fcf6d0371014630182792739001610e8dff006642742df8005005e0144822806700fe42a4019909d1a2655342ec803f20463a9c0f788912ab6092c111860920ae41e412982ff011a567413a8ef080ff00cc84e8d13044a084410d82231bfe41148199057007e556c86d4005806642740669069044a084410d82231bfe41148199057000a3a9c3a588270b823bc2002c07f1a26093c86d90a9000a41e421c9092800b421c019909d019a0014834424182ba147203fc07f1bfe0876019840480ff00cc84e85bf00a241140338033213a00fc208909280af0aaca9240518066084484e403380664114359805100fe37fc06690690ba600fc42190792126110c1208f65043a06341e6808b0c3a42b403185f700ae3bc487690a8843b00cc10e9044848300cc8228ed7043b) (ReplayFast.packedGroup 6 0x5cc45c84d912c626a42b8819707aa0f4c4bd87810f4d149606588bf135113660658173117215c40cb83cf07aa0f4c26c92d927b6263c293809d016e1e7c47587cd0a4913660658173117204044d483cf07aa22bc44b84d8915f15c40cb83d507a61f8c3cf8897a5b2149a0b9c0cb0aee225c08088af12c656041d7888f037226a408d8c832bd605ca457c39d112e04040658381077a1e9c3f28c831351225e065889712c626a4426893f0702154c666966712561e9c1c8958b2502067c2ad8705016e263c44fc64111d5225e2bb83cf07a2505c1d793db012206e42dc804720be13f482d4825813a543a3f4c01303711f462b08ca28f5f0f541e981970aca06fc311475b89960514088875a8f4715942a7889e8a630e04b87450b879e0f4c647875e827b04cc09e85b683c3078445788f10a15149e0658c8d135215444c7450b8a16152429185270a9e4a54298450b8f5e04340898101079e0f541e9850b09b21f8c3f487ed0fa6209404e80b70f4622a429288968f4702dc053809d16da0daca0f87a30fa23222412c11501962094477892a904b0454086811302020f44469811b104a23065b688fa8a17032c4d488b1181624d436c850a8f5f032c1ea83d10f5e26a445889850abe23040cf88290726046c46f84ef25ba53fa460c0b1014e324c3d147af81961ebc4c788b90fde02c405387d11926258a3f7c0cb079e0f54337819f12560e4c35d88eb09ae4d54a8047d1819602c405380b706d623ac4a6828912091ebe3e8855f07aa0f443d1866f033e0e4c3d787ef09de046c41488ef11391ebe1e783d50fca4a0426b86bb122e53fc46247a3813a02c405380b7193a0dac4a687a312a2235c14488fc8f470f3c64b88c111b61ebc3d1945e992f0f3c1e98c96993b0f3c1e988cb912e325c45447d1879e0f4c9ed809d0162029c05b8c93112e22a432084750fa21f9c4654c9386d626b2646c54b0a9a2612644c3cf07a6233c292895093ab548449a4531819626a4298892a915f0784065855b25b202e494a8b3f017e043412e89d5117222bc4d4892b032e14c24eac10113aa209212ec1a506ca2db40da8903026e09741b54b6d81aa2db2605c6f309862db60688028904b0f544588825113927562af81970a9e227c4ac8531121d25b60658837120324ac4d488ef8aa63332457c0cb0ace267a298c3cf07aa0f4c2a986bb0a6107860f080cb111e153c48044c381aa130a44fc3d507a6065c0e086228a17157c1ea83d12d5222bc3f8835d2851078628581e1113e332c4ac48bd8a9e302c96a48a586fa0cbc1ea83d3119a0d74311489fa5b226142a689008a4b190423a45198da222f2285c1e1019626a212ec53d0b81078606588a50a1622e412e80cb0a32263c2a981e10a6614e4292873b999a24aa292c805079e0f541c890b92d9e4e2429287e309b20404171819f06da0dcc0539607113d14962b484e307aa0f443f688ef09de25b40b28c8c83c3154c06583cf07aa0f4ca3488eb0c82078449583912b160694080809d09b21cec23a4519819655741c888c71255097627185250a3227542a98569079e0f54477825d0fc613640af905e93ab138c5b6451981960f3c1e88d5f1aae322421c85188a4b154c2b484e30a4a25b41e783d507a205940b589d509dd14962b483cf07aa23bc12e87e31941142e27180cb079e0f44292850b1abe355c28c8439193a3222285c52509c6032c1e88cad0a3235cc2858c93193b32744b64cad8a4a152c2b483d1191a32742bf83cf07aa0f443ff88010fda1f942778ca182c2136264ec54b079e0f541e8816502d627544694c8d993a35cc21f8c8c993b10c421a8c928a4b152c292450b80d25b9c2854b6d8196146a4b6c0cb079e0f446838d0112da33f24d6c3af104e4c8a4c9c54b079e0f549ed810109b24f542be48ad894622b24b9c101167d25b62188518926f24c446a490d819624344b1493190021f94465442f83ea0be2065c0cb0aa610ba3e4c0b9263110be5b6842f120224dc3e449018a4a0d7465648ef87aa0f4c2b4879e915f0f541e888ae819710bc4d280cb11e222c2065c5bd0196256245ec3370de922d6429957a8f9316f445a452587aa0f441e985690a4910be5b6842f0b7a4b644548985032e24c2217c42f16da15cc480855926324c8ca398591013a040438987c912e612bc4d647c9879e0f541e9855109b21fa43f387d3108a11d431c94ff11dd10be2178b6d26320274480845f071a33642de83cf0f961c4c6ad905d0f9226b449888bc8f971564a2c442f96da15cc48083cf07a232743f487cb0ab232844b6842f0c1e55ac4c94ca1a5b22db264ecb6d193a4b644c24c9d96da1564991810119070f3c1ea855309b1232e1e783d511952db60658b6c92434a2424895408f930f4c1e7855508e21f443e48901011e0f44650486d8ae64e3212ec3d507a23272065c25d121a2484065833d066221fc66e886c924324341ce8cd1195a156412e89010f1a006c4c440cb921a221c641890d0702156412e8901079e0f441ce8ccb130a26942b9858d2aba2cfc1b283910d82248435b8ce3037a22c40dc9733019646ea671c1010ece419c8428775085a426a66ec837110d320e4808c82803702fc00d4cd9a16e4294b8045058a0a18141724ccd879e0f54a3a892f8d764d5a12ec92f04ba4e5a497c25d121a))) (q (ReplayFast.packedGroup 6 0x7fc2cf83f8836315940d8499b8c5e026422e4875933e21d44cd49afa5aa29f24d4c6c1132e49324cfc875133d26960a781470051267e19e833113ed266e50483371729265e35b86b51755264e1ce87ff2af220224c8c53521e1263e152831684d70e74135498980ee503422442cb805a0b2a4c2c70f12ce19949df8b4c847b08f40e889b1236525c61d396f89143041c450496d8a6e026a356c4c90d59259e9df8bde802b050400a4529827e14a24b1c36f2c0e0b724afc32929412566256932a8a5304d401444738962153435a86392696211442388490fce1f4c3f5857d0a5614a42398aab2b0d2546195948a927f102c22347ef8fde4efa49bc3a5018e1f8a273c4e710ad24d62b084a326551fa62b087e88ecb128c3b2945e863b0c7458047698ed2430a498c2ff11760b6c13f492b8032003408c4925803e03dc809491b949a197451f491783f63212489c6b90df1243e2a5854d18bd24363698be2920b1b4c60749018e2a4b9a374c5630dd123feae5875e80ff04c4086807e91fb57b442948fb8b464c3a47ac515016523c62a9855518bd23be41f927928be30aa238c3e108e123ae35b86b5179d02f61c980bc8e4f1c9c3f048e58a9e160446fd2df29fd236e3698afc91af0ebc96848d3870e1e02467c6d32e79232e1c385630f01231631c863b16411e86369832b1fb51df6333877d0f4122fe2b692ac91771bec98d48b981fe00a245ad45f18d5032ea2f8c728017032c00547a181961e823f0c0cb0fc122c606593f08b3b032c2ce472781961c9a457c6d3180122b656e88a9a8be2ca2452c60f0ded16fe2df8d489147154c35d8706913f429485b884e8f770e4441440dd86561ad4a7b948b2c4620ca06dc22f07260ed4ac495a52bc20b6c14187bb01ba036c94e85390b69227636090909137158451f4897866e3322447d27710f22fe2445c3852e31221e59481dd1791220e19195a29057032c1c387ff100249e494092892af65bc438286a10bda170c31b882a90ff0e341d6899090d327c40118a3e90c71b4c54a485d9232509429189129053156497e81a3008620961d9886b01224e623f7c6d312311fa6251894284af0c8412b47e38cca128ca3147d7a8be1f362518cb88f5f51543b7d2bb277d19862b78661018e43243b789708f470cf4466450b8a9e142a3c0d45525be23523a0c67f2dc51cee255865d2dc5179e25597128a4b1ffc433450ba9fe4b7c49644df87025094939970e89b31c4c3fe449f8ed62144abd96550d92046c3a643d58682594a1e9cb6d03750f3e0de967c86bb0ebc2bb87e9282d09760588b6c83c32cfc05c855b017e043412e4173822a043c33785b7027e02040c840cb83c205cc26c84df01960d741e7949d10c50f3e0658b3f06ba21fc2b194cb0946220a1aecb3f0a9e158c1ea83d306ba0f3c0cb87a30f3e20fc24f837b07260e3438288cf0c82254224fc35d079e153c1e983d50ac6065c3cf87ff0afa20fc59f819f016e127c45f8984893f53fc25188da879f2cfc2a783cf033e027405b8c9c879f0e4444e88ef11610d7609d85e70c4e20a41b68365093d032e2b181010a16032c025873b11de320c4b387e306ba065c93c870f079e0454086852511390f3e42e801d10d2199444140cb82021cec06583cf12ce1c646b6473b92b2221c3d18113021a22c4292cb6d0c4d142e080854f0ac60f541e9850b032e1d044b388512af6221c36989d489bf136426f854f0f5e142e2a783cf07a64b6428593db013a02dc05885248a174b642a783cf07a6142c04e8043016e149605385b91195142e08092d925ae14cc28588a9130a0ebca0b801d0a4a581c06883748a174b5c2b1850b116222b44c9450b8a6604041e9884d075e505c00e9607018603441ba8525126a265c28588fe8a4b23bc641891b170e23d226fc54f0f5e136429288ef0e76070c451890f0aee0e443ad955d12a21e040d2819f0a6e045c26f47818a9e027405b8c97119d1cee292854f0ac61cea292c59912b1136626c85248a4f22ec2bf44d98ac6149c4c48781134a153c1e783d30f9a13642be88010f9e1f94238882519051f362a7895f0386222c337949f013a325c47247818ac624dc4d2473b926215fa293c54f0a4e222c96c955d12be0e440e188a51249149e41b8525924a23bc4d2450b8746128c44d44d98946266a1e8c13b0bce189c1b6836507a220a424fc1a3016214d407f8b6c87a3044c0868b6c82e7078406589af02e60f44447849f12c6032c4b6898f0a4e136428587ef1351142e065809d016e227c28544d981960454480449f819607844d7817301960f4444795810a490f46065878112c61cec47584d9117215dca0b83af018606e40a280cb13520ebcb0383d107a61ac42db899f120a4f6c2b686650202127c3eb8c8289b3032c1e783d507a6065c2b892d9131e149c320879f0f9a11d404e84d88e77032c3c0896324e21cec45c81970ae202dc26cd50f09b11cee0658577282e0ebc0dc89a9028a49c429380cb16da581439d4781819606f445c85770d62241414488eb072602dca3489a9033e14dc477892b0222581426fcb6d118206ec14d836f01350bde17b87991169136606583cf07aa0f4c4d4852709bd05ce06589af02e613643c085259172065c2b885248f03032cac0884d111e0cac49f44d9819624344d441738196) (q (ReplayFast.packedGroup 6 0x89c5bb85610a9e15fc43c87ff10022d4493e92792502302cb2a957b28fa046c364874d1681089e03b85b9109a0e9c2a7822710f22fd22dcc14b00ee0e9c2a785b9044e2aca2dcc3a70a9e008c519953511e6582c1638bf510021b2408d92810e9a51f45de407792aa052c2dc807709462b6425185630a9a15fc6508801109a302c1d48d288b7301dc2dc814a9a5302dc69445b98b72128c2a68961109a21e457c496194ba276447988010c964a0493b89608b73128c2a683a7016e4f6c07480ed007a34a406885b89a5303a406185630afe4d0c400928110f2333666692771521348e3748a54952b0eac3fdc5791201192e57c81d313b101de54a814b00ee192c3fd4c85816203b2605d281109a49dc64e47fb9a4649dc69440778b061ffc93c814b152a15e42b183a70e1e196c3fd807718151fee2c187ff24f2517c40092810c96153442692771999192e325854d0aca16043ff927924fa550494480c30ff6328424b906d2d8e41f23fdc54d0aca16043ff92792af61b2493e965502365504061864b1006140420c83ab0e9a4b4483e80eb063201e421c843f0d823214836905d210a1fec0bc464b8aca1534647858083cf192c0f34d298a9a1d6c3748a689a47160c401850110024a0464e83af0aee581c0dc814502364b442db8c8506324a6c9ed4d018dd22a42666d2d51505323e45987fe92c351f4574426592c2099c1328f0e9913452c106918a9817420c132903a960353fc4f04a958af22c024eac6150d39259632e8a7092c3453c1318f3281370b7404d47e3874e1f8a0abc18102ad00962ec8024925b15344964725806e1c9216bc68b191105660ac8c8e85970b5c16545e78ac2179a435c3b310d51d26271874891e706fc4794953838609aa40dc5c9103522667b5822f075a0e2c66646978ada254a292c39b12c905ee0bd8898850b06fc4b0414b850a052c34b8525038607044e045258d2e052c142852516ee28cc55983990b4f15942d345258d2e052c142856113aa14941cd85610b4f153c2d345258ac227ac29290c893ab2704537854f0732169a4b6c54f0702233234bc28502961a5c25195771193070c0e089c28f470dfc3d1414b850a052c4b681c3109a28343ad886113f9169e1c087a282970a1434b84a312da070c0a589ec894f0cbc1be88cc850b1a5c2d38285183e129c6094285895a0a122d3c6970b4e1c9c46486968edf1dbca7f48c9909a23242518bdd0eb621845d348c997be218468045a78d2e27542a785a716be2a7460f88c911e5169e2518a9f16c223cc1d29343058e2004061811b250251f4a7f8ba9160e0e4405b80e71852021c04186b50b4e4d2c118946093ab1a5c2a789d516be307c2b08c0a93ab128c4ea47278e4e06fc54e84a3153d27564268cee92e325c461384a3185d25c625584b1183d1c9e50d84a314391a5e4b887270d2e2754b6b8d231529349e31c875e9a475b5c1ce85630702160440487ad06720ef254ac9b70ac62a542c0880110124a043d6890699eb0cbc1be92ac8d2f1c9c4ea89710ac62d7c4f38a6b0752153498085810cb6200440192810e5e1a5a268d4c109a24d2a34bc5790e322d8c35a934b0c6618e45b4833f19ea1a5a393c72712e255da393c9d512e21c9c2a68a9d0046307a393c56312e216043ff88b31a450f961f283e30e4d3496083897c9a4725c44ea85630b021ffc93c945f153d34860118a329a3b53fc5794d1b851e2a9a0d8c3a50361239650d88e513a5052e1cc854d0295345e1bf970e9a031d6c5d449d592e225b62bc87190eb6275214dc29b0371052e3ad884d0aee345c06181bb036e0d940a2814b0b6e25b40cf8d010535345e68b87e3141e0c6c4ff4d1785121f8c50789ff147a276435d829f072602dca8694a892e325c40e081c31a2e34664db89c30ac227043b289c49a2f25c40e18579109a1d6c689c875069a1c64684c6c1235e341e35b86b5140124d64f687eb12693416aaf92df1269340601e80e499fb02a4074475b8aee1d6c67e80b1014e2db414d81b699fb15dc3ad898511820a6c5b6896c92e325c44268cfd037e2a7c5358a9d0ac233fe2a6895a99fb286c4f38a1d126e26f24c2c391022e067a4b8c97117ba153c37449718ac6153465c856312e2261267dc6d3141133e69df89d099e3197c6174cef90f22f7a4b6c1bb06de25b44814257845e095a676d371247533a68ad8207221901de02c8d1f2a3e56740fe8521001a01c403b4ce7adee00aa672c04107f1338e112820f22c107fe0ff94b90bfa1a5a66ec689245933669df8a0e84af07e412b8378855b2a0c4308a9084af0ab40fd825699a31ad45424ccdac2a0952665c5332791322e6459188995b0ebcac0884d069e0f0a310c5a30c41328e3419082994321e45a94c9da8fa299a36dc6db03a9015e0a38056992f1b4c5cc4c95a5aa2efa649d08b042240f2647d3a91be920b62cf882c991b322490e8683244d322633f8689243d32164f7893b13c5320e7c48e6102c23fd2635c25b0bb2095204dc0290152026a383d2cb0e0d06c606381b0981715fc64a87fe972b2f845ee83e117b52e1e222804108952c06290907c95570e744664a958ac65ae2282cf4104b104ee09d85770a0a4eba4eac84d13630d3443a90588cf7489433d922c933f010402581908a4b49f42924989a5ee452203bc0771312) (ReplayFast.packedGroup 6 0x1dc93b814b075a1ffc40092810c8651f45404643a4f249f403b96832a824a241b980c3092e41b407480eb20fa02c4321476f9566260458e854f105623ca2c0c6e9151d134619b83832a25052e0a585770d6201da258c6e915e5095e3e888c88297052c12b84d100ee158c25889b51a5e532a258c9bd0ac615342c089cb0962523469345818a9a34bc45d86e91375134603b814b04ae35044da94ff107e49e42b18d2f284a24b44dd42578b02095c0e0814b0ede289450f84d114391fee9438a1c8edf01dc1d687fb0b03095c0e0814b0ede16044e994ff10921fac635476f80ee0eb42c0814b0ede128c4ec94ff0c820e1c42288470f221e1466c92d124ee0c6469b89fe8edf01dc1d685810aca052c9688319125a532c3b7492d8a9a49dca65892c8597035c165492d8d8a273a2c0c2570382052c03b8d4111762254504863328f6287a298c53113a1095e12b814b12d61602472c319266627422c0c8e50296095c2c087ff24f255ec49680770af2015c67c8cfb06fe241e14b8993018923960a582570b021ffc496854d00ee4a344b045818aca15344b5858084af2554496814b0a9a239425189d9094624b403b85650296153412b8cef09be283a472c3a90aca01dc2c095670ffe200440492810f5a2584946890711c925861d485650b0220243d688012502559c4838cfa925b01dc0a589551a820eb42b2854d25a20c643b79277139e2584a3e92df125926be3208a6491f30ec49b647a38d361a742e686568cd719ac4ea414b82961e8c0e18d3c8ec308bc3b047a3829626bc47c8077038615343d184a310f22a423d1c563073a153454581c30f46348a545c80125020e4c05b92af0c661d7a0a5c14b11f226bc635946d151526be6a481c3135e34f26a5c779023135264d7814b18d715342b1857f0e4e15f245dc3b1072608bc05b92af18d622ec19082db2ba126be2cc8077029623e440092810a9a26bca7f8a569a8b034c06b8028935f0ec411788950ec2094415289ae91f315342b281bf0afe23e46a28d49037e15943ff927d266a0a640624d499a8a052c0df85650ffe49f499a88f9018a15349368bde9a8b052c0df8565126201dc2bc81bf1a89095e1d88393045e0ac4af2876101a600b412b4d47914230a26a2c0570ffd23e60a588f8859707e414041a7aae60b2c3b04057a4f255ec36492890cb649f4b2a811b2a82030c4bc83b1266607e4b41894b06a60da41ba80570b6e069c29a853313221434290843901cd23e62a685790e320ea40df85792686425499080c30a42196c47c4d4386a25ac482c4d3d8ac624c2698c03b01150cce19986c68297052c03b8c0b875a1fea156d277045e302a0a5c077055a158c6a0854d029634f4698857d094634e4a7f883f24f24efc5484d41845e22646054d318ffe200493c92811a6253fc44c8d389a7b052c1d692d105660d3a0a5c3ad25a20e3493b814b1a7a34fe52987d1150534f61c683ad25a2052c18c854d070a34f43f494750d6a041c4228791058607744b04d3d94be1f4455e42ad80ee0ea40df8565075a4b442a68d3d069e22642bf93212686200432d80c325020a04a7f9419055a128c2274899816e226269ec1bf0aca0eb49688319071a153493b86c102965a742bf880110064a0439794ff1a7a2bac35a9483206134f60df85650a9a149a0a5c0b7029534c69df8a7a926315342bf464b8ac612c4a6542ad8c9629720a5c22f262231ac016893081bb4fa496a407780ee0ab406e89eb037e29bc3ad884d16822d4418e8b7881bb0374680814a81bb0374156814b0a9e34c469dc9d7146a0e1c69d94549a6302dc9ed8a351a6234ee41f927928be28ca698d47513fa2546670863328e103760a582ad00ee06fc06e8ab28f9f1ad4a2a8951108a2a3c3c892771a4a2a0206ec1bf0a9e517c428928101ba296c48f86b51569037605b93db156a0404a3a8a8124ee2a3c36980dc89cf4a1c4f644d18c72065c25885630a9a114494388510f9e4a0426842ad855a052c6808d3109ce2734320838729fe20fc422884724f21e443c293bf13ca0eac93b92d113c60c6469bc1dd0d6e0afe15f82c306be0404699c247013a4f6a273c563016e4f6c4f781010d6a34cc27389e49a6727bc93b89e30fd227b2698c077037e052c156856314e61ad44a88a6924ee299c3f48a708edf274467c86d310a61cbca7b89da855b052c6808d33055a052c6988d37136a1dbc4dd4d37926e3362699c14b1a6634061c68d009a6734cc03b82ad037e34da69cc56314aa254435a8a5e9a6f0e9c2b18d3729fe20fc93c945f0e1a1b4c5484d378a9a297452a8d3589461ba2699c2ad029634c64268d290a9a0a1c4b04cd993b2217c66c4cb987820de2156c14b07160ab465c8d01016e4f6c0808d31138a26ec35a856309cf4efc273947a9a6302dc9ed8d3119c218cc49b8a0f28f628f2698c937141e21844ff4d2f8946270a696c329085d34ae41f927928be270a156c14b00ee0e2c65c82ad1a031d6c65642ad816e4f6c0df82ad19c218cc68084a3152251ec55e4d018a9a158c3748a930eca3402156c1bf055a34a62a685610fad32e605b93db109a08c693b892b181608c406f80e89943158c65c870898170e3405b87612d464f6a193c327085d2b662b18781156916e6b4e9344844f2004940947d24ee2a0203bc0770296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ffc4009279250250ac39d871b111e03142bd8bdc911f052cb6087ff24f22004940888f0182015c2bc87c50af62c145af8967029622f45d3488faaee309a39dc0570296036c14283272d821ffc93c942b10024a042bc85e7018a03043e28b512cfe2bda2f3c0db15290c9e633832718461cec62c432798ce15e462c85e7164208c445642858a9e0a14193457b873a1d7c33f9320850b0a140a596c10ffe49e4534432780ae052c06d8ab70752319c2bc95770e2a308c99087fd0cbe2dea06dc54f0b32225c06d81bf0ac6052c02b89d5064e2a7461094890f162f74582888f257615ea193c0570296158c51392770f16258453a942b024a1b6442987990fe24a841938b7894eb2bdc1438b50944f052c0df8563156a522493b8a8e93ab308c62f948913a9223e2588a2681b7225c0a58057111e5b0414287ff100249e49408a6914ea15ecafb8b0501b62d7a53ac05724ee0b62534d4e506aa2b62447c88f1845275693b8bf8912f27540df814b14d2225c5d38a81075e23dc36892d115ce0c641c39407177d29a602b8c2317822adc4b0947d18b2150c5bd4a2796be517c60f49d580ae052c4ea96c10ffe49e440092810ac653941aa8781192927562b1852717810f1e1c483c6846b08d40144985824a4be23c5c393016e1dbc4c2819f28d204442998b6d12c51186230878a935315e44c641b1894606c22dac0d90d62130c4a685330a7a050c2e085b48edf02dc1c9960524de067c261853902220b74ac8414b8296015c0e183b70af21dba4c0c6e72cee04624b3d0fb0a363672496c29516152406299892c915b0ebc05b946927b61c9e29992d12c0e05f40dc44b181b22322118c3ab1201052e02b8231029606fc45684b10e4d258e0db8863aab2038a258c5630af2258c4c080d91192153443184a30fa212c2431c9672576218a4c0c98113272d84b1888629303160c3e88ad2912f1b4444b48c9876606ec0da85331191258e1c980b728d21c640cf851b0a6614e44d49605022223045b6896301c65644aac472780ae08c40df814b115a06fc3688a9f0e4e124c55048ad9546153445680d90d62253461585331192128c3748be2915b158c5b28c2b0b0715343eb414b84620e340df80570af2052c6a09377063225842c189810dc6055428d8d390da20e1c8029407115926064b081bf24ee1b446a088971a7d258606c86b1129a14cc464892da6461f3eaac80ea8b0735040df8a610fa22afa0a5c1bf0b06052c47b87cf1259255625186d9092524b61d792d1063223dc2af854d0da224b4428885310ae4a0439787eb29fe53dc2be84a3164d24b6a1595f715a21f445a947cf875e4b4418c92770da2225c3e795f710a2214c940872f29fe53dc57547cf96861f44567414b8f9e052a456c1251525052e2af854d037e052c42b87eb0afa128c4289281199a522455e414ba856052a3e7c3ab25a20c6493b81bf0f9e214442992810e5e51f436894f715091f3e36895f7112e299a2c1c92d11ee1f3c2a685630b06214442b92810fd622b4498c4a30af922b6a7f8b288b074efc2c147cf871a15e493b969d0a3622b442892810f9d22b636088ad11d61f444439108925b29d46948abe8ea30364b1f894c84272534109875106d20c149bb48c98986050c2db929101c600f40d04863a9fe2c1a183c08301cd08c602b857904621dbc18380d90d622534299932325ae03d42db85b980ca03aa183c3ad25a235042a6856310c615fc3ff8801100649e4940872f0a9a50ac142830729fe2952183c319071a49dc36886f7000a183418385b890c7158c4988801250235044648d4110c508c62bc805704621dbe38c898c8463015c11888f7125a153402b89550dc61dba4aac54d0abe15fc40092810ffe49e447b80570af249dc28d86c1212253fcafb86b515b524b62b189310ffe200493c928129fe22b247bc3af016e51a49ed8533282a06e4068800710ef00f40764231846215342b1857f10024a043ff9279050a0b6493b95f7193908c62b1854d046224c4400928110ee2326371800529fe236a43bc8012502218e93b87cfa9fe51f457642318ac615fc3ff82310dc6001446788b310c508c605b823127b50b6637182d8850b0ea4142476f8ac621e42bf87ff24f20b642c1cb5728be30020a5d5f714d101de1d2828480af015c0a58227143655dc0a5822700ae286c03b81c1003a270202bc599044e052c03b8057037e007454e457b870e5154610405780ee0074113814b153a089c0a580572a6a2f7202bc0770aca089c0a5857900ae1ffc46a8c20844f01dc6058077003a052c03b857b044e0eb44e0838d1a824b444eb8319070e28d4a2a86b50f5e20fc4228a0d24f21cbc93b92890df25a744fe86c11466123430981dd221243bc5138439044a384a2bdc077003a160c0df8077044e15ec0a58d4114b621dc3e78ab48b07052c03b85830ac635044eb83870f0228d22c1c077003a089c33c8077029609846a088c90a9e160c321876e919301dc6a082270cf2052c13092770ede153c2b186430afe2a04415c8f71001190e1d4932109224d0a2c1c879151d16061c387ae844f01dc00e80770296089c4e085651a82275c1c38a3519764caa113c14b0b0606fc2a785630b02089c2be458380ee19e40a582611a821dbc2c188010c864a042a7858103a62bdcb138bf68c87) (ReplayFast.packedGroup 6 0x179e42f94e488c3286ca3989d3070e19042308a21111e26f4a1089e7074e179a230c5550ab2033450f8a190d6a51541f08845108e1f9c3e98460911f0ea450d8a210bcf51cc4e9838729ca214494085e68e931554a7f92d5139d0afe0fa82bf28e60a4c4eb42bf83ea51cc0fa824b0e920afa3ecc54329fd1d26a10875d0fb227342b694ff107e49e4a7094270e9227523ecd4210eba517c42892810702179a3aec70913d90afe2ac83810bce20fc42288470fce1f4c3ae80cd011e0a4c4ec89db0d6a0f8415f8b9709b91d7693c839d29ca1d4614989dc8e9f1b4c5094709851227622f3c55529fe223c38144e7a8be1d3ca704471ac0653fa230c4dd09ae040429784df109d0ee6228865d193d0c9e0cb856b09821182176c6b525450afe2a88451094211c2109c65f08a2129427341f5864e07d447b832703ea277c51c82bf13e600745258c710da253fc41f92790bce1c2432d8212857f0c9c0fa8a4113be28e415f8a1510be509a15fc84d24ee292c50286b72c625402156c2ed18b907d64e4832704960afc51c8555055a0ee450a83291392531442a878710a61e6436983a903ea10bc4af81ab06be1f6413643b99a8227ca156c9c924ee281496a883f24f24a245208665055a27ca15fca39064e277c1c38641144e281435b9501108a211c3c88785066a077415f43279472288c125875d064e0ee44b88a23141e27cc11783b50ea1283e50788512502557c52349718aaa213452594e510a24a043af92d50c66281466f90fb12e10c9e51189c9148e0c9c62b8a14864f288c3ae8327117625c614689f28fb31994520475d94460a4c4ef453183e60a020cec537033a0dd4069875c89bf027423a429b8aee0a6a193c32710fe137a273c0c70fb1137e527828f13e50c9e27384df1446293c51c9469064e14cc41f86b124f227241cd897089cf288c527829113e5137e5118a4f052e277a125c24b28e6137c12584e709b214c438985590b2215cc371800513aa0a1c4fac6d113b9275636889f08a631c4c9ee44df849651cc125853113aa50844e0857114360e7426f8a0d146a557c95383d7107d27564ea89d3284226f42b883a929fe20fc2ac927d24f255044bc94e5284a030c5108a0901d203ac06681f91a612756149839d13b6263619d92a6930f0e44ac581110b6e069238ec4c1130d14c62988a1b13ae0a244f54531849626342aa853113ce27341c08641073a1c1441f884b24f21eb4a72970f0e3a1d2642689e48a6327544e9838113a61d244ee884d0eb614c44e88875139e09a43d2474999a61d244e787bb13a1275614494ff107e49e4a2f8a1c931b26344f38293139926364c689d3136a55fcaaf89da931b0a244de8967a9fe22cc41f424b93aa092c6a089d5049623dc4c6424b93aa28e44ef89f50496281493b8a1514ea272400e896694eb0e1c1d682ef85de53fa125c24b13a929a600e89608497277c159838d0d6e5a74360824a93eb27d44f94a27a4ee285442f94c493eb0a1c4ef478b8eb61e2a4eaca3909ce288c4ea8a27070227d41ed865b148215b4b0f92ac93eb288c4e4839b117627d2513c9d51446277c1bf94ff107e212c3d6970f142a12c44e483d712f5216642c94e093ab288c4f9839913a9283ea2f8a40931b26344f949f59446570c9538a4693ab288c523961f254d26364e48023148125c695f8a4092cf1d2452548d98046287245ec6852131225e98382e52d751fee1a988f906a11d6630092f705011d3622685fb088d1b1e19a86c68c6b283c1928a1c8af745dc75d84692329139e2bd84e70e2915ee2738a39149e18e42bd87fd13e6197c31a44e7a8e6139c4eb82951475139e2bd94730caa139c4f08b010c8220fc93e92790b7a272cb2a94c52af6046c50b86c90e9a2924360875889cf51cc32a85bd0ff6225ca7f883f24f20a2c27389b6912f18e42aa89b5139a4a2c42892810dfe223e35a89da8ff718e41c693772632342c30890972b5640b41038219210241046fc868521b6428231ad0a70c6a42aa2bdc8970af6288c50d947313a653fc41f927928e6274c3fd89bd28420a2c4f3457b912e15ec51c9473052e275a2bdc381073a563414b883f10960a4493c87ad2cb60ef418c88bd111e15ec00e85e68af70e7414b83812b1a20fc14892792cb6212c3d683bd0632223c46c947313a215ec4da48d9939215ec50a488f917a223c99989c928e626d245ec9f328e6273244bca3b144a293c44b80c5070251cc4f08b012b96272c144942113e9225e1c0839d28e62784580883f10961eb414483bd13ea0c64a1093331395223e4f6942101b20ac44ef473ba666270a2f3c71d2856179c50a471d949650844f845e7a84227922bdc5550702572c6934327949e335c51142858dae332206dc5790e3a2632060c56301b6052c02b8285038606fc1938c230a9e2a740608bdd2856049436c88530fe24a8461040c1984e158c6108971118e15f45d387ff0b6a49e40608b5e864f052c06d856300ae0c9c2f3873b111e153c2b188ad0af650ac5fa8af709562362447cbf9115a0e8c62c8b21257e4aec3e2473b98ce2ff4a1581250db2214c3f892a118c515ee2a7885110ae4a043f587c50afa12ac58e4327850a06fc0a580db0ac6015c55b8a95151e50ac09286d910a61fc49508ab4850b153c142814b01b6015c2bc83272d82)) (q (ReplayFast.packedGroup 6 0x359a03fc25d00fe160ea4f84aa8967153c3e284b3291912ae95a836d068e0e24a52407f84ba012c03f84ab038220dc5398a6f1a0a29c2255c3912aba527c5af8ad30fa22d8203fd57700960974a4f807e89271f94193425d84ba278c06092d904ba278c0258a67037e2cf41cd85a684bb012c12e829b136e15e496c927700ae27944f889d50a360554371812920090976025825c80ff29ac2b2807e84bb17ac02b825d018227c44db89eb03820e6c05ec54d19f101fe5b196a70f01012e05e804b00fe06dc59e8b4309262d2c2a784ab07161ddc65f8b3b1a6a2d02255c04b00fe06dc5a18acf0fa207845a04493817a012c03f81b7167a56045a386d1168612ac2498b4484bb279c0a58b5e80ff012c03f825d13c60a6e96c80c084bb49dc2f580c113d6153c4f68d3513c901fe02580bd167a1f8c4f3404b80960a6c03f87cd04ba026cac087490cca160c14589348b07158c2c18bc48faf2bc4a7f8bc48e932f341458ae885371f3403f856304ba03044fe896b19fe27fa12ed2d900971f3405e8749009501fe14d87d7075e4b441c68ca100fe03ac12e80ec8faf0a6c3e680bd0e93158c0f08ba70b062ea214dc04b0f9a0a6c3a48cbf018227f42a789ff11361f5a3a4c38b19590a6e02587cd25b2340406089fd14060e9c3a4404b8f9a02f44fc80c124e21f3405e89f90182012c5d695f710a24a04aae837b28aa2eaa025c7cd017a27e40608ba928be214494093ab0a9e1c14319955d167e5c2432c836500960a6a650c181030e26b25e4c54f19f12ef64708cc11c411f360db87cc9467199467849b19a5a2f82486c6d11219246e68e8bdc8f9b02f44d892d90182153c96c875b11ee1f34519891b147d26c63f185eb14361e2c4e987d114391f8e2f580c086bb0cac7674227844e156c991835d03491f36a2f88570fd615842be84a31a751666a158a0889cf2f7c4268c2a817b139c05e87e3168215342cc856307a22d1c5a187cd19511f8e0f08599817a139c2cc89e28daf0c9436b40bd89ce02f43f181e107a21994144809b126b2bb457386d10a9a32823f1c1e1177a0f441cc8bc90bce026c57440bd89ce02f406087e313f902f61cc83b70af21c6459f8101017a55dc0e18a03090e280205ec3b7109a21d41a689b10386342204dd49d28d202f4086853701351f8e4ff87e328be030c428928129fe343c4e748c381761934b6988c289cf139c0db85eb00ae03044f889eb13de32a449a88569a170a245944635876e0cf431a4cfb8dc61d3c0024ca189463282273c1b709cd04e61d982a5068604e23a7c6d11209139e67d84e70182015c1db85790e321dbc371851b0e9e493a67dd27109cf17ac06080571136139c42892812d55226e2af889a836f4a5433780b1014e06da36bc6d72d5933e6b6096730ffd21ee36c942b27f621ea65fc0bb0c9a32fc46142b58706040415a8d32999b02fc59f955d021a0d9cb108ccc8deb02e407444f18d6e1bd441888330fda4a042784cef871a5a7245cc085030e22e266fc5a1281133660999676999b00a465dc0d3015d21961d988649963154c230420b8416384c8898215217d327e1b380fe993b0044006815a992b38d4828816b1ee9082e64a820b043e389a64ad15f041239e2635c06b262e554a605d6f31cc1261653181dd150d003e007953e9297021c0418028927f175497a86568e7f5a348d7430d92964fecb224205840a0c3223fc47f0e670a641468b9288ff2d9c1478c3a855b0204289893e84270ea4109426d8e66244a0dbc36b0a6a14cc0dc81b706da03545b6847f01fd08ae1d4822b0cca031c39f82ad04d9252e2b4898492230ea4368891085ff034c4a5427184e20bfa5facbf502e2059c6f04bf59c6e05947eb491992321c32441c65f2cf50d5e1ab92a8872f0e5c0de8882972f022407240158d92005256cc33d124d2afe1bc8271062d0fa61f48316952b52fc99396a4827704ec3134a8b8da25144afb4a7584020c5a521c613122525161a1894494770eec8d5409b816e2db44608137013528e61178cb0944f044c0d049e1816e16ec07649cd827a063a4e5c4c1289259124b8c0c3077110be36b8329025252fc96d842e92bf02040144945854a596248dc9ed139a27621cac5690da24a8496e9454857f0ea4243424b8d6e0e1412741f5857e07d412587130f960afc0fa85bd057e092c0fa871307960c641ca8a3713821b4458b88530e5e53dc51a439583ea51cc0fa82bf04961c4c9738395285a1364080895f12350e561ca89c70bce26d248dc9f1050e2772125c2bf03ea092c51d8a49148651cc35a89e1160220fc42292790f22509c50b9277140e50cc4be424b857e07d42de81f504962704519897128e6275a125c1f512360afc12594730c7219542aa89cb0ab250b406690b7011e12bc4a249cb938a28f44e589da923707d4a39891a8e9f1b443a74a0fa85649ecb52491b857e07d42de891a939b0e9c2f3491b857e07d448d8a3b13ae27045198971a50e2144940838712e1246ea1681010caa246a4e5c65d1ad1246e48d8a4d12be272a48dc5550c7227344ee891b1ad2271a4e6c5550ad21b444af802f136a270c4e292c3070e114432e8da908c125c6a2a8a3492bf15541d48b170bce21444ed87e505d91d26b34874892bb0ea42f344618982257215fc2bf08c207d2447d2f70a19) (q (ReplayFast.packedGroup 6 0x7042b283d70b022f743e88bde87af51fc57940e38cde029c0588945022a0e44a52836d114e035c04080e3031d0f1e65d8b3d01ae02aca748028874b00540df81a9056615e4255814b074a0ea496c80570a362cec0aa86e30da2401409489d10bce28321d2c3ad06820e941e343d5825221ea00ac2b3002a04fc2af854f0afe1ffc93c95f700fd0b1e3ff880124f24a04a7f8a8f28562ada00ac015058e0f542b1829307ba297a1eac015058e01dc31e88ca802b01dc4a292950a92159400a839b080a0f5c24a96c110024a0414983d4892b263460343d7873601dc94a85490aca197c2028077252a15242bf880110124a043d68d1707ad101603b810f063225b200ac077128a4a542a48115167e18f42b28015092a15fc3ff880124fa4a0420244958f9a01da00ac56500ee4a542a4857f10024a0408a8b3f0c7a0054a7f8a66880b563c48d43d7aabe2cba1ead55f15f50a9e1cd837f0aca15fc46682a707ae1ffa153c37f0aca241c2bf401580ee153c1d482a7002a55a21d2d6530e310d66a0c850927dd0b668bc84eb2325038eb1f836901c508d64a6813702621fd406c83b5010a08d2071d63f074a038a163c1b700ed02be40d92e30e4901de05782b300ee15e416382d8834f0ec411781a6858f0f54aec41d3818202bc1c782b300ee08bca3c83590af20acc03b80af01821c54a4d838f045e02ec12d863304aa00b447c81d30ff60b1c2908339233d074e2b2854f03a61cb45f043598af2030438a82b300ee0d64057949b071e08bc05d8255005a23e46a14307880a580c4dd40f380ae226c51b89dd0a1628fa06dc057146e1f444ee40af81b602bc06082b300ee09841ac867900ae03ca163ccbb102a02e41ba80d7060d073e372883c81e7153c3c38563032e15fc40083a925024c84ab482c7268617b44fa838700ba1c0c0e786370b861a843f088b11046199c24a862301e613a4a2a84c6815f12742a78359056601dc3c385650afe1ffc93e92792caa5504abd811b01861b2440a80af06ea32a42a788791422234c4e8449d99324b641598077075254d42a788f32aee0b1c9a195691002046c06186c92502127440a80af022200a46548af317c21ad448f4ca9876207e44c74ca183f6263a465ca5711962a8264cd2d90a9e158c2bf880125020d64abb8c8f94ae0e1ca2a8aa0880b2704a7f89b481b717ac02b80db24ee0b662f580c100ae0b643718405142514263038508979302ac241466d8b0a19b2396c6b50e592eae64c8d8296bf18e466d4b4388fa03a25a0c42323e91cb62a7872d2695291629a94c29353497c90184eb2019124e671960c86b30d6427184931351243e7b3816f1c01124e249857924ee1c62249c35905b3138c16c4235846a58f2231cff509d647a21d2c3732c5d0e7e1cf867f0d0648da1cfd23f0d1248e21acc39f121e0d621cfc3590712089a1acc5eb00ae0304abb8a20829704fc12e804b029601da0efc375033d052e0a581df09260e940cb84e30af2146c2af92d90a9e49dc0aa86e3073e28445068b170d6a1c741ac846328dd124e2af89c50a9e0e9ca7284c1090e1ad4428885702021f9494087eb2646135c9a5932b0ab6119c4e0439f82525b320efc5eb0a9e077c0e08a1b0537287c58b86b506b22144249885683bf26f416989c48297030496c81c3037e17ac0a58a9c80ef01dc93b81df027e0974025839f191e0a6a1cfc9bb073e2f2232fc129058d0a6e2af886683bf0a6c03bc25d027e01dc32f804b148a0e642a781de948b0e6467c854b1389197e12e8077009626f409f83a5143e152c67c4077827e0974025828d0cbe153c03b465f818249c452b83870abe1e04550413f827e197c5a0949f24ee0e2496c80b70182067c5098a4519c218cca3d4b41895649dc59dd2d90182277450985811489243e96c9277121e030443c8a1294ab29543d78a5e8cbf04fc59d865e967b03ac074808101552cee1a3810f821e045433780a7016216dc2948081031d29c652e8a910b022af2537c08512bd278e00981928cbf197c09f4787936a232c4e2465fa5b2015a0d8c6650cbe2b0a09fc13f0bd60974025878713c629bc53881c10a9a06c4a4f8d0a94e3527c1448a6094df15340a589c7038206c451f49e38bd604fc3c38803293e2c2c3e88c2a8f9b527c3e68b0a9007052c5104787827e17ac0258ab7184615940e083810f02317a0b9c0c1146d04fe3c3817304ba17ac02b811503820e942b2810f0702153c33785b7119a020409f8319031d05ce3c385650bd6012c4f18057072204540cf8a67016e0e4402b8115033e153c08781730b6e144c040813f011e063c2568319299615f458488030c261ad49ef4a678722015c08a819f0a9e043c61086b502e6527c2db8513160a020409f8c132de2063c42283190e5e184c37c49e38bd609743c3854f00ae527c1d285652686031c4f147878bd6012c02b8391022a067c05b8a508457065ca2f885110aa215c3c387710455278e61488d3160d27569b080ec92d703a4a4780ec926b0e940ef47e3818228823e6c3870f0230c212ec07f0096299c3e681c1167a4b645a0825d2dae548459d86e909462d0a3e6c07f0a9e012c53387e30f9a09741c5877716760e8405b85bb01c6030c9a147e380fe55dc59e47cd80fe2b3c0258a670aca234c5a24749811203b22d3c6850d16) (ReplayFast.packedGroup 6 0x251209cc7f50271052e2a781f4818309745a440a582ba074a051c2b3029501fe0ae80c08007029400180a2801701fc12b801515d6002ca90886115f5095e0058327058e15942a5807f04ae4b64a9083610d721fbc57b89431276092c2568afd04da023a1b0c00b064e01fc16380152a424b642a58ae715c20f543748aed095a09b4572432780fe002c96c832706c22c943f48b2c86c3002c96c8327071a01fc2bc86b90fde1c54941847315ed0c9e00592d9071a01fc00a8af108e62b9a163c07f04ae002c00a8a53070a548452a42ad83622592123c247048a3aba123cc7f220904fe4f18194821303ac00980ec80ff01fc005825702124b64a90854f027e1594123826d28fa21243f5857f0afa023c256947d108a1cbc2638335148509b6044851311da03b404880b10a52064443882ad08160fe430b844a848f04fc00592d9002a548411f883f24f255ec9df8c970fa22e6a11fc38729fe51545df413f8016548496c8257002a04fc1eb85c0836f1c8ca2a410980fe002c12b80150af24b641c6887f0caa1c549418cef021215940db85790e2a08fc04485131a3e104211fc5790e2a187c0ee90352a9e445a0dbc5790e2a195412b8015057249148538513011e0e1c2598bd30f5e2e8a084c5790e2a04242e0864113310426544864b150102fe631826d188501fe005801500fe153412385652a4204243e894cb12ba23ac0db8197017e08fc60041098aca153422f94ff299620fc422884924f21f9c08483dd173d042608483a4848f002c03f854d08be095ca9082c70a1229c209fca850b0229ea084c6b5064d02fea7f883f1dea14aa03fc00b04ae005496c813f0cf2548405f85c100fe21845fc407f8a9e042403f413f80164b6400a85790caa04fc1238bc118be319c46286bb0d824dfa123c00b25b200541238361052a318a1b0c00b0af20e3496c87150ffa4a0c24e42478aca4b642a78bc5177e1f14259883f108a2ecc3f687e701120bb4a5f810117324f6c1a289cc827f002c96c8257052a2aea084c1970982157c35c83a9162e1b44a6d885110a6215c08487e50fe21fac26b949909da4cac09386970b2d02fe5cc8a81177e0f545e0400b880a00540058ae3161202fc58287e9160d002e005840504ae00542a7813f0d82265c84883830a26091c2b28360848f091c54d43838016101409f854f04ae18dc1b0c8df0afd04fe0058405017e095c00a8a9d174e30842b283830f01002e20280bf04ae00542bc800b0c8204fc1b089970d82144c044863d2482493422b8695021a23b4076844b00de16da1b0c08f048f53fc42387d310921fac320846f095a532c2b28aa0827f005412b84050a9e002ca7f883f108a1f9c31b94cb0fa2211c3c28997048e04fca7f88450fce21241938c2a847f14bc0cb94ff108e1f4c4228791107e19041c383a1063e0a7ca6495090e6e134c11f8474848f18dc32083870a9e29f45518aa10c461304234893306c20774123400b880a02fc12b8015174e51f435b88450f22197c047800b1846115c080897c88af144c0448195032205041a5400b8112005405f840504ae2a7432f8ba7070e30842a785650d8a51f4422872f0fce20fc3f686b7032e253c230885b09820404084810309ae307c22b848b09de046c093818f00160c643d895510df1197e5d38821183d09b635c83350c2609b44be463d8caa1c7c32086c1132e499231bc55f0aca2a8a311ca7d15461aec8b145ed87060774a844405880a0a4c05f80150bda188c2a689a08c4700541c081c10aca1e0457545ed98962b9a285c54b0a1510161498257017e296c2028a5e8a5724bca7f446f895a15341f089590a5611ba2e1c563155517064308a8e8a170e6c0e0850a8b4f153c2d345b595d251d459344e18ac220fa072c6bb28ea4d5427040bfaaba0da459f810d017e02e42ad825701ca35143a480ed0102533406f40e5a862257c0724561a4fa49e4490450b8aca32da284c561126113a614f831b2715128e25186c487bb0f745e0407f80fe2fda09fc13f1611131e4308bf6893b51d441f9279285657dc5a842858a76327a12bc3d103c212540258257050a12ac24e8b2e850b2e245c08b792dae0a1212bc49507a2158c0f084c709d2095c3b282871651095e12b804a89d3131c24a804b0d720cd454544c7892a012c0f083d1098e2e0c3f48b7a898f125402584ab8da20cd4664449d916a217c62f44958d62253406c85330a7a04dc09885b70b82289c01443a5a8562e72142c55f0946256ca658ada84af2dec62c945f197a21420dbc861180d01fe18f8284802b00542a5854d00fe17ac0608a3480ff573400ac1b7049e01fc00a85eb01820e944de89b504ae27021d2c2b3036e052c2f580570d62253406c8533072216d43e781a2836f06dc1d244059a0a29721d2c3a5128a20dc03f8387080a2a3c3d78ab4880b01fc1ebc7d114e10e964a2824f00fe295c1c08a54849f0acc255814b14d2093a183c8fd2855093e255807f24ee4b6402b8b3b01820c1a09fc7d11851038e41a96f080ff00541d285eb038206fc03f89d31436287c02b838710061ad4127407f802a0e942f581c10aca0acc4a283a901c601fc09f86d10e1a214442992810f32246c1ea81291361038e1d28015128a17ac0e0856501c60c641eb8b0918422f841eec85f28490f5e4a280150bd6)))) (q (q (ReplayFast.packedGroup 6 0x30b4005c0bd002a002c011804b038607042f5807f055a015c4dc407f802a01fc0798023002a49c402583b70386002c14980da80ff01fc05181bf002a008c938800b0096070c4f7828913b506fe00580230096070ca3a86bb107e211493c879128be1272051c015004649c4005804b03861d7203fc023002a49c4005804b038607041db80db051226da025c4750096028c0df80f300fd06fe005804b0146007405e8a208147008c00a85eb24e22cfc08080a3037e29f452b8aa128ea1aec0b9c8450f221342051c0230016005459f81012aba0dec1b2836724e217ac4fc89bd01b61bd40618a1f28ea1aec41f884524fa49e43c881dd0bda0f54504831926b9012e23a80a3009605cc05e824f063a089c5a6884d16c9093e05e8c31109a21845f04227a8ea0c7441f927928be139a0b9c0a30096002c12e89e68147002c051802302e60ad44fc41738016089c0b9800b004651d441f927928be28740df8a9e844f008c4f381bf14d505ce0118a1f037e2a82052ca33091501de1b281b880bb1464418883324f21e3ca7d870c80af00745014023aaee11d42638057014a153c03f80b9004612cc57193ab00ba18cc0798a7d1752190c1534057801611d403b824f08ea002c2b1854f00ae0df41ce8cb680af24ec50f402380ae0e9c02b815d04d6008c02581730955015e1358023017a002c4f8822704d602f400589e713e2015c011804b109a2cfc4f789e502020c6c1b0448b96d219745b0426b84d60e9c24544a7a6161a62245c26b0046012c245856310cd122e3ff880924f21eb4a2f89531a8d0e9e96c807e84d711d4011804b00160054938825d0e12517c1448851197a276a12eca1d28be214465e8a1e844f5604113402380460e9c2b1800b136e097423a8a6b04d61eac3f588d514e50e9e24580230016028c2a783a7094e4c843328a82894f11d42b188a1157a2a843328cf48917002c01180a3001626e44e28d2b28e9008e011848b0a9e0ea42b2847504ba002c25384aa8917008c00589ef04ba002c23a84d313cd008e00580a3095a153c0118475091624d45d444ad8046002c051847511b255fc25644d386fa142a263c54f0ac6149a259d27100fd12b6a3e89fe895709744f388a116c5128e07c8118893b02f400a89f1167e213408087bd13c9122e41588f288eb4b6400a44738bfa0c4a1eec06502a506869d2936303410f5e41c93b887ab1aec16187930f221f5442284dd11460f7c319970886bf0d9cb77432d8b3e44020a5c52f093102f605e84ab02960ad4052801525b20cb4b128a7c865b02f4255814b056a02941ce8cf90a96589454242b5802a06fc0e192d90bd629f20a5c0150956052a153cecb11b90a6e19b8a8a82e70054aae837b065e153c2e140bd802a4b64005817300ee02f4127d57713f105ce00a84ab25b2005400581730bd626e40e089f882e700540a5c04b01e7036437a40e381721bd403180ec817b138c00585790e3202f206dc9b50382274a05ec2b30af21b0428d849c802b002c03f814b017a015c00a80db1406028c44c824e81b702f4005805700fe05cc0a592d510c20e1435b8845108e284c3c8878507564b4418c80db13e235044ee864112fa0774383835f0569036e06d800b00ae01fc0714015817a036c03f800b01e6350400a829b054d03ce06d807f0016028c07982a78296092c4fe40f381e6002c05180db00fe0a6e14d895d139d0a6e005807f0296092c06d40f38016028c03f814b017a036c05b93db0202092c15f8a0081c705cc49b8a3e817b0a6c00583d500ee015c03f80bd08e627f205ec00b07aa01dc06d807f01e602f41eb8a06817b03cc005807f029602f41ea80db0aca0df407183dd065a0f5c58082a7107d0f76aea83d7142d0cb61be80db251a1e94196864881e7002c03f814b017a0f5403b80db00ae03cc50195d5070227dc23a848b1272273a079c00b00fe052c05e83d5094603cc06d800b00ae01fc45d8895142618cc1ee44a387aa334a245d3330632170a23ac0bd07aa2254319805c88e7334c51b42a7abaa170c15388e4817b036c00583d500ae01fc434800b07aa036c03f80bd1a4227aa05ec0db075202f41eac0db03820a6e06d800b00fe286c2a6829b07a9038e02b807f149a222c0b940db801601fc23980db138a12cc00584a301b7235c18c800b00fe015c47b848b055a038c06d8a3e81c701fc0a584750da21adc0714473801601fc23989c5095a12ce005807f00ae271c4e084b3137200540d389c312aa26ea259c00b00fe27043f489c2895b002c251c07f1a3111ce00584a30d6203644a6853302362324a34801508e6015c03f8a01140621ec4fb44a38016028c03f82ad00ae15e428d87190d82127635b924c8917002c02b896088eb015c03f889b0296275c25189d888e7002c03f805708e628dc50d84e9141911ce005807f00ae11cca7f883f24f211d42cc83d488eb002c03f8057052611ce4ee89d309d22742156c0a3009626e20d8c1b1055a29e2237c5611889115e4b8862688230dacaa9440b8d1a427a202c6b512450f761c081c111fd002e4f0800a87af0e042a785650b4e1d0497640e58aa60392183c6d9060d0f5602b87e2874b268c7af4383866e244a176c55305d90d862a994c8864f51cc118417380ae05ca113c38d044d0b1e2b4949884af125425841d3a93e) (q (ReplayFast.packedGroup 6 0x15b432e84a50746052c2a8815d0352596c14b83b910aa030c39886270932016c44e89cb033234340e38f69019122763349421015a2b7222bc65d094a0e8c0a59421113a115c5b2489d88a215b42a88d891395052ea108b8128422274a338b550746052c5c485110c4e131c06183b916f1227644e942116dd2276a3394210aea19e447a851516f22d542c983a30e2e561406183b9170113c62b486d109e10d5e36983a30d6a0d74a038357106104fe070813e835f048c58b93fb058d052e368814a82ef15c41d48177035d219e35b86b515d50d860808360904f167cb20466da60a19b2393c6390c76296a2dec9af157516a609181251531001e6808006849b1ffc18e80c0847300f401d93da834b0b440d0417d97ea414a0a4cc95029237e40b68dca829305bc0b88f60800f001c0a481a5283e26b406a887102f906960a480a701620dac0be8901282905f645680d911ae03542de851b02f905261d7838d033e1c9c0d24007875e0e34003819f034a14cc3bd9415037221dc0f640078986095c1d780b10b6e02dc0538149000e0aac11c85b10b521b7c53a417d875e4b642de838d00961b8c90c817d016216dc0538007049a08e4972802f0b4216a492383f925fe4bbc8ea915923fa119c20d848d10cd05f60cf81a502fa209a1bcc51b11162272003c3af071a2354a0a81b901f6001c1bc8539264523561d7838d0a6614fc3bc932291a70eec43688bb128a233638c86c1111642ba465c15d10d923163f795090a9522e611d8bc8916b17442eb869e91634f3c9dc42d785ae3234342868d24a11f1e3e386989147060445c420181020802450c6b70df9227e05d864d09050ade22082b68daf10a444f46b187621b746504563971a245406240598dae2f5c3588059151216f42b146d797a60164544884d11421b5c35885bd0d8221d41a686b5235d22863588059151216f438b46d797a622845d886b100b22a24a338ba307a21b5c5eb48a180b22a242de86b08017002caf948838016220a399c00b0e6511fe005847e83eb002c0fa425f8016097a1f5c00b07d5227e005953c9137002cb48488b80165a3243dc00b2b6921e6005961a90db002cb0f486980163c2a433c00b1f5d21860058c0c90bf002c49e483580162722415c00b13bd208e0058ade9043002c53b4809801627ca25bc00b096d200e00589b29003002c62d44bd801612f225dc00b09751ffe0058b588ff7002c5d047f780162fea3f7c00b17e11fb60058be48fd7002c62747e9801631823f2c00b15891f8e0058a468fc3002c60447d7801630ca3e8c00b17151f360058b348f8b002c62947bd80162b223d7c00b18c91eae0058c368f27002c63d41c78016071a0e4c00b03911e1e0058aae8f0b002c55c478180162a5a3b2c00b150d1d760058aa48e83002c566473f8016288a39ac00b18491cb60058c1a8e4b002c61d4723801624a2388c00b15dd1c260058bc28dfb002c50246fb80162f42374c00b17a91b160058bae8d63002c5ec46af8016292a34bc00b1429199e0058a4e8cbf002c517464b80162bfa324c00b14c5190e0058b2a8c7b002c591463780162c32311c00b167117b60058b30896b002c25a45c3801631d22e0c00b18d9169e0058c028b33002c5be459780162e3a2c7c00b172516060058b848aff002c5b3457d801631a22bcc00b18f1159e0058c108acb002c520456180162b022afc00b1795153e0058c488a9b002c620454b80162ee2127c00b16e506de0058b1880b3002c02c8bd90ab251a40db8bb125b2152c32a82b90d82428a0dbc3a9036e281c02c897517a506de1d481b717ae002c5ec855928d22bc42f38bc5167e040412741b780162f642ac85730a2215342c7405980162f642ac854f15e2157c503856117ae15cc288858f0e2e2f4c02c8387036d15862af8a070a9a15842b1cbb105a62f4a2b0c55f140e2f341c687fd25062d2c48a8ba28abf06f45d883a925b22f142a78af10fae20fc2f3927917ae0164abd454f801651cc5ec405980161b245ec8573263250b41c680430da62e8c1d5854f0a22143c49581190dce260402782ab0ef21e2418b80eb0996143413780588a9f002c4368bd88a9b002c5ec85590a9a2a2438b942d0f1a04045eb83a9049d15360058bd90ab22f4c64d866907a207845dd889f26122f5c5e68bc507c20ff425091b28a971ad45e9414b8cba0ff4254814a8a57003400c8cea8a53243c82c44ed8e2e50b438a414b8ace1c4442988550fe21cc40a584ec8a4f0b6c1bbc377050504b62e6812c8a331bec37e81d48a170d94773450980d21052122c9ab0486091475544ef8ab2562a273cb7728422aca269d5e3257e50ac5a944c78aae4df21e3c3b119b20f1a259c06f1dbd0a861508004895b109c04744ab8aae1cd224eca7f28bd122e0058aef28ea2cc223ac5712b250f5680181ab1e710e9e35b8cd086c733b435787f726e248f218dc1ab054d0ad660582b5242210a48e642b5885a5b82156c00b0d821cfa153c00b130909ae005833b066a2eba134c00b18360cc45dc425d87260b740548254849f121c5e94227847e2baa0e1c5150b25070614f831f06c625a20dfc6b9249a062c8d740f38ad6065c65840db8da20ea4a2640bda6aa0bb2051d6030e0501feb83863b0c722c7a02bc31f04d1012e0059610804718ec31c8b04802b) (ReplayFast.packedGroup 6 0x20be2108e6e901710b45a045818afe160441087ff0702200e2b783968fe719cc38d90aa8f530e9c0de89968f4310e4a1c479b836206f405246d5a332059c80046cd8a6a3c22232d4b1132908f6066941283a3119411e81d110dd16e67d281611ec515f62b896a08ac745bc8c684691d6d14de62f86d917ed130630f83eb213d0e964d183a51bea05847d044ad820631da232c23d08ca10a420d8e5488cb391421191b688c3040c62a4455a4c61a2492d445396da50ea217c537105d1016857923324ba12b48f343c58a6e50f21c4c9910f190d062ab965d01650c46090814a83830c440de81c106820e24a2183c50f262e44a398287166d0f1618881bd03820d041e280c502420e24a2184050ab2052c2bc4405a8d251642c782870c450d0639287cb18710c460e081bd017e0c443928c3909de30d408081bd0e4a51cc587855929fe21143f38725019a101460e431182ba06a438a9277062205549da85730ab250b498c938d019a004c9de80ea86230c440d481c10e2a49dc0628121285a0b541a089050dc631dc35a9018868351cc32a8559019a023cb67861f0682052c03f43419ff23f94213900886231c5493b80c502420c443d086212c7602fc1958fd128e658a432a83f91faa119c7e643118ab250b498c8987002616e20e0c0bf03821c540d7947312ba2cca0e0c1bd038230d41c483c52886158c63741c1817e15542b581bd032e070439284ef020230bc22886b5222107061c483c5288603140e0842f0b1d0706a1681010742121a05fc31115760ea405f8c67057e309c2be942d0202121c63140bf8682318c15f8c27017e0e240e081f508a62aec2b894892a3a2ff2229c57d18c60afc61381c103ea5c34426811b02962ff21a0c57d18c602fc15f8c27038207d41a08bfd0296046c090970d157502fe0e081f508a60afc613857d02365c3455d812318ce02fc02c4453857e309c02c857d038207d419b84f118ce02fea1681010ab251cc06680bf16490c4615f8007184d0afe2be82bf157650845bf947305122c9215fcc63038207d40de839d12e907062be81c1289601620e0c1c1057e040c63342bfaa5215f20e0cc270382560455d8c630aa65994a908bfc838315f461381c117fa519c55d8c67285a040415f8c628383319c14f831115760c7c0e0431192d21e6c3f994bf18c507062be898b2e1906fe28a93a082071ea40819473037e2b1c599942105122e320dfc801024e222402c4103900203ce0818127037e51cc1db838100b20cc40e086550d6e1b0418884c110b6154caaf80f30202211442787e70e5e135c37c93a505262c94232821b22310c461498b328383016435b955d167e4e841b383650d8204040c48515031605fc42d81c11c7231448c880c508460c449d69182837f049c02c81f5167e040442d8a48824f512c2f581f4820715ac0cb86670702040c94a88370a9215f42bc846108a2170a081c381076e1c7c401805906621adc2bc82ad0d82130442d96ad0aa6557c08180f3037e493436686d5108a2cfc0c287e70afa406c26b845508a6049c1f248018fe224741698ac68fe30edc38b88ab0f530b4c2bc478f873a2162398c33709e1145e08386b9065e06f41cd837d2cfa1e9c3d487670f1e1cbc161821f0705141614c82950c6d0f0e388882b0f9a329432541b5800e197433c871b036a220c339823524e20f0a0dac6790e3603641da80ad0cba007468a88c9036a141459f80b910c5141633c8504895f0ebc142c715187908d611a8284878712bc918428590460a4431b423585160a5c2bf40c990161fb2056c0c90cf202b428b8235010a060c0c4818d08fe0ebca0f83c303720a145b645178cf2145c39887f10ce51cc6056873111061fc606c80ea8e6302b433c871b0cba3a2439891e5085248c2398c0ad0cf21c6c076929f24c61a2c9184517815a560428b80c98cf202b40649581194e1c6c44183cb8ce64922064c679015a1cc438a96930796331c1f580c88e6319e432e80ad0e36026c0f0850590f6195491684af895212bc40040c98096187c92f40ad8a0a04eca3380070192508433c8a330ce602b430f86e3121a496209dc51102751b0e58986c31769197632e8730827704ec29a937c8e631cc412787f11a2a06da3f8c007052e1cb2398c00705221cb232ec0c9000e141414594731605141614880c889cf19a42ba855910e2044c5b68902815b139c33480ac89cf0324003860f05220a2c58144d38d1648ba24cd455165d115e36888ae86af011c07642c7ad661412064c0070191071ea398ad481930324a108b630192508414b947315b503260649421038e0b1c1ab884d08ae07d44f28557019a27a430783250da61bdc4189279101627b222bc1c7058e0d5c426942128e61d6c22b829715a1115e18e8297159d0d5ea109473052e2b72163c2d3038f071c2ba83b303722134a108b6516c2046c36882c727f64ae20e3c0c92842279c33c8b4d16c202941868b651016214c397895716ba0cac36988a482970cac1ab40c983c20324a1081a909ce052c1e88b7a82971974a10946716a2052cb2288530fe250d45b58515272d03263349467284203240038b4d052e02b456840c9a84219e433980c9038e0f445c141c7a84219e433980c9000e2d841d1946709a60666428928119ad03261d180c908ae25c4ac240c988a2))) (q (ReplayFast.packedGroup 6 0x98602c80c70cce098415f8725037a1d043ad87930af208c4a5e8566857f098402c80c70cce102c1b0426180b2098415f8361895e1d0215fc0c70cce08c4a9a856684c31c941188567018e199c66187a524f2509c2e140c7818e098402c8347293e1c94149862284c315e40638319057e09841b042bf857e163c063831904c21c941448622857f08c42b3829f057d0d8635d8553070a08c42b3829f0566031c18c92d9113621ec38342bf818e0c641188567057e1e4c9c582310ace046c094894d0e810afe43f8ca70e8208c42b3872518ae15e2130c2310ace02dc1c9819f06c215e2063d503018e1c6c3928673001612c2063c0c70f261c942b482310ace1b64a708851250228e4311826108e201642f582be818f08c42b380c70b1e329c3a0810f00b2531c130d4750af1031e13080c30c4e1d0406385c284c3098400582610ce6128c3a095810e4a1c6c258ca3b0fe5128ea3295030e4a1c6c51d440ba5b20702118c2310946102c39244a384621c9425186670e660a4c51c8622894708c43928741037a08c439288cb08161d041cd92a70af1102e42687f10f250f961b9939487731fb465287aa86f312c439f435b8eb21dfa18dc08f17e654d455842c38102228a160d6c3101620bc72942a7805e19fc269429da6064c1a138c27102ca05847ad42719f3a05ac7a5423f8246049454842278b465c8a03fc227075a08b4a10807f0d924b446a08319047e09c4abd92b9106109c635b88530e5e524a11fc22d285a04041d692d106324b646a0927709b2089ca10807f0d9202fc1c286b70aaa1c0c41f884524f21e44161957b028d089e93b83ad00fe4b649688d410632089c93b8271045a0164a10807f0d9255ec11f42278d92214442992810e5e53dc113427189b208b2067c519019d04fe28a8749011204fc075423fa5722a0a116c22d00fe1b2493b92d91a82001c11f8765054e19243c28561070a1adc2aa94ff0c8215b4383883f06b64b3211fc571075255ec428928104721adca2642398e2253fc384422d875a4b4a0bcc40b2111051e02c81dd14c9027e3b482070e8901fe04f87fd0e2620dc18c927725b213b4080807f00b202fc1c286b70aaa521a03fc83725b2350404f87fd0e260c640a3838502f257bc03f4179828e1adc1c2809f0ffa1c4c41b84ed02024b646a086550782508418c9277076200bc38086d1107e211493c85010f220b04161829d06b64f8c95f822d02f220c2116d3190162029c2ac92d91a8203ac6a2845d110e1b042b98dad2c6d05e641b834525b207d43898d410caa13b498c831924ee01e407081010d8205e40ba81ab1e7d051e04f8837028e20fc93c8d4128420c6493b822d14a60e1caf78a84845b350418c9277250e2ba4b288bc6828f027c96c8d41284249dc11683a9028e030c11f8ae7077216d20a3d277013e1ff441b8d4125b21c4c15c8655005e1b44a10822d09da04041a281f50ab20f040758079028e0a0440880cd047e2bb2116ca8129fe294a0a3c65b06324a24429850102f205d408d81ab07d2333c138411f8946151a08ec1e9274a00fc076409f8ffa507493b809f00b2350496c8cef0d6e226c43d86550d82446204fc837068a0c6493b81470236253411c8d4125b233bc0fa888b0d820c6c1c383790e461d9438486fb047e047408f86410aaa501c41f88451092359c36786cb24fa1f9caa0855f02be114433184dd07ca08b404f872086f307d40ee8f07206205940af8e1309a203843c88b5b2d110c6e44583190e22122c2f68385108a041ca4242fd84360b0a11cc8370236030c1f482fd03f625341a2927707623504677888b0d8208e435685270636030c290861701d610e421f85e10d220de40d582a70ac243bc24b911e86f3421483b825f21350c6e884831b212108e6360888b06f2146c0d582a72211051e41b834524ee095c27880c3028e08e444586c10a36400a11cc3451a8249dc677830505021a4c28d8754828f030c11c814f028e16dc0744239906e0d146a0927719de030c1d8885907d207ec17e888b0d823ef435685270432086c6f1900b0472185c04544f1906e49dc2788d4125b233bc445876a90b320dc1a292772a2a035c1f4476b90b60a9c62e876b25022164388968f0c79216642c81dd0e11216e3608fbc90b31904a80883f24fa31741538fb9127e3ef2278c34525b207d46a083c1063249dc42c87650c921e1435b84f12a021ef4422814f028e1e442db950d09a1216696c8c5d0ed64a0442ac88b09165bc4a7f85530fd120de1d892d090630a5452e476f842e086c8b647538ea6085c111910e8ea7468410d90ce8e7b1cf4815822320410fa61d883e88d0311a43a98fad0979126e2fd849a8cf705ac0b28f548c7f37440af8de688ab115433d867d0d02495a197d16922f2107c717432386460cbc3fd44b18d8a1f5c18e87ec87971adc2a542ad8da61fba126c719111653aa11ac809049a1f420dac37f0c7e0ef209bc719055904c60038131046a026ca4e9469016e14cc09b876f0eb65814088896303da230209bc679000e04c404d871b10da0ab41a6884d0a36002c1e54131853204c40038d150c6d04c600380d9003a25340da82970f5604c439f813709621fb209bc00708e2329439a85eb0d8904c6379813702621fb4238873501562e5a3a6c61b0e9a187a317c62f0909) (q (ReplayFast.packedGroup 6 0xee4362414d8ac63acc2338eb4828b11240e8808e82730f8404740db8ad6036a09ac3a31231017619b86d10ad20172098c3a306b9023e09892d9027204c42f58ba50d6e04d454d808f182a305c360947509c2421209ac13902621cb4aae836503c2131c63e8a19182e147408d814d029604d2098c1390262023c00381b718263054a39942116061f645ae4131828a04e460a8145026204e40db947316062d743ec8c12826304e40a28c13036e3054228942115360ea42b8819728e62c0c2ac8c170aa204c43c6871d183104c609c8c1328422a6c60b8551182a15c40cb81f5122230642b994ff02621ad441f824b24fa49e499984bf12f24f5c182888e828b06d40db947302ae2c6c0038ab11886051403f896716e905160da81b702ae001c2ac8145063628c20abc1b70ab21c4c97394590756055a0dbc1390e5a1534003808f0f0e076c12783ad1a8208b40db8135070e0bba0edc1390e5a001c3c3808f0a9a15540ed89e1016e14843f582c720be3a7c35a88b308da20fc37f41db82721cb40038787011e259c0db41c7867e57ba0dac1b50a9a04e439680070f0e023c0ed81b502721cb40e38899052a06da0edc24f0cc2153a0e3c1b50a9604e43968007011e153433c86392a0e20fc422879107960e140e3822d118a076c3b08655060d071e09c872d24f2001c3c3928b049d06d60da8231000e023c0e38679060e51cc32a41b58462001c04781c70ab24a540fa81b5155209a4940837c836b51cc11881b50ab24a540fa8007011e50b40e386790caa0c94940837d155a296435a90a305160b549b58a6c86fb54d424f8134864b53fc37f86b516290c1e3609481214509a60da86ff0d6a30fa118c1391826071c33c94730caa305411884a5210108c633c8139060e023a0e3d4730c3106d62a98555187d04e60da82970272071c0939473036a0f44572837d25622c4a0e3c13928e60e040ae81b5073a0f4419e83bd0f4a1e9c93c9281257e0f6c36141b5864a08c41c081c702720e741e8833d254e09a461f81b528e62c52134c139155a230ca108b1505122dba0e3c325038e09a41e883b7137e213409a974d2c9628a2192c26902720e741e88325024e27ec19892a714550c96134839d07a20cf41ed92a712f61b04a4087a508de4212134c1392a52071a118c23108c204e41db8511274108c61ce83d114620cf49538c50827304e406383cf0522093c51c8297036d04e609c8135074a04e409a8325076e0e041184139876e102c09c8787073609a412788d3081109a61cc8289036d04e61e787f5027209a4127440b873206dc1e7808f0fea0a241274399879e0e6404d808e87330f3c1cc8a39049d0e66205826987320edc13484088817527c1e7c3cf011e0e741db886d08134a9c3f543cf87a20edc1e7875b11990f6e1e8839d07b64a9c3f583d1073a0f6c953947305262c521edc3b710da0cf409343d1811e0e9409a884d079e15d4a3385590a3a16321e7c7c505a61faa1d2c3cf074a1b4c35b885c879f1b4c1928381280e1faa1d2c6d3064a0f3c09383a4879f023c0ae8559074a1d6c28e937c874b0e04a038bb686bb0cac369835d289a20cc29196228707013c87d41c786760e740e38383254e31321c1c1c70f8a023ca10828d16e1071e19d85690da20a4c0e381b707020a343c7824f1a2a023a0e3c6d10ad20cec0e3808f07021e3a0e3c29328420a340e343078cba3072156c3a503e904d61568bdb07062a3409a8a0b07360c1c42092a717d90e0e5f582ad17b61fbca108b4f070212745f643078fde023ca108b4f060e517c5f54307855a2f6c42892812abe2fb2156c007011e1fbc15687130f96055a156d2d917d21fbc5f9865d151a155431c947315ea0e1c39c8d66843b1ee414041358352023c09a41458f1a055a09ac7ef2a52055a098ca1917b654d454d407180e204c410e8145026a0ab217ec68d24ad05461ce81b4828b0c1403893ef043a04c4705830500e207cc20486090c0e0b040a88145055b16dc076415182360c640a8808f01fa140c2ae85730f0e197c3f793350eda1e6415682f8843b04c4182807103020bf410e85330aee4bec991835085fb0c1403881311216060407e801d02a104c69e9813082af1b8c5f780048263382c098844b05fa0c140f9811b06320c1c0ab87c4860f0c1437182fd1c1604c42258bef272e023c0024157860e1fba098ce0b060a01c40c095e7121605547cc8157100e0f6ca1084450262031c34c8b4329650bf670583050832055c160424b88a252bca8040a38d6e0e1415982fd0afe092c19883cf0ffe0e0c1e884af0146165a1e7c84d0b2e31c425c87d087071c643ff834d0da61a8a17ec007104206a4125840b10120cdc35b838525b216642aa92d5108a1e4439787d1020e0bf41c1424b904215c435b83850afe1c64198824b10120f3c0de87a7255a4a0432d87010c661a6c005424b8afe0cc438c85710d6e0acc25792d52cca092c251883f0ffe165c4119279028251a405b83930d82538429a8533033e46bc364818b0a0d12be2a987d089470a4c2bf440baa421f44b4a87fe863f29bc26582c285eb1b4c1d1831f053e49e43cb80570e6e1c2c17a882104524e7a1b0c6b700b10afe1c083870c6d098636987e08463153c396964b0fdd03562bb80d52bb9031e13082310ace031c333831d0af1) (ReplayFast.packedGroup 6 0x425a20bc559130d08ae20b93d3061d07265f18c2b15462c2c1158b64801306ac0048773039116e62dc841b0846393a2dcce5f085246fa274c4e923de39a420f91c682ff109c0478e68827b05fc09e884e8b6b48742148e748b33109c0478e648b2f2eb435c8c3081e702fc0798641166d13a627491bb0846392a274c42909d1158e4c98c2a861b2f9c0528c35061a30e2160c673014a30bc1279208829b158c160814c8047008c587863b0c8202fa278c4f11be5163e35880de8af3429440780ec82b303840ac446588ca422a2bbc5330a6a15da2aec55d0af2418420d90708af3109c210905a8aef4e04281456b860e0b722b4d18b22d210748bc456788b625aa02ec73102be017209ac6d30d6e0e1409a455da0da417420e907e8aa339b420f91f28a9f093c8f5454d98d603aa2a5c0c7079e07d40638a250aae1c5c081945914990bf634582fc845f08bc1d890fb1a9514c61b294048a5b12342478f1a8a5722fc2b045278d161132290c5ef091a1a14270446388c6486228fc24f22f1146e23e86950569141e9e783628a034b04a0944fb9c9a106c72e44f1a0fe023c82e44e99cb6106c73444e78406139a060c4e91851028e05180c089d304e460f44e1880613843e044e790260c4a20cd35f083113863ef84a089a720b47d544d1a872239c07544c7863a1fa2260cb1f098207d41ce833d098e2b5c00e8a5b037a4a9a263ccb3163913060ae863d03ea049c57384c11642222458f44c1aa5218f20becbf502fa37ec0b48fa4897f3f4c8bd84eb233912f645a92c089770bb425b4093ab5e024c24244b99dc6147caa68794896f1f9425c8aa1096a2b1c25b8a5f25b24c6455a809d29fe211c3e98461157912e625a8ac7096e0a5c52f44b7a8e61f9225ac7e5096a51cc52f44b5896a0a4c55087fd050e29ca25ac7e50e260a4c55044b1967e33340c593a086bb19e430f849d049e0d748f540bd817a5152257d4e50f5512b6a2f864289531f44a2f85c088cb417c213907c87d747ec90b841b23a50e86210841d238d0aee2b986cd05760e221a5c46506810b0e0698187830e15640d18367109e063405386cd058509362b486d10f1d034e06983450686063412640d3831a022406989e1068e3304360888b05ee48ec3dc834a86b3450410390ea869744241039156830344dc10390de81a716ec253801d01a6060418fc2930c91060604482f7094e0d2c18f8181031a0d649ec87b924aa0a043498ce886b30fac254431f81c219ba069c34b094e00740408085011206040c687ed0c6e1d7417b83590742030c06988a7063e1eac54a87d687431fb400e875d07420a0400a865b0ade1c3c42892812c4e1f5a254c61f0e3e3cf426081ab20190d663c187b906b2506417987aa894f0f6c252c637050e15fa20cc419096d128e20c84bc8943106425d43e788320f9a24fc4192691100e20c840287ff10641ff440188321002215c4190969023e215808e893b12a404744958942023a214c429011d109e213808e884b109404744238846023a210c421011d107e20f808e883b1074047441b8836023a216c42d011d0bde309808e85e70bdc8fa42c785e60b1a12bd30304ad121e33d863e871314441c4437d86fa423a238c3930a5507de2fa81f688df109c34044618aaa2d7a0efc39103bd113601886d686670574199444b821a139a224c6f311910abe1579684825b1a3c09642b78ba20ada205c3b1157d07160c181c48467146411944078a3213ea0fbc061080e07da204c559109e00f494843fd90fa2b640d843e9a872103c15a43e187020c743f288030b81053e0a780d703f20fa21edc293051a208a17cc58110110bd62b68560826b04d4291852d0e060bd441f42f79ffe13ac91e42a185423e8215cc2e70dc6001c0ae81550242544496c855928d20b9c371800702ba0554a1687130caa0484369832b05ee55ec0178fdb10a60ae43cc82d105f2081c7df43d1817207d21e7c7c903e90bb624382ed0d6a154c1aa87e7294d0f2e39385bc847b165411e43c3948a533c242850708b21b6a0acc01302b10ee60a28e830d390ed601582191c5d0e9603295f12816054a1d1cd4505010e6e03582dc855b064415643998b7237ea1bed00102ca39c200cc0110032022a054c0a91a8a03a21aec60f011d0b1e8d18685231509f6163827c865f026407443258e9a0ad2191c6090bfa0512097c12f011d0c6e0d8812310f90c1e00f801901bd0ad615a844d011d0bce3468683231d0bbe308833f234d0b56553812318710b262568c34858f1a3465142c188d6573a14fd0810d1a425a145ce67210605ac7c7427d917a41fa134c5d726a5095e9e9910104f9093e1fe808e8497546484b4231856e1d2c1fc422d837a0e6c3b341db9eee41540b58e3883a30b2425341bb811223b428a874901ae06ec39495a1008e5adc34c41bb8d263b7c0da41b7867e0cec1948a08825f0cbc0978e2b0846459a03ec07d011d06d622582c1011d055e45a941281b301cc76f401d800e095c1da80d9129a00740ab81bb0a661f3cac5415784ae12544a6811b003a50840da9421003a055c06c9421003a057468a83c30dea0c8c1ce83b5037615744a6811b036e1fec43088c70fc106de0db87af0dd253fc14f883f24f21e5c38782f30cb614c20dbcca508e21c220dac6fd0e7e1a5c27486ae82af))))) (q (q (q (ReplayFast.packedGroup 6 0xc7425b452f8c9653fc3fb414b80ee1fb43ae812102961f5a292c26d057512ee03b84ba8a2f567433595e689bf50dc1abc04106ad0326063965b019113766f981671c5d0496092812305da2a4a25ec99d209a05a47d044198832100a202c0b90cb225aa1a2c4cb1955091e12384db03010aee15d94bb057613740a0834509be031c07680eb012201dc25e83e9112e01bc2fd858f1116101225ed29f008e50dca0984bd08a9137e1a282bb01d603b4239804702ad11ce1f4859b07710d161a2826b83a60b0c1358136868b5a4c15dc2bb0a2211cc1a2871888e70aec288950b0e310e2630e883d08e50aee0a083890576064c1a285770f1a1c6215dc2bb07560b0c96842bb8e32050415d438982824bdc26f8313068a0e2438c45058bf6225a26fc6dd112d13760e986c087d316e41f444d78886164a266ce5f23e616e4216920306ae50da260c0150b4e20342b044bb87520e743ae437ba84a1e02116c7630e09036e00a86650afd026e2878679018a14540fa851509c619e4aae85eb01364b6405c8b3f01c60dec076810127260d4c03c843f088608b425d82ed143e1fe468380da845b1b04199822d074e45cc8c891a508de3ae2116c6c1045a048c4cb8fd8894b1abc3f181f512e602f20c8c4b3093644020c3c0ed016203ac0c8887100de061a079d5a101e5114eb8591768897137426b81010a5e137c0cf437981da568415a41fd8d6a12da0f0d2710526192a0bdcfad093d045e36a908e80ef0de403b809b817255740f08b3f01da0d9432c803d0c8901de04d83790aea1564225884f034602c4053836b00ed026e04d83788223550c44681fc8137026c2778111022e1d6c5b68453074a03aa04dc3790aea156404d92fd109e240c1b280d110ee191204dc3790ab2026c070939b287605ec0d1409b86f202c400388250692007404d8559034207d4075951f0666139215cc1491c6a004c0b28fd482e705cc15c44499c5605ac7b743db86a6170a1bcc09b06f200741ed43798136001c00e84a4846b130c224898701a214cc0ef80b110c9026ea39949d28d202dc04d85330f16593c11a887710c908d63c5801d0136001c1bc828d046912c6ad0814489330384241899a84ef475c13b921c88c31a6416b80c6883f141406343fd87fa107c8ff841b2439107e213841d23d90ff68eb91b908424712133c26720b90fa62a891ca86ff561438b4359a382398420f91e885730ae48e242cb802603aa145c67f05150ae68f6841f1cc9099e6f9841f20d908c67fc908102ca399206ec6b701b9072617280ea8387090c59641b39bde108c82d4199875232ba0c0c4c1160905ce0b9841b0846391a0b9d1b90852395a089c18108360d6204ec55928d203140b980cb25ae001c04e811316522c84530942308c1044e14a80c48197032c089417381964b64089c0c50ab251a449640cb818a19e41db80cb01722cfc0768717274210bc0c4879501ff10fc28e40cb819603142ac9469052e2ca40cc965a819703142ac9469052e2c82062c0ff018a032c0ae855928d205cc08986e303661c4c26c956d02aa407446d8287119d06ce618814b17c5044e0b981130722105c2f580ff0ab251a493b87bb16162a8c6118c310aa60e1c32081b31ace2d9432d82ca82e71564089958b250a029c0888417022e17ac07f80c5019651a408d845302e649dc5858aa3184630c41d485710aa6589c1c38641107e359c93c870d0d9232a4bb1856282e705740b993250e26164c168851d129603ac036809e82e72a8c0908be2822703fc06280cb022605cc477855928d22c2cb138c3083671564a348b0b2aba20a46118aa30aaa1904a7f85711ace20fc133927d036506a60708f1c82e70574992871302630e341e483ab069d044e06580c501fe044c0b98b65168e1c4c1c681070d720f2409883ab16ad05ce06580ff018a1564a3484d91616165c5d6810702e6589a089cc3109b22e2207fc55928d2032c07f811305262bb45978add0a2e007453041138ab251a41c08289093220fc93c88a881ff1564ac59285014e045c065839d28d20a4c1c0833d165e4a9ca0381bd11b621ac53040f38d3a12cc0a240c58ab251a459b80c51596001c61c801d05122e42062cc770ab251a459b80cb01e630e415c80c500fe0a1c5c840f38ae206a42ac837f0a2e06f419e880d00b21e3c9568525018a562c20b86c90236040465483fc81970f3c07f8c770aa6049c02c92d5107e49e436086bb0ab251a463980cb284e2e44062801d2a422b2c61c8717096203cca91410d8a2a25bc22340ff824e1564a3480ff021a044c47586c10bca02e4053887114de03ac309806f0a2a061e22381b50ba208c207fc55903460dec1b28367109e029c59f812728d223ac36088f1038603840c38a6f011202040d0857902560fa40c180ff099a1c0c41f9279050608142ac81a327360deca16812728d2221c0e4856d28be233ca70428386d20d94af48283204e33621f4c3e907d5070e42780a7167e1564a3480eb0c26326c28a81c32b2a06ec06f461381d615e4274806f0966126c20a45e581da1d240c49439003615e41f543cf8ab251a41e78751144115be2b785e48c1f37bc2138df68bc3478c23591ca8b8717842e18429084e38ca2f0d1691c5e023c8c545c39c5610b48b645c1885241822decff708523f8a2ddd00902ca) (q (ReplayFast.packedGroup 6 0x43c05b80c70e12084c2af40b780ee043c00580c70eca1e141c282f52d410126087800b018e012405b8291014502de024814b026d012609b811502ba002c1c980b7033e51a429c81510ec20124117414b801601dc3ae8393021e1b141c28571018e15fcb50955d0e69043e087800b029611fa087c137071e002c142836f033a095408782d127b5067605b8136829704dc005814b034e05420cbc15f1f19052e1d6814a829f4f4c0a24137826e002c14a80c6826f04dc3888385022a002c06381c70bd904de09b863700ee192408a92770bda0c443254137876e04da08ac14f03ea49c408a414f93c20456005841f25b207d4005814f022a13b4a82414f80164b640fa89e10caa21ec360888b26fd052e0058284828318b413f41378016107a09ac7fd00161c52087c00b2a0503ce272822103ad036e07680bb2b55012eaa695ab0d3d0056708820f2179002e005801500ee4b64079804b021e1e1406d855529fe1bfc3248633016e33849ed404b8016005496c81370fd204dc025800b002a03cc09a812129fe531442b877118ba030c68785ec826f012c005801501e60c4409ad2d90fee14bc2aa968f016e1fec9ed89510fc103ce025815d0016005403b883f108a211c93c87e70e5e1f4c07981350f021f84944957b0d6a196c36786cb026e118430688790df104de93c80770f024a2432d92d90fee15542b883a9032e1f8442f82b3071a18cc22583e30b4e517c22886630ffe1e7c2ce8d41075a1314151864b296656c411496b4826b2114397883f24f2012c03b832b298a1b4ca7b84b681e7012c0ae800b108a20fc93c801501b655eca6287fb0d6e04d432580f304c104d603b80b71a824f6cb27896a81e71e4469240db80ee036a025c00b002a4b6403b81f50b06012c06dc765026a1e02025c00b002a160c4f092d910aa20fc423884924f21f4c3ea800b002a278496c838d2af6531402582610c961fdc13685530d6a190409c844a802f0d3c9b5400b801649dc005807f0146005c96c80db107e49e414384ac81b708e4b4782870c79002e00b800b057e036c41f94550fad036e00580770eba49e494480db0e32002c03b875d24f24a2432d869b0d3a173430686332af61b241d484af01e621b400b83b105fe053c09b86c50d6e4fa499e4137872217ac0ef837526a222da079c0f3028203b2079c017001618dc03b875d075202e439a85250bce1eaa00bc0f3071e2784005807724ee21b438c955d117602dc68796050e6a25ac18381e7033e005c1fc825d05a215ea079c0f3071601fc4f08077016e343c0cf84712c9e037a079c9e110da1c6400586c5072602dc35b867928d2067c3eb86c10a9204040728edd246611bc06e40d380da0732005c3b700ee0e7438c800b0d3a1a7c32d863301a621b40798137107e49e494482f50e1d03ce1c0839d077a4ab43d385232b91034e1db87190016005407980d3019103ce1db814081931a7c07580f301d9002e1db800b0192050613580148193278400a81d30e3203b4058952b11161b0474682192249002e00583b710da0324306839d00ee05040de8caf0f7905061c084a481930edc38c80150192002c0a0865b0d1e17dc0a581bd03ea5c242ad80b9167e038c45a877506ae07641e1414b87020e7403b85610ada1c3c428928128aa12da0a0c3b70e320324005814110da183434d863327d204da0a0c10f037a07d42f588a0826f0e04382934d0aa6043c0de87e2821f01dc0fe400b876e21b41c0839d00ee002c1de80c30f4a49f423a92a7096d03261db80150576050404480c881a70aec0a080c98a26061a005c38100ee03240058561106a208433283390a55002e2b880c907020e7438c886d077a4ab43d287a70cb6002c93c92810d3618cc3af8553095103261c0839d002a0ec415880c90ae221b447483bd255a24243d2865b03f25a0c17f82370e320d4c1ba88150f46107a064c01505620be200ac0c906760052064c31f033a005406484bb021e034c43081e114721fdc2f3864a81a728e406980c3141e0a4c3e640d3947203ac47680e906b6034c149864302961f3424a851e821f043c06480d302a203ac07680b904da15e438c8472821f03240878136863f00540ce80c914720be603b831e845b02e4852419d81920674a4f84a6833b005414680a282a311fc00a80c7052e032403b8151147219220a8c015018e0a5c06481511472190a0a8c381250e2144940958d1472052c337848a829728e405c863c802b1f5c06480150aa601dc3ae87ed284e599442886c52502527c15f9454819303240a5873e819303241c084c10ada054403b8293051a067444a82f882a307d42f58d12819303240a88293105505460a880770bd608b43c087fb037a260c3f0422d8bd60e0403b880d07c21d920cec0770c920e5c3254151898215b4064863300ee08b441f927910da05441bd40c98c66032426080770c9a07d40ce822d0a861602116c3812a2e08b20cec1f5070201dc11685550e0a212c3d6819d0f0206f4436897a833b0e0405b8393101a14cca3480e9033e035c0ce422d80ee1fdc406878481930e042608077018e0a4414b82f90192214442b92810ee2158c44a86330459158e03b882b0c9215bc32544c1802a15941c080770981154613d80e882a315440de864b02a21fda2a8c2bf101914ce03b87810eca) (ReplayFast.packedGroup 6 0xf761f582478c3e07460e8838b04d61a54b6483dd03ea091c282835887bb006c1ac83db8786103a0e8c3eb03a20e9612e82a509a1074613582b507d601a411c806303a1091e1c596c904d609b41c7815d10860e94123940301d10e960ae83a507a7084c92a43a581c200ec04593bb00ce10240958207229244d420d913e85430a8443e436d830613dc07e83a4865f20b498242ffa0ca416c24b8ee8850706241604241842611fa100c21314b907167f4841b1ff9068e36383da828705b46e24099874a2db41ee403da4c2556401e808d8766050c1e9406380c607d41e184d1094a018c0fa849d2d661a540a2824101020f0c1518255011a089c25386df038a16c42ed8a6f19fa0264203408d810206240c683c30d221a5412a832f011a59c410982c103462384a5980e10b6e0a0c100408d810a020417090232ab60c84ae382df0c160db404682ff2d2d0cbe10985da84830a8c12a85d50d7a0cbc3524063893a09b4252825505461a5434896b30482018c25d814504264d441d08997082e10bc033954d0227339c17b811287430e84238842708364802238d1bb08424762031c4bb028a0574027806308e2029e00f80a707c1018e2ae81bd028a018c03380d505020cbc2a384f50992182c1908a5088e30514027832f2c6e11c401444bb809e0cbc27c44b989a20512120c2410949107620e8f8a895f10847f144ad9bb6375c2138dde82ff39e40bf8e4a895705ac0af8de2874348841d091ee865f025419794fc89533fdc0af8f8a894b5acc252869507d6225c253c21329651296b59882d08ea225c1f5449d8426195224ac16d1f11124e1dd9166883b3e0420e8f7a8917205c4398e1489034844108914888eb1a5430f43f38d2a4b1a1f8cefd07e2203c1f9859f2aaa06d21acc35908ea390c20d8e5288ff0f2c0de802288eb0d642118429236911ce152825d071e111415d86210a0511c601e803b05811196346868b246d091e12c824688c3128c7d69656802b005410c82071c49114612c85bf12ee0602161c239255508be90b923b084e474a019c749012203aa00dc4650102022400d822f054a4c24161808505ea0fd4228803308c111961178089003602041529309101e0faa230d05f20de106c83e422f811208bc23082c3112e18142834461908608be11780b3058602242bc83eb08a20bd40194451a2f6462420d916a806715e413583eb077600ca1f5c3eb238246d421091cc87d70fac8f4841d24210fae20d842723e900ce9c18033042e08341f58b11227e106c64543eb8056106c8744033a38246d48e8848d18521ad410b820d07d6437489a93cf0065002e26b800a86ff0dfc005413d827a002a062c0c500150f3e1e7800a8197032c0054417882e002a217d28500150436086800a8137026c005441f8972002a204ccab001506ee0dd800a87c7252400543e18812002a1d2c3a500150d2e1a5800a878b162c00543c3aa52002a09fc13f00150edea2c800a87534e340054127824e002a1a0c341001508f611e800a872f30140054393885e002a1c7c6cd00150e2e1e2800a86f713bc00543758956002a1b7c4d900150d6e455800a816702cc00540cd819a002a00dc01b001507160e2800a868b2654005433991a2002a013c02700150caea16800a864f5c34005431fab0a002a18ed44b00150c4698c800a861b4e8400542f9a876002a17ad37300150b1e992800a8583213c00542bfa72e002a15dc59500150ac69be800a854b15cc00542a38b0e002a14bc51100150a46287800a850f145400542858aea002a136c713001509ae2c9800a84c31644005425d8b1a002a12ac5890015093e2ac800a8473155c005422f801608bc059808920de41f42bc841b20bd08be421800b016602242bc8464845301442a54213a8e6002a0fecbab092600fca5582a5004907e63d081e7896603aa04ec09d001507863638353058d077e17e8cdd2449076600586030aae1aa431781d483af002c4d2834483a744049e98280839b02e40a541c79d121a1473641a7891a17bc20c40ff9e6248748f684972706489a028c00b03ea155c33c92d900a21c5ca2c4051801607d496c86792742002c0fa8b3f017203b401e85eb25b251cc028855701fe5c24240969908b210bc44283530de101460d3800b03ea02e407680e90bd64b64a3985570cf24e840e3849d087e06841a986c72e120b1c02888e0838f276414b8a1c837f002c07680eb036a02cc15a806f0ae611f476f82d6834f07d41e881a701d203b4031814b0f3a2cfa0d3c00b03ea052c26f8340833f0544140419d8016155c2fb866c82a31734a6a414b801603b42218441068104ee4bf800a826f04dc09d8e6b084e39ea09dc08f0852488a09bd1db1c9a10b48e440d186ae0512052c00b014a152c0df800b0aea02942a5877b17ce19a400e80d118724c2436c86e30581034600580a50276152a052c0a5026e30e2052c00b185e0074052867302ba138c18684c3076631f49cc814301a22db40a5824f261214748fc414b9296321209bc84d17ce30d43ad831d00b104d6005801301ea25241d24115801615cc30386090a19043ea5b800a818f3f847f5841d1fed02de0348ede814712f4718404999ee3442005c049026a043c051800b25b20122005c049026e002c06380b7064e052c1c2857d022a131c3fb414b8016))) (q (ReplayFast.packedGroup 6 0x9c16b80eb1d060514001802705ae19e41ab8500800f00440038003004e0ff418a82d6804f19e4001861e80230adc16b80030082504c33c92c0800f1a2c00186c1000e0b5c344803520fe00440c68183015a3fdc1d381ab19120b3c79740118d1241fc028801100ca24ac2544011804e0044049c03b07c1009e001808a800f19e430f4003850e0a4400180150886009c36080070d1200d63459220800f01440ef8611067e19e438b8007074e06644754027802a10fc221843900060a441438197004e1a7c12a826d0d820d4c363803500b2265c35a8bcf123a0a3425a801d168901668b99191234a460c237886903523ae201ac6c706a61b0401a86b922e6464423384610426068486940358d821adc8b991910b8a119c2518fad07cd009e0cb8059066e0a1c148801500f2065c01183610d8210fc04180870006009c1a7803504260eac97397070546024c1e581af0139024e0468326806b01fc1d5823909064314b648585199602ac19c80930a8a0aac65c4027a2e64644013846721a602fc862811c80471b1c16480770aa601641648107004630e416a81752bd6340a011c059020e008c493809c8047040c5654015850e00541148003052203b407580350046010c0f6824f013a084c05c81a102921a2c0b7c2190055052603b86c106c20f2c09182191f79008e14380150452000c148802300061a2c01a8287002a08a4001828b27ca1a247c5816b20fd00d614380150452000c148803500460cac1a9868b028500d607580ed050e005411480030522010c0f6824f013a084c05c8077006a1b041b083cb0246378a01ac68b192219fc73680351ccd050e71781431be504c607580ed042602e4a9581f1065a5b9201ac2a31336047a011c09d0656084c59f880100450056143801501d600d421e869f0d3209b416783532c3100d60cb80eb01da005433c800305220a1c01a844d02620b1c363904702ca11247e6804303d904c61a9834f04da4f7201ac0eb01da00d41a986c7012e412c02181ed02ca3f4204bc0971ee205c47ae409782d605bc8254015850e005401ac26d02620b1a013c46708c100560cb80eb01da0a441438027002a010c0f6809d0d821b1c03b8dd51c72048c1d3401581da02c40138197002a0ccc2d94015804e03b40758091032e01ac01480fd0d8200d44cb833d1bda00540de8699074e59bc00e96fd01e5005601380eb052212cc32d80ed0122030c0cb86c1006a265c19e8c87002a38f414282550d26470c2a3814508ee117201acdfd03b605b46e74027850e0d4a00ac997074e06f4a32400380060a44143814901da03ac0cb804303da00547428455202900560a480270006005438b4027850e24ac00180ed0b6e066c075964f004e09b401a40278426009c34d835b01be025c13d87788293065c1958003050e0d4c0a44197850e101a01ac3530d8e0a1c07680eb20a20ae42034003850e110c21f800308721b040f78083010e0a440cb921d23fe3cec02d848f049619e401a82fc849748741b084e10d3e178c2f985f504da00bc8ae8353044e22443a94197843604ac109811c806b0a8c12a819680070384360824b053248748eb82771da600d42e4849f0f6a1d1c3ef84a3052a000a14cc22304220a641b082d70d1a0b3c8a642998d321a7c167826d06a644b2125d22924a6477c76a82318d1a11ba0cbc1970d8207be914920524a621a479f419786fe065c01e821303420e9c095821b0495065e1bf822906c20e9c0f7815504961a340cb41ef86c20b5c14c899700fe4adc9c881ef0256086c103915c802b1b041438229052203b40758465000e12ec1b083a70462052400a822508fd08c607580ed04aa0a8c02186e7013a02e4118812319e6047c342899b201d12ee851816b02ca3e5c80880430dcd129602a852088ff16ec84b801302d63e4a00ac0eb01da0a1cb37834f00fe5bf400a44658d823a041b08e650d1a1a1473a93e51cfd101e04d82288393083c8204173880e072426f8172880f07242038e571cca108473a4407880e10b421191fe880f487421291ec8393072420385990b6907262fd81c888ab05948534407880e115497b8465041e4572232c3f725ee101c22a91d722725c542e9820921c111562038e471cea0fde2e883f72615101e2038e471e82183497b86b2880f101c2168f41043e00aa203c42d2389065e84081971ff10fd61fa8421084e3de21facf8308363df21f8c42123790fae07082c087bb13ec214842323790e9628e824f076d070e30f839f258205142bc80bb099a070c736842524490e7e7a085d302890d2e72b82431c1107ce901842d1cbd070e22a842103e6495c0e1911683e71084246925a83a307441f880b903e60744020834a84c70d4c4c7835083ef12340fb424784da09aa117c2071c1107ce07681d106ae07cc1d281b501720fd20f9c239214907460e8861f07d60ad40f981d1045e3cb490880e11d0609ac1a0921500c61a0c23f422f856a07cc0e8824701c209ac1a0822e848f3cdc2138f20845f018c232847e83e7091c1f5840709a20a941ee81f30186091c1f586010502098c0e880b3105a4f3c1cf822f0d6a2e32203c247080e1dfc1f5447f89b602fa238c211242110be0b6907c880f030c07543dd87ba26241ee8407084e10bc97b9152885f030c1ee884301d5101e1ee92f72269) (q (ReplayFast.packedGroup 6 0x3b402394130b4643f48528103009e11ec151929f008e055c0e1410389fa5bb42cf810a8127040c0c1801901264eea099c68706a104761fa841c82075ccc0a2408f895a16f4047842d1fc103c6278842d0b8103be07881f301de108c73e40f1a44a47cc2128e6c81df10840f94027804e15a2069d0372076106c81c408581d603a40348d3081030d4c1998026807306cc20d84291be100d60a68180804f03c420d842722f90046241845080130a1c14b80350022002401c84df081e020416380270312060c3dc81cf010a2434069938308a5034e19d8fcd22ce45c4893828d05e213ac0fb408589be45d404283bb0009021616380850bf2083489d40858c3a4ee42e9964d01a5009e0088081058e0a1c14b8039081e137c00480350366009c1dd890d0dc60f72040c2870c3e00e614380390312020459f857881030a5c14384d1002202041638009006a0a5c143855d01de1b8c48683f123b5020601c8189002200d414b828701020214070848301520ff434580bf08d63b042108ebc81530a1c14b84d0810b0a1c14b80350022002401c8189010213441fe868b0dc61d3c79291db04be46f2040c3eb01d255343b7812a80730a1c14b84b9050e08b40764009807200440048035052e0a1c081810b023a02040c48183010a139c07881330a6a08e412a94470d3e1a740f28a6f0cae02a419086a90bfe0c4a099c287052e042c08e8183010a062404081330a760a8ca23869f0d3a29bc05486a9204e0c4a054d3c7197602a42ed41338216013c130813300c61a6409b8139055e04f498a8a6e827b1aac35393c706be102a09cc2db204e4adc189413781d21264167854710760c4a099c89f248604cc440854108b6511c537413381c2085c095411d852e0a1c25c410b86ae504a081c0390012004414b8287020603b40758227097215e42eb864729a61a62081c5a10b3e00e40048011006a0a1c14b81890306142408185790bae1a6433b8227078d040e2ae80ef01e2040c21086ef044e46f2081c1030bba1dbc86f41038b460b1c8ec81030bb21a64813835f05be265a081c21721bd03c68b6842122cd03be24983bb084245b201cc011052e0a1c01c818903060522069c99721c6085c8b94039850e0a5c20784df002200d4013813d07120e7c11082171c0d0026143861f002200d40048777075601fc1b380d3007202040c1820481a71ddc14b82870af20d5ca09822706be060c32380ec80130a1c00485790e9602be14380650af1002603b82e7002200d414b828702ba00e40c4818309ce15741f582f722da3f8c79183bb0356346c0044039852e0a1c0a288132c2d00460088287007215e40c682970c3e12e2008c287031a00e42bc829700a20c74008405181d605140648e8300c61a62008c287007215e40c68297081e014400885b8800f0a1c2bc80eb052e187c0a2806f082a20b430280070e9e04da01cc18b167d00d61ef80392e1203bc143829700721344213841b07be013c0ae803507fa0514838818d010206240c180850d1645f41fa8fed017e0eec07882c7015e085c1068335074243ac8a08ba7279e1774890403581de0a1c14b803909a210a420d83df021603b4069818b1b8604740818347006904761ef80452d7a3314b3783dd09d20d0c26a85368207034c0c58287083600e414b84d101de042c21483df0696060401a88b128ad034e077828708360a5c268810b085238b406982171c11034e0778287083600e414b84d10206042c34580bf058e10a46f88e2d0776308c07680eb0122011408e818f1bb204cc5ca82e901a63872099c287083600e414b84d101de042c07580ed0122040c34580bf058e10a46f88e2d0776308c022811d073e0e2208ecc21018601ac1b58029153a04cc54a8b94821706340c1810b1f9e085c1068fb116223f0a085c287031a0bd40c482970216173cb26811d02720a1c0c6818303120a5c0a4d3eb06be043a09ccb99172a2fdc19886b92305047617387b90dca0472085c287031a0bd40c182970c3a20f41c485fd0216047608e82eb05d2451208eccd52251042e5ca8bf705a62fe2081c28702ba05cc839818d0312060c8bf8f851fde0bd41dd80f1015e0ca49028b950b9e0e22077c287052e00e426884270836119c234813902e641cc8ff8ec5030603847f7861f05f23ca40d584b480730a1c14b84d1020603b401c845f050e10a420d83df02ba047427481491b8600dc40d84d50f6e1d5c07781851bb203c408582b3057a0bec70440ef9b8603ac076845f02ba063c716806b015e03bc0554149850e040c1ef811d09d210a420d818b1c5a0f7c0a285cd02920fcc37683dc82930f7c2dc411d82060a1c1ef8145007203b405d931f0b71040e01c806583122cfa028c0630b7100e61438063052e00e426884270836480a01cc2870b9a129c30e4035852e0a1c25c828708360a5c008840f0999009e013841b085238b2013ce2b0846459a008c00301d6166c00184df01d64e0c0b980070022106c2118e490c4a12342f780271c0e072c2e3861f07ae09b42748997042e081c1468e2b1c361df4ad486a107b9009eb3780ec8023137c07680111c7e0864b3790d88023137c076938302e6171421484671cb2187c36084e900221f1c1a58e0907f600e440e881f261a1cac1f686b903c500462fe8e1d2cde08ba003c003000e) (ReplayFast.packedGroup 6 0xe8c32d8213083e07ac92185410a1a1b2495e92c1128e015c18c82f70dee15b4a2740a5856e02f405280b305021ee42fe83b106ed02ce11c80e10906220429e80b308ea098205ec2390b9a332c24180e1017a019c14080c527060982062c617033902f601d80b30115029616d819c80130024052874a8013002405c8881071610e407640ad860205341a8404f8da238ea004d2f70a0a00240278e210012013c6239271001202b40f482d1065502b6004804f005a141405692f7000e074402380af054a13cc1618e2103460d4442680c4809f01a401f808a8013141405e81d1009e13ccb9993ad00120a9497b88e106a20d4c131884d06e20b0c062c08500fb0b94037858e809f141405e81d109e65ccc9d68009054a4bdc193833911c20efc13683c1112e013c0428229081a4f3c161807d01be0a7403f8373069e0b8c3c4848b041621cc3758e0e817b4bdca1c9103015f002428e40ad814a4bdc11c800703a2224c056847701d902b627c851c814b01a405240a9865616bc1a940a5886a0104045c0070115006e0e381210035022627e815480e7111c1ac401b8dc61d3c6f24007801209ac00380330e2d002600380330e2e02a4004828701de137c1f44009830600cc00d818d0112187c057829700e613442ae80c7013a002414b80330c3e134401383bb014a001c1ae8a9f02520a3c14a833517be2d845838383175102960038033185e30e4111854e80e7001c019801b011202b414b818d0c3e134405280af0aba0eec013400780e600cc18e832b071a4b640c48777000d01ce00d83a9018a06d4039806f01d501ce06e8073133e0394a909419068e0f0c97793091dbe167c41c80dd01ca0d1cb31952107861b8c0628033017901cea9080e5283203741a3966307861b8c14280c50066327403992eb01b24bbc2cf8839017b0fe43a481bf08fa02f2072c2852a4203141e18195032603d40ad8073036902f63a780bc81bb0ad4062c26b0066187c06294d501ba4ad419296631c1903761df813e818b00cc062861f0ba2111a062c3db08660f0c08680ea817b0a9c1b089a681371b4443e405d847e3d5a02bc05d00ae00cc12780bd076e026c28e40bd80ae0d6c01980bd02ea0e341e483ab02aa1b8c22b809d047e407205ec0bd00ae0d6c12783b7013a539c42b87712ade030616984b6817b015c1ad824f153e0edc04e81af18510176135805780ae09b405e80c100ba031416994bd035e2ea45ef8235153d031602b80bd04da0314060405d8d6e0e1402e40c5985206f403b84b4818300cc0628a1c817b00cc05e81f5147e08e41f182a504ba038c05c8b3f0f3a03b205ec057049e027406680c104da30a42a980bd17520cdc17b80dc818306f406082930401030642682130301015e02b80c1006602740dd80c585a628f202bc0c1073a00cc1c08057254e51540728319067a18d441f80c5109a1cea02bc0c1054a015c5c08107096e21346408bff0da6001427f82be820f0e041ce8033147a0cf41de87a524f249f4a9a954125122ffc061865b07624bcc1498b2680af03041c0839d006628f419e83bd0f4a015c45984b680af03041c0839d006628f419e83bd0f4a21345ff80570eb62f1a072c381073a4a9ca2a833d0c6a55fc42689c2818b27b44ba8b80818309b41278033143a02f45d486b7018230ac0e1829b003a2d82060cba90d6e0cdc0668c290d82154c083908501ba109c07240bd84da084c5838387049e19e41bd83910bd630a40808c1f0aa61ad4b1380bd0c82211442380c50fce1f4c06680c10895070e50e9625153d06ee19e8381049906ce15283a88167110c059409f806606cc30b82db0886153401985f7036604b4349861703aa18c47aa8daf24ea003422186931f66027c16780ea837300340ff82131f66027a0d9c51d03a100d612c8245006906a6165837a819309b41cb80c883430a4400185a504a25a620ccc8731c1d063e02880330d8e10fc221867902e5014603b805100661b1c076818f0cf20162058c1ed0581016636080b1000609a421c87a908860162058c6c10162265c8cd40b18d8206f41d3919a80a300cc076808707c6063c0fa809b068232fc0f58435006607d465f82390d8e0f3c9d190cb097e014436482930161063e0198352831752cc2ed86de830f124478a4185891a125c78b41739d2e413c825846f208d02c64e996ad13b501464fc81dd13a500ce0288077050e1d24476826b078600cc05c81ba80670a1c00d8033001e10440c3406584da1a72028c05103a100e601c826680a30a1c032857900a206340c18009052e02c4070831d0d8205cc207894127d604ac10b91911fa20b644754173858e1344360855d004e0e841dd899681630a0c028406580ca01463a58287052e15e4028840f0162061427440b1863a0a1c2bc829700a2103c076800907d21a540b98213016254ac015824310cd061618e86c083030cf400e838103022d4c3699407170106061c0833d05122be43699407164d05d6127826d076d03c627880f10c1d055e2e1816902ce183c26e41218b52303c0908aca82933ff4213900c818f031c0ab81491fbd02361d9808d037105760e28ff282af109c20d8fec829b0ebc0aa4149895e031a0a1c04f09f104f67f384671ff504e66f0816b1ea104de0af8dcc820720b430d4093812e050a023c0930f86)))) (q (q (ReplayFast.packedGroup 6 0x474013881104260694089405d83a2011c02a8007011e03ac0a280f11d060174114816502ae057c03182f71cc6372473b93b70d0a05fc1b0927705a250640cc406380aa0744023808f000e08a40ab80af028a03b4075809103460d44426807c80bb01540a280eb1d0603b40e880af07721a6412a806308f2050a02ac5790216168c0204035890600d2018c057006245e40c2918e806314b40c39180803f09ac0038055010e0a4402e801f00623cd407080b08063017402a8007018603a409a8055087e007c8e58f910186110c912805d018a0a440438083000e065c1b68099211205b48ca80310f625d7491983cd006f086c095403180b617a49a382110806454424b85ad1f3248c200fc05d018a015421f8443000e01ec0708197026a039400f88691e4d007e06280550886017403d80e1032e001c09a80e50bd2007c0188ee10d1a00dc09f401f80aa021c22180c500ba01ec0708197000e04d41488099003e0394041845f08ce21a47798ee11e8605b4aa68f1f04264d4405440e59e7a427c7ca805b091e05b42908057234e496c072803109c2117c19781de81cb178c2fa911b22c101ee02a805d0522021c00380b101d101760628055087e110c005805f00ba03841c98197110203bc03d80e51d5214840af81671db6041c0868eba81cb04a41c9888100f608c4835815f02ce041c8bb80e504364392094c393110201ec02f909f0a42057c0b3925b1f2a469c086c2cf01ca2eaa03dc69f03be02fc086846900f64772086cec308ce3b62083cf7f1f2a08c474740ef832e4894844810d02be3e4410d802b05a2000c072c5d91b5d017600580c500aa0a44221819705f20394077805d0252123c0838057082606ac561868d24bd03be912821122a10176077805d02533cf41088f1280bb123c02b805d0606041c0d58ac303fa077a083c869213d039602a844305220314005819705f210e4077878301c903be083810d091e015c0778123035605e4639410da112059c8ca41079e3e059c77940ef80ae0bbc56140e5801602744d484eb246a21a47a240c580aa10e421f8291088647cc6c091bf240608c43468ec701c2065c83d8f2b0422451c062800b05f2057c0b381ab1f0e461c3c1920f01ca1a740cd90da81cb1b4456540c580aa10e42219203087e46fc8f982311d8e0384108914720f6065c3468291010e001c09a836d01320c2c7c3920f02da461c2d685170e9d01ee24180bf0bc211bc236922c80ab001c1d2400b9ffa002c7f4805500f617440628ff30846401c9a98de6818b01ec02a800b07ee3fa203dc05500163fa4806842d0842379c7f990072786080c80d86eb203901560058fe9020e09aa018c05b00f5002e06280310016379c2939015025200c408680c50016379c0728055041e03bc7f940c580620f7c214815d1086379a02ac055018a0432018c14d029200c20a6d00d04623a420a4c68d201901ee2478418806300c40a4900d01c23b9412f8ff3087209aa018c149201a379c03d803108be04fe99d8fad09450436135807b07be04340a4884302b9043621c84431fe64034434868d1dca11bc0708e9080f7379c214800703ea149c80a826b0522043421b8ff300f61484094d365202d04366f383df201a051410a80ee820f10fc7d48197087a40342188de7090e05c47ee810704720fbc130810d022b12c4076410da99e087c7e082d11e09041e402821f1f8103be9e98fca81cb0a9414883c481bb1a24345907e81b313ac04e40c184f254ea019c2470182037412380c101b20d5401989bd15421b441ca82ed02c6501a06cc2470182036406ec1b31545036612380c129ca21449408213191d03060e8824f019a030404e40d3876a034c86382191c59034e24690d1043238da020c0410e95033e13980cf084610a41079130819f033c70482071c39033e246841b1c91031622f81a6808301dc02040a78172029c4b540b39e32465c8bd825f2311008e0f080228157159c44040a5a66e081c65a8f0d0922450a040c44f05fe034c20d82072049010602080070809019e36891848083010405580070165010604080c511c63b8c02080a511c2019c045843f07de0b6c34c86bd0476181c1b140c58102001c062804101722752062c081087e02ac18640099976252c04083ef087e010400480a50472036406e83b1055600b406285ff03aa4c140678459090a0384298812b0f06086c33a40c5810232ec4a583b105560024020843f07de036400e80c5062e498459f40dd810232ec4a580831f3202ac05280dd1dc600b405d855081bb001c47085eb0691036626581d7257a04ea062c0b903b100b60169663253a3b8a055c3ad0102002400380a50472007403f836f04263b8c055843f07de0f8c1c580c502aa1b8c24280e10256086c179809c81570104a0980ab011503169c78651104e56e205ec0e1062102ae96095748103002400380a50102111405580b92aba17ac96c9709042603a49e0818f177a209cad340ab810232ec4a5808707620aac05580252e1102ae03f8007014a02ac47080b38bd60d4a055c0b903f601fc11c8483110208ec29e871704c102060048007014a00640e88047015e0a940598a2d00ce02ac3ce84831102150428681150f0622e435f95e70de20b84114807f010102ce00381d1015e0a9400480a5008e0064089803f0116) (q (ReplayFast.packedGroup 6 0x37414f4001801a00040758003091201b420b4001801a110c21b843d002a011c000803f0a4e42842529072807f0054006905b094a4192000c015001a37e46f88def007e37ec33e85210b8a1234215800102f5011e006844301d603b40488437002a10f40cb8077018201340238df91bde37ac2e2868b094611843ee8de90f66127c1f381051b7e3b5c1068dec808f003422180eb01da024403b80c1086e005421e81c90a4e011a026c00d086e0054221843d007e072400a8467008f083c81b403f9bf2119c6f7403d8d0a1a2c850402b805e1a2c7fd40278dc602fc090874f027a00ba010c65500050066075815901d9005600680150042111400c803d20fa48440b3815f23123e242e585f0804300541c780190236102401e80211cc241f40b3815f23123e2476b802b013a118c3c182072291006600a804d1fea0054038914908e20054003800d00423984043804700aa026407a8f890032009c038914900c217d420187bf0f661104056803f01c24a5c8e083cd003a2504129921709b6206a01fc0e9007e4a5a02ac38f001a033409d85772bea11ca026c0151fea462400a803d0042398483e80630929006600a804d1fea005401e801920fa059c8c4404d803200f400a805500c601348c44063857e0034041800703664e4a026c42f1f11007692a8ee300e5006600c800d002a018c0da8083009a0a1400e811119cd013600a8069071e04ec00c802b00c6013403d86732dee01c4231887d242901ee00a806300d20e3c09d800d002a06d40418015000e00e403f815508c6027200cc069001a005403181b5003e020c5c38445009a598c1e685df1dc60b1415d82b100f600649b3802480f702ec6724019acc60b1477185df059a02d428586e104b619cc11982dd0c160c1c00c4069802a018c0da87830901018e0268015004e015403193e5242a125c05e8f2c80c7015400f804d0e2d016603f871680ab00540108e60809b00540108e61008f00340418015082e091c00386c706a6462201ec015001a001c11481f5048e049c3638353209600ee05c8050802b00ec010803d1cda009c0108015007a376c02680471c5e32440068291000e0a8c12a80eb1be603b40af8dc50086023402a8003023e11e425885cd042618ac34a865280ab49dc06581230072084c06b8a50809b0c6426e803a808f00341488ddb0dc60364735403d807a00340418417001a110c0038003069e013201ec03d001a110c003804700060d4c026d6710de1011e00680458106105a01ec00d003e49dc136800304264b6432a4015801a0a4400a8045003e021c151803d008e412c026808d2a16003400f82550076020c1098987167e016400186790ca901360068291000e01dc0aa4047801a00540228291003e0a8c01e83eb000e003400a8045052200ec04180472a16105c1994047836e0c7c0aa4045807604240494015801a0a4400380150886382c056827301da00fe042966e802b00341488007002a020c043809901ea0cac01c4015828a0054076402180f2011c031802101da00fc02280150289011603c80ed000e382c02680451f6659bc12483bf0e85013603c8272807f0154023803f1f3e05ac7a6804d1dae05ba026c03f044a3fda010c03f1fea011c0388079036a01cc01082730ba20034003804d05760ac40668154804301e4184830100e217441399663009a0084771806901fa0214b0a839b01cd01a6154804107f1018e135835b00c6011c01f807b00fa0204034800706a20d4c03c830104e6021612495aa81030034148807900d203ac3fe800718d501f601f804700c6382c005407b80f203b2034c20f1f89018e1129224802b0034ad081a90029011e03c800700c607d4023806300f200ec0da4063807e01a40b880631f3d01a601f8fd100c701e407580ed0026025a01fc03f00aa05940b4904a80ab00ec00381f500f206d4023c21901b600aa01fc079043200ac623800d008e0a4410c802b00f200ec0b28161007d011e10c802b023601e400381b51dae320c06d81f4807f00347ae82d1026100ee0cb800c804f009c728800701d641b407683d102ca05ac7f580131f01009e00691e9088647ac01391790422086c89e802b0f060f348f886eb23dd00e60038035882e0d4a013c00d23d2007c0cb906d05460a440b681671f0200f47f5401981d202e407597050b3e3392006c027001a0f4c013861f008e003401c80e1003e015c003803b1e8e1a4c02a8081004e187c023800d0072038401f8127000e006400f86950426015c01d8f470d260e8c01a826d0c1a018c015826514a206f4569824301fd018e013861f008e003401c80e1003e015c003803b1e8e1a4c052403f803e09b4349800706a61b1c0184039801a001c00c83e0806b0744013861f001a007c1368695015e0154003884d01aa04cc0db808b007e00ec01a400d808e009c30f8055001a1a4c1f4400d80aa011c1f480270c3e011c02a8039116213a407580ed00ae001c1368063017207d402e800d00da084c7d980ce80c70744013861f04da02bc02a8007109a04cc0db812e80bb105c3d440478a0a009e003805d0032009c0fa800701c616dc1f0402783a2017402a8007004e018c2ae402783a201740238055000e009c03180c6804f0744003802700c7021403480e10f3a0b02013c15f02ce074400f825500aa) (ReplayFast.packedGroup 6 0xcac9308083062216dc1c6898708820e2c1098011003e590cb648007045210ec00a932f0042500408b86e3004e19f404d802e804303dc1df834f124a337c18b401d801a0734269401380221c5c00f4011801a001421d801f010600041368417002100160068083003e0004009801d25de0014136824f0426261c01d849a800b0014009800d08720c32002c005003b003400984390365004e00683e30026001600680650106000403b824f04260c444c38cef25b20cac00286c101c21954930812b05ae051c1b083d48023003400380108027001c0098229001a020c03c824f130e008a009c00d01060004003824f130e004602886c706a603840184005801a084c4c392d90041000603b800d000e0004008801d005a00dc0028083010e00f483f9099006641c4246852100c2015c02f903f00263e8caf383050e7a054c07d83b1004900ce0028037002200ca01ec00d000a007c01b801d0002173434a803d01c2052c081403d803e1a540cf4005806e00b400880050002003407580ed1be637ec6fb954d12de37a46f8852100c2017c10b8deb1ba6382c6f64037805a00140009365006e37da016c0010c1a00f408a802d006f007c3488013260900b601e801d001a021c01b8d45008600fc022821b204a00b413a82112071011601e80150d1a001403b800d000e123429080571586017c114822302ed00fe0068037007e010a01bc011000203a4aa680368087003401e860d088a065c00a868d0022001403b80c301c20114021848d00ae31cc56182230359010e83282311d4900f60088041007900ce03a8032808302dc0f3403d8c1a0004006803d086210d41bc403d80224f4c1ec8033803a00449e9828103a60004006843901c20d04416821303210076000800d003a007c02086950b9a50240038083265e00cc0088077007a49840aa815305560c3c1b2810e807b001c000800d003a007c0208695045210ec2e69409088600f401980110542045a020c00d003a00cc0088077000e01040238435002a010c635804d20923e6c02f8520809b003400e8047087e088c84540478002007401e827d001a00cc041801f002201dc003804301c231ac0b980ab008e4f4c88092f1062620b413681b6808f001c03b801d00860384183800d010e007c22282552521011674d90710462416a021c001006603a4aa6873c8083000400e803d04fa00448419099008241942378ea501c23bbc434821120ea4f4c8214041801a0074000803d007f10fc847403d807a007a019c001001a00cc01f826d077e007404380130ce25c149a2902304a652aa01fc005003e380201ec6910ce500d603b920701d500ce006800706a6011400ec005000201dc07580ed01225534a9d96091bd5004e2d58041105900461f1800c800b00341f1801d002201e4075800112de00cc06b80a10426038c04e818b000a004c83a84eb1f49004e00e807901d625bc01a8057002a004c246820f207100d600e807901d600cc06b8013002225bc0298035003a01e407580010066035c0508013041e410a01ac0070452005403b800d063614847ce4033803a01e40008013006600d4075807701da024406f803d01da56842e680950c5200fa01ec3b10b9a5a1c13f82370172194a01ac07901d601dc076809101be0ec40008013003a00f400880070d1e09fc01a83e48067000403c801301da00ccaa680f2807f193c1ba86508067000400e807901d6004c03b80ed0122037c019803d8b9a1ff41b78213075a4b3c0a088848067001c014c4170699007603c8489002701e40768001001a004c00e82912b42053a00ec0ed001a06d415a881927a6175c11e40138026054400040138bfa00042e6851900f203b4075809100ee54ec13a826f018201b4008800d00ae1a541358197086e005400980430052066c3bc401380f20e642468270802301e407680eb000201dc00680070026004414881972b42055400e8323060a4f4c0a28fab0d2a14a200ec079000203b405c80ed00225684006829101d6024403b9553002600740fc812d0289007603b800702aa0ec413f8369021d004600683e301d603b4035800d2b421ca2000c001003a00446fa908d0a4e417c1ab80ed01d6024403b8007043240a42ef823d006601acaa9815502a60ec4016403380220004076838b00660ab405d841e8067000400e80111bea4234293905f0bbe03b400383d11b5e12f200ec00120f90046000907d00020034008843b03664f4c6494011802200cc01e801d0922123c83a90730d160004135867300b233ea00ec03d000e00cc1148077003a2b0cb128c72807b00cc008800d0002138c837848f00b610043e087df0942007600e803e8067004402b848f000241ba008c01100023bb2008c007000203841a281f50186003403c8077002200fc023803d0b7e10d400a8033009a088c02a85e900c6123425087db268e0ffc0d68ac280c742842358ea480ab41cc2358e9a809b00541678211009900ce00080c300ee00ca026ce9508d6410201ec0e1002200fc0008345018601dc01e4047807e00041a280c300ee3a8483f909708d600f605f80338d3200cc32d9464802300040708345001a110421d85bf002a004405f801da7ca00f2008c00d08761104070808701060004135807704da00444a0801d219a15ac9494001800200340228002807f))) (q (ReplayFast.packedGroup 5 0x454001819705ae1a6400080b9038206c2008c00501d603b404880770016037c037800f036a003408a8003032e0b5c34c95532a7600045fa801b05a2084c05c81c107961aca007c00501d601dc00580ed0122554ca9d80df0002003400380110026005c007837d00360a440808ed7013a24ac93b81250041003e009800501d601dc005800f060e001c195811900ee002c009801700460034000824f019a0c6c96c81b1000a03ac07680912aa649dc0e0801d0dc6026c01540238026005c03b8213001a001407580ed0122002c06f806f002a554ca9d805704da0e5c02592e7065602741d58101024a00842468fc3040e3ec2010cfbb1bc208247e3401b8272059409b4017801a001c1148197048d004e00280eb01da024403b800b01be001c00980e303e9004e0068013000a03b400882132b56001c1a883530c2a015c075809100ee002c06f806f2aa654ec000824f019a032c00b8303003600840118fbb040e3f1a011c16509d63a1a010c0191fe1006e00280eb01da024403b800b01be01bc00a95532a76123400c8fc3041e376200cc12314a1005eacd86df131d004e03b800b0002001c3cd8213080a001407580ed012201dc00595530002090432a8e7f02ca403a008c00501d603b40488077001654ec10995ab01e5002e00b800b0762008400682910026001c00280eb01ae01dc0a982ab0456006c20b800700160ec4009800d002e0a4400280eb01ae01dc0a982ab0342065c00883330006008421b85cd01e6034c02b94d48027003400b81970522008400583b10022001407580d700020f94009817d04fe005400d81fb0032015c246802306663f3c0b28e2c803300347d58018802f001407580d7082e0084008800501da001c363801707a1008e00280eb01ae105a010c011000a03ac06b80388037001407580d7001a045400cc4170005004e1d892ef25e2095c1b989168017001c009800b0022001407580d7003600a400c401b800e105c43a4019800e08a4002800100ee003400b8291086e055400a817d003205942528fce803337543428120802f006405140138016004400280eb00ee0034003805706a206dc3a581f5049e0334065815512de1b8c0be8015091a019a005c011000a03ac06b80ed001a001c00586990d3a004c0fa81970a35004e08a80ed012a03ac0008077001a001c1bc805d05220a8c12a8089019644042d593cf009212ac2a38125099e03e47a9400b801a0f8c03b800702aa08a400280010026006c0b2800a80271c5c008c00500fe03ac06b8007049e261c00b4005800a004c18880e1002201fc10e4011801a001422183a90a7e01dc12780cd0026) (q (ReplayFast.packedGroup 3 0x23ec004400b801a000c1a2400180020034007800b017217ac028400b801e003433c824f019a00140208001000e002c34886930022020c4c3805106a60ccc00180e101650046002800d049e033402080eb036a0514068800307f2105c2cf85a101ae19da005c005001a093c0668041003e002c002801f01d601dc0768091018209ac007800d049e03340208015013a084c347843d0006105c1bd80d700d604049e3902700220c4c00c809e8023001c1a881b7024a3f5402785271f99003e006800506de09b400f80c925ce00d405083ab0371002e08a869e800b004400280eb01da024403b800b01be01bc00781b5001a) (ReplayFast.packedGroup 2 0x340038005000208a40fa819704d61a4405c83448003001400680010012000c20b808301d6035c33940098012000424e400380020014003867300064dac03f834e800700340018001061900260008005001a084c03b8007017217ac07680a70016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38565 : (runProg 6 (evenMask 217) (s38565,get4 s38565 0) p38565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h63 h64 h72 h78 h80 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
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
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s38565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7379 u44 44),(R u1 Z3 1)⟩,⟨(R Z985 u84 84),(R Z4984 u106 106),Z7784,(R Z985 u84 84)⟩,⟨Z1787,(R Z5681 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2613 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4088,(R (R Z7463 u80 80) u104 104),(R u72 Z172 72)⟩,⟨(R Z1197 u88 88),Z5238,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1972 u104 104),Z5968,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2846,Z6875,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4399,(R (R Z7545 u64 64) u104 104),Z459⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨Z2235,(R Z6313 u80 80),Z2235,Z2235⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z7089,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z599,(R Z4589 u103 103),Z7701,Z599⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5559 u103 103) u106 106),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R Z2459 u64 64),(R Z6600 u64 64),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3505,(R Z7257 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R Z7400 u80 80),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z5006,(R Z7805 u104 104),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1824,(R Z5718 u106 106),Z1824,Z1824⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6811 u44 44),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z4210,(R Z7479 u80 80),(R Z270 u8 8)⟩,⟨(R u29 Z1261 29),(R Z5261 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2031,(R Z6028 u64 64),Z2031,Z2031⟩,⟨(R u49 Z2895 49),(R Z6940 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z518,(R Z4443 u106 106),Z7562,Z518⟩,⟨(R u20 Z1418 20),Z5475,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6376 u44 44),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3317,(R Z7130 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4632 u103 103),Z7718,(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1565 29),Z5593,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6660,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3593,(R (R Z7300 u44 44) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R Z7418 u80 80),(R u65 Z65 65)⟩,⟨(R u24 Z1107 24),(R Z5031 u103 103),(R Z7824 u44 44),(R u24 Z1107 24)⟩,⟨Z1860,Z5756,Z1860,Z1860⟩,⟨(R u62 Z2754 62),(R Z6840 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u78 Z293 78),Z4315,Z7499,(R u78 Z293 78)⟩,⟨Z1330,(R Z5287 u103 103),Z1330,Z1330⟩,⟨(R u45 Z2084 45),Z6116,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6995,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z548,Z4496,Z7599,Z548⟩,⟨Z1440,Z5512,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6444,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3370,Z7165,Z3370,Z3370⟩⟩,⟨⟨Z787,Z4928,(R (R Z7741 u44 44) u104 104),Z787⟩,⟨Z1645,Z5619,Z1645,Z1645⟩,⟨(R u49 Z2525 49),Z6753,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3645,(R Z7319 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R Z7447 u80 80),(R u1 Z104 1)⟩,⟨Z1148,Z5216,Z7844,Z1148⟩,⟨Z1925,(R Z5797 u106 106),Z1925,Z1925⟩,⟨Z2797,(R (R Z6856 u44 44) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z380 72),(R Z4344 u106 106),Z7526,(R u72 Z380 72)⟩,⟨Z1357,Z5431,Z1357,Z1357⟩,⟨(R Z2162 u44 44),Z6212,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7052 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z567,Z4532,(R Z7622 u64 64),Z567⟩,⟨(R u29 Z1480 29),(R Z5534 u103 103),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2384 45),(R Z6544 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3432,(R Z7197 u80 80),Z3432,Z3432⟩⟩,⟨⟨Z901,Z4962,Z7761,Z901⟩,⟨Z1723,(R Z5656 u106 106),Z1723,Z1723⟩,⟨Z2574,Z6775,Z2574,Z2574⟩,⟨Z3704,(R Z7354 u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3764,Z7383,(R u1 Z12 1)⟩,⟨(R u20 Z992 20),Z4991,Z7792,(R u20 Z992 20)⟩,⟨Z1799,(R Z5688 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2617 113),Z6797,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4096 u106 106),(R (R (R Z7467 u64 64) u80 80) u104 104),(R u72 Z185 72)⟩,⟨(R u24 Z1203 24),Z5243,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1976 u104 104),Z5989,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u24 Z2853 24),(R Z6880 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z479,Z4422,(R Z7549 u44 44),Z479⟩,⟨Z1396,(R Z5457 u106 106),Z1396,Z1396⟩,⟨Z2239,(R Z6328 u80 80),Z2239,Z2239⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7093,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z606,Z4599,(R (R Z7705 u44 44) u104 104),Z606⟩,⟨(R u93 Z1527 93),(R Z5566 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z6613 u104 104),Z2473,Z2473⟩,⟨Z3550,(R (R Z7265 u44 44) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R (R Z7404 u44 44) u80 80),(R u65 Z34 65)⟩,⟨Z1042,(R Z5013 u103 103),(R Z7809 u104 104),Z1042⟩,⟨Z1831,(R (R Z5725 u103 103) u106 106),Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z6817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z276 72),Z4219,(R Z7484 u80 80),(R u72 Z276 72)⟩,⟨(R u93 Z1287 93),Z5268,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2036,Z6048,Z2036,Z2036⟩,⟨(R u113 Z2934 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,Z4449,Z7579,Z531⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5482 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 Z2302 45),Z6392,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3327,Z7140,Z3327,Z3327⟩⟩,⟨⟨Z724,(R Z4655 u106 106),Z7725,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5600 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2511 113),Z6673,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,(R (R Z7306 u64 64) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R Z7435 u80 80),(R u65 Z69 65)⟩,⟨Z1127,(R Z5038 u106 106),(R (R Z7829 u44 44) u64 64),Z1127⟩,⟨(R Z1867 u104 104),(R Z5763 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,Z6844,Z2772,Z2772⟩⟩,⟨⟨(R Z321 u8 8),Z4322,(R Z7514 u104 104),(R Z321 u8 8)⟩,⟨Z1337,Z5298,Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z6136,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R Z7009 u44 44) u104 104),Z2999,Z2999⟩⟩,⟨⟨Z555,Z4513,(R (R Z7605 u44 44) u104 104),Z555⟩,⟨(R Z1460 u84 84),Z5516,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2329,(R Z6504 u104 104),Z2329,Z2329⟩,⟨Z3382,Z7177,Z3382,Z3382⟩⟩,⟨⟨(R Z802 u8 8),Z4932,(R Z7746 u104 104),(R Z802 u8 8)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5626 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z6758,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3654,Z7330,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4067,(R Z7451 u80 80),(R u65 Z118 65)⟩,⟨Z1161,Z5223,(R Z7851 u64 64),Z1161⟩,⟨Z1937,Z5807,Z1937,Z1937⟩,⟨Z2817,(R Z6860 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4350,(R Z7532 u44 44),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1368,(R Z5435 u103 103),Z1368,Z1368⟩,⟨Z2205,(R Z6232 u64 64),Z2205,Z2205⟩,⟨(R Z3051 u127 127),(R Z7072 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z573,Z4540,(R Z7689 u104 104),Z573⟩,⟨(R u93 Z1486 93),Z5538,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6560,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3460,Z7206,Z3460,Z3460⟩⟩,⟨⟨(R Z930 u84 84),Z4969,(R (R Z7769 u44 44) u104 104),(R Z930 u84 84)⟩,⟨Z1735,Z5663,Z1735,Z1735⟩,⟨(R u49 Z2578 49),(R Z6779 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3712,(R Z7361 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7389,(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R Z4995 u106 106),(R (R Z7797 u44 44) u104 104),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1813 u103 103),Z5698,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6801,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4104,(R (R Z7471 u44 44) u80 80),(R u65 Z221 65)⟩,⟨(R u24 Z1210 24),(R Z5250 u103 103),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1987,(R Z6000 u104 104),Z1987,Z1987⟩,⟨Z2868,(R Z6931 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z491 78),Z4428,Z7553,(R u78 Z491 78)⟩,⟨Z1409,Z5464,Z1409,Z1409⟩,⟨Z2275,(R Z6340 u80 80),Z2275,Z2275⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7103,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z613 u80 80),Z4604,(R Z7709 u104 104),(R Z613 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5573,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6628 u64 64) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3566,(R (R Z7271 u64 64) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R Z7408 u80 80),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z5017,(R (R Z7814 u64 64) u104 104),(R u93 Z1076 93)⟩,⟨Z1846,(R Z5732 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2720 113),(R Z6832 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4227 u106 106),(R (R Z7488 u64 64) u80 80),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1304,Z5273,Z1304,Z1304⟩,⟨Z2044,(R Z6072 u104 104),Z2044,Z2044⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6956,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z539,Z4480,Z7588,Z539⟩,⟨(R u60 Z1426 60),(R Z5489 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6412,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3335,(R Z7147 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z748,Z4676,(R Z7732 u64 64),Z748⟩,⟨(R u93 Z1590 93),Z5604,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z6688 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3632,Z7311,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R Z7439 u80 80),(R u1 Z90 1)⟩,⟨Z1139,Z5208,Z7833,Z1139⟩,⟨(R u45 Z1873 45),(R Z5770 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2782 u126 126),(R Z6848 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z328 72),Z4328,Z7518,(R u72 Z328 72)⟩,⟨Z1347,Z5419,Z1347,Z1347⟩,⟨Z2144,Z6156,Z2144,Z2144⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7020 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z559,Z4519,(R (R Z7611 u64 64) u104 104),Z559⟩,⟨(R (R Z1464 u84 84) u124 124),Z5523,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),Z6520,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3388,Z7184,Z3388,Z3388⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4954,(R Z7750 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2551 113),(R Z6763 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3674,(R Z7345 u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4074,(R Z7455 u80 80),(R u65 Z128 65)⟩,⟨Z1187,(R Z5227 u103 103),Z1187,Z1187⟩,⟨Z1946,(R Z5823 u103 103),Z1946,Z1946⟩,⟨(R Z2836 u103 103),(R Z6865 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4356,Z7537,(R u1 Z408 1)⟩,⟨Z1380,Z5439,Z1380,Z1380⟩,⟨(R Z2212 u44 44),Z6272,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7080 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z582,(R Z4560 u103 103),Z7693,Z582⟩,⟨(R u93 Z1492 93),Z5545,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6572 u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3465,(R Z7240 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z934,Z4973,(R Z7774 u104 104),Z934⟩,⟨(R Z1759 u106 106),Z5667,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2588 49),(R Z6784 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3719,Z7366,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,Z7395,(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z5002,(R (R Z7801 u44 44) u104 104),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1818,Z5711,Z1818,Z1818⟩,⟨(R Z2675 u124 124),Z6807,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4196,(R Z7475 u80 80),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5254,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z1998,Z6012,Z1998,Z1998⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6936 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z509 u106 106),Z4436,Z7558,(R Z509 u106 106)⟩,⟨Z1413,Z5468,Z1413,Z1413⟩,⟨(R Z2290 u106 106),Z6360,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7121 u44 44),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4624 u103 103) u106 106),(R Z7714 u44 44),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1555 29),Z5589,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R Z6644 u44 44),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3575,Z7285,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7414 u80 80),(R u1 Z45 1)⟩,⟨Z1091,Z5024,(R Z7819 u44 44),Z1091⟩,⟨Z1853,Z5739,Z1853,Z1853⟩,⟨(R u62 Z2748 62),Z6836,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4235,(R Z7494 u44 44),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1322,Z5280,Z1322,Z1322⟩,⟨(R Z2053 u8 8),Z6088,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z2962 60),Z6989,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z544,Z4491,Z7592,Z544⟩,⟨(R u20 Z1430 20),Z5499,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2316 109),Z6428,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,(R Z7155 u44 44),Z3352,Z3352⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4924,Z7736,(R (R Z773 u77 77) u80 80)⟩,⟨(R u24 Z1614 24),Z5612,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u113 Z2519 113),Z6704,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,Z7315,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3886,(R (R Z7443 u64 64) u80 80),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z5212,Z7838,(R Z1144 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5790 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2786 u126 126),Z6852,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u72 Z334 72),Z4336,Z7522,(R u72 Z334 72)⟩,⟨Z1353,(R Z5423 u103 103),Z1353,Z1353⟩,⟨(R Z2158 u44 44),Z6180,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3018 63),(R Z7030 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z563,(R Z4527 u106 106),(R Z7616 u44 44),Z563⟩,⟨(R u29 Z1471 29),Z5527,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6536,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3422,(R Z7191 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4958 u103 103),Z7756,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),Z6770,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3684,Z7350,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,Z4081,(R Z7459 u80 80),Z141⟩,⟨Z1193,Z5231,Z1193,Z1193⟩,⟨Z1960,(R Z5843 u106 106),Z1960,Z1960⟩,⟨Z2840,Z6871,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z441 65),Z4378,(R Z7541 u104 104),(R u65 Z441 65)⟩,⟨Z1384,(R Z5446 u103 103),Z1384,Z1384⟩,⟨Z2220,(R Z6296 u80 80),Z2220,Z2220⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7085,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z591 u44 44),Z4570,(R Z7697 u104 104),(R Z591 u44 44)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5552 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,Z6584,Z2435,Z2435⟩,⟨Z3496,Z7248,Z3496,Z3496⟩⟩,⟨⟨Z979,Z4980,(R Z7778 u44 44),Z979⟩,⟨(R Z1763 u106 106),Z5674,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2603 113),(R Z6788 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3737,(R Z7372 u104 104),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R Z7380 u44 44),(R u1 Z4 1)⟩,⟨(R Z986 u84 84),Z4985,(R Z7786 u64 64),(R Z986 u84 84)⟩,⟨Z1788,(R Z5682 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2614 113),Z6793,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4091 u103 103),(R (R Z7464 u80 80) u104 104),(R u72 Z174 72)⟩,⟨(R Z1198 u88 88),(R Z5239 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1973 u104 104),Z5976,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u24 Z2847 24),Z6876,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z469,Z4400,(R Z7546 u44 44),Z469⟩,⟨Z1393,Z5454,Z1393,Z1393⟩,⟨Z2236,(R Z6316 u80 80),Z2236,Z2236⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7090,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z600,(R Z4592 u103 103),Z7702,Z600⟩,⟨(R u29 Z1505 29),(R Z5560 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6604 u44 44) u104 104),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3506,Z7259,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,(R Z7401 u80 80),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5007,(R Z7806 u104 104),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1825,Z5719,Z1825,Z1825⟩,⟨Z2681,Z6812,Z2681,Z2681⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4211,(R Z7480 u80 80),(R (R Z271 u8 8) u14 14)⟩,⟨Z1278,Z5262,Z1278,Z1278⟩,⟨Z2032,Z6032,Z2032,Z2032⟩,⟨(R u113 Z2921 113),(R Z6941 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,(R Z4444 u106 106),Z7564,Z519⟩,⟨Z1419,Z5476,Z1419,Z1419⟩,⟨(R u45 Z2297 45),Z6380,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3318,Z7131,Z3318,Z3318⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4636 u103 103),Z7719,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5594,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2508 113),Z6664,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7301 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R Z7419 u80 80),(R u65 Z66 65)⟩,⟨(R u24 Z1108 24),(R Z5032 u103 103),(R Z7825 u44 44),(R u24 Z1108 24)⟩,⟨Z1864,Z5757,Z1864,Z1864⟩,⟨Z2757,(R Z6841 u44 44),Z2757,Z2757⟩⟩,⟨⟨Z300,Z4318,(R Z7500 u64 64),Z300⟩,⟨Z1333,(R Z5288 u103 103),Z1333,Z1333⟩,⟨(R u45 Z2089 45),Z6120,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7000 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z550,Z4497,Z7601,Z550⟩,⟨Z1442,(R Z5513 u103 103),Z1442,Z1442⟩,⟨(R u109 Z2323 109),(R Z6448 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3372,(R Z7166 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z796,(R Z4929 u103 103),(R Z7742 u104 104),Z796⟩,⟨(R (R Z1653 u80 80) u88 88),Z5620,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z6755,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3647,Z7323,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R Z7448 u80 80),(R u65 Z115 65)⟩,⟨(R u24 Z1154 24),Z5217,(R Z7845 u64 64),(R u24 Z1154 24)⟩,⟨Z1927,(R Z5798 u106 106),Z1927,Z1927⟩,⟨(R u63 Z2801 63),(R Z6857 u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4346,Z7528,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1358,Z5432,Z1358,Z1358⟩,⟨Z2189,Z6216,Z2189,Z2189⟩,⟨(R (R Z3048 u124 124) u127 127),Z7054,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4535,Z7625,Z568⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5535 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6548,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3433,(R Z7198 u80 80),Z3433,Z3433⟩⟩,⟨⟨Z908,Z4966,(R Z7762 u64 64),Z908⟩,⟨Z1729,Z5657,Z1729,Z1729⟩,⟨Z2575,Z6776,Z2575,Z2575⟩,⟨Z3707,Z7356,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,Z7385,(R u1 Z18 1)⟩,⟨(R u20 Z993 20),Z4992,Z7794,(R u20 Z993 20)⟩,⟨Z1800,(R Z5689 u106 106),Z1800,Z1800⟩,⟨Z2626,(R Z6798 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R Z191 u84 84),Z4099,(R (R Z7468 u44 44) u80 80),(R Z191 u84 84)⟩,⟨(R u24 Z1205 24),Z5247,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1978,Z5992,Z1978,Z1978⟩,⟨(R u24 Z2856 24),Z6881,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z483,Z4424,(R Z7550 u44 44),Z483⟩,⟨Z1406,Z5458,Z1406,Z1406⟩,⟨Z2240,(R Z6332 u80 80),Z2240,Z2240⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7094 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z607,Z4600,(R Z7706 u104 104),Z607⟩,⟨(R u93 Z1528 93),(R Z5567 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),(R Z6616 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3561,(R Z7266 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7405 u80 80),Z35⟩,⟨(R u29 Z1044 29),(R Z5014 u106 106),(R Z7810 u104 104),(R u29 Z1044 29)⟩,⟨Z1834,(R Z5726 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2713 113),Z6829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4220,(R (R Z7485 u64 64) u80 80),(R u72 Z277 72)⟩,⟨(R u93 Z1292 93),(R Z5269 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨(R u113 Z2939 113),Z6948,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z533,Z4451,Z7582,Z533⟩,⟨(R u60 Z1423 60),(R Z5483 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2303 45),Z6396,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3328,(R Z7144 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z729,(R Z4656 u106 106),(R Z7729 u64 64),Z729⟩,⟨(R u93 Z1580 93),(R Z5601 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6676,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,Z7307,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R (R Z7436 u80 80) u104 104),(R u65 Z70 65)⟩,⟨Z1128,Z5042,(R Z7830 u44 44),Z1128⟩,⟨(R Z1869 u104 104),(R Z5764 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,Z6845,Z2773,Z2773⟩⟩,⟨⟨(R Z323 u8 8),Z4324,(R Z7515 u44 44),(R Z323 u8 8)⟩,⟨Z1341,Z5299,Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z6140 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7011 u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z556,Z4515,(R Z7606 u104 104),Z556⟩,⟨(R (R Z1461 u84 84) u124 124),Z5517,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R Z6508 u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4933,(R (R Z7747 u64 64) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5627 u103 103),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6759,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3656,(R Z7331 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4068,(R (R Z7452 u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1167,Z5224,(R Z7852 u64 64),Z1167⟩,⟨Z1940,(R (R Z5817 u103 103) u106 106),Z1940,Z1940⟩,⟨Z2820,(R Z6861 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4351,Z7533,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1370,(R Z5436 u106 106),Z1370,Z1370⟩,⟨Z2209,(R Z6236 u80 80),Z2209,Z2209⟩,⟨(R u60 Z3054 60),(R (R Z7074 u80 80) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z576,Z4554,(R Z7690 u44 44),Z576⟩,⟨(R u93 Z1488 93),Z5542,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6564,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R Z7207 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R Z931 u84 84),Z4970,(R Z7770 u104 104),(R Z931 u84 84)⟩,⟨Z1736,(R Z5664 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2579 49),(R Z6780 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3713,(R Z7362 u104 104),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z7390,(R u65 Z22 65)⟩,⟨(R u20 Z997 20),Z4996,(R (R Z7798 u44 44) u104 104),(R u20 Z997 20)⟩,⟨(R Z1814 u103 103),Z5708,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6803,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4108,(R (R Z7472 u44 44) u80 80),(R u65 Z226 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5251 u106 106),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1989,(R Z6001 u44 44),Z1989,Z1989⟩,⟨Z2871,(R Z6932 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z496 78),Z4432,Z7554,(R u78 Z496 78)⟩,⟨Z1410,(R Z5465 u103 103),Z1410,Z1410⟩,⟨Z2277,(R Z6344 u80 80),Z2277,Z2277⟩,⟨Z3310,(R Z7106 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z616 u80 80),Z4607,(R Z7710 u104 104),(R Z616 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5577,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6632 u44 44),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3569,Z7278,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R Z7409 u80 80),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R Z5021 u103 103),(R (R Z7816 u64 64) u104 104),(R u93 Z1077 93)⟩,⟨Z1847,(R Z5733 u106 106),Z1847,Z1847⟩,⟨Z2734,Z6833,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z285 72),(R Z4228 u106 106),Z7490,(R u72 Z285 72)⟩,⟨Z1307,(R Z5277 u103 103),Z1307,Z1307⟩,⟨Z2047,(R Z6076 u44 44),Z2047,Z2047⟩,⟨(R u62 Z2952 62),Z6982,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z541,(R Z4484 u103 103),(R Z7589 u104 104),Z541⟩,⟨(R u20 Z1427 20),(R Z5490 u106 106),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3339,(R Z7148 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z750,Z4693,(R Z7733 u104 104),Z750⟩,⟨(R u93 Z1591 93),Z5608,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2516 113),Z6692,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3633,(R Z7312 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R Z7440 u80 80),(R u1 Z91 1)⟩,⟨Z1140,Z5209,Z7834,Z1140⟩,⟨(R u45 Z1879 45),Z5774,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2783,(R Z6849 u44 44),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z329 72),Z4332,Z7519,(R u72 Z329 72)⟩,⟨Z1348,Z5420,Z1348,Z1348⟩,⟨Z2145,Z6160,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7022,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z560,Z4520,(R Z7612 u44 44),Z560⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5524 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6524,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3390,Z7185,Z3390,Z3390⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4955,(R Z7751 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5634 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6764 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3675,(R Z7346 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R Z7456 u80 80),(R u65 Z129 65)⟩,⟨Z1190,(R Z5228 u106 106),Z1190,Z1190⟩,⟨Z1948,(R Z5824 u103 103),Z1948,Z1948⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6868 u44 44) u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4370,(R Z7538 u64 64),(R u1 Z421 1)⟩,⟨Z1381,Z5443,Z1381,Z1381⟩,⟨Z2217,Z6276,Z2217,Z2217⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7081 u64 64) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4563 u106 106),Z7694,(R Z588 u44 44)⟩,⟨(R u93 Z1493 93),Z5546,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),(R Z6573 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3469,(R Z7241 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z936,Z4974,(R (R Z7775 u64 64) u104 104),Z936⟩,⟨(R Z1760 u106 106),Z5668,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2589 49),(R (R Z6785 u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3722,(R Z7369 u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R Z7396 u64 64),(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z5003,(R (R (R Z7802 u44 44) u64 64) u104 104),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1819,Z5712,Z1819,Z1819⟩,⟨(R (R Z2676 u84 84) u124 124),Z6808,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z4198,(R Z7476 u80 80),(R Z244 u77 77)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5258,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z1999,Z6016,Z1999,Z1999⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6937 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z512,(R Z4439 u103 103),Z7559,Z512⟩,⟨Z1414,Z5469,Z1414,Z1414⟩,⟨(R (R Z2291 u106 106) u124 124),Z6364,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7124,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4627 u103 103),(R Z7715 u44 44),(R u78 Z714 78)⟩,⟨(R u29 Z1556 29),(R Z5590 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2498 49),(R Z6648 u44 44),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3578,(R Z7296 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R (R Z7415 u80 80) u104 104),(R u65 Z62 65)⟩,⟨Z1095,Z5025,(R Z7820 u44 44),Z1095⟩,⟨Z1854,Z5743,Z1854,Z1854⟩,⟨(R u62 Z2749 62),Z6837,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u72 Z289 72),Z4236,Z7495,(R u72 Z289 72)⟩,⟨Z1323,Z5281,Z1323,Z1323⟩,⟨(R Z2055 u8 8),Z6092,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u62 Z2965 62),(R Z6991 u64 64),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z545,Z4492,Z7595,Z545⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5509,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u109 Z2318 109),Z6432,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4925,Z7738,(R (R Z774 u77 77) u80 80)⟩,⟨(R u24 Z1623 24),Z5613,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2521 113),(R Z6708 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,Z7316,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3946 u106 106),(R Z7444 u80 80),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z5213,(R Z7839 u64 64),(R Z1145 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5791 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,Z6853,Z2787,Z2787⟩⟩,⟨⟨Z340,(R Z4339 u103 103),(R Z7523 u104 104),Z340⟩,⟨Z1354,(R Z5424 u106 106),Z1354,Z1354⟩,⟨(R Z2159 u44 44),Z6184,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3041,(R Z7033 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z564,(R Z4528 u106 106),(R (R Z7617 u44 44) u64 64),Z564⟩,⟨(R u29 Z1473 29),Z5528,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6537 u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3424,(R Z7193 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z883,(R Z4959 u106 106),Z7757,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5653,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6771 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3689,Z7351,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4083,(R (R Z7460 u64 64) u80 80),(R u20 Z149 20)⟩,⟨Z1194,Z5235,Z1194,Z1194⟩,⟨Z1968,Z5853,Z1968,Z1968⟩,⟨Z2841,Z6872,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z446 65),Z4384,(R Z7542 u104 104),(R u65 Z446 65)⟩,⟨Z1385,(R Z5447 u106 106),Z1385,Z1385⟩,⟨Z2223,(R Z6300 u80 80),Z2223,Z2223⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7086,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z593,Z4572,(R Z7698 u44 44),Z593⟩,⟨Z1500,Z5553,Z1500,Z1500⟩,⟨Z2444,Z6588,Z2444,Z2444⟩,⟨Z3498,(R Z7249 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z980,Z4981,(R Z7779 u44 44),Z980⟩,⟨Z1765,Z5675,Z1765,Z1765⟩,⟨(R u113 Z2604 113),(R Z6789 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3739,(R Z7375 u104 104),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R Z7381 u44 44),(R u1 Z6 1)⟩,⟨Z988,Z4986,Z7788,Z988⟩,⟨Z1789,(R Z5683 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2615 113),Z6795,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z178 72),(R Z4092 u103 103),(R (R Z7465 u80 80) u104 104),(R u72 Z178 72)⟩,⟨(R Z1199 u88 88),(R Z5240 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1974 u104 104),Z5980,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u24 Z2850 24),(R Z6877 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z474,Z4403,(R Z7547 u44 44),Z474⟩,⟨Z1394,Z5455,Z1394,Z1394⟩,⟨Z2237,(R (R Z6320 u80 80) u104 104),Z2237,Z2237⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7091,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z601,(R Z4595 u106 106),Z7703,Z601⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5561 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2461 u44 44) u64 64),(R Z6608 u104 104),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3531,Z7260,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R Z7402 u80 80),(R u65 Z31 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z5008,(R (R Z7807 u64 64) u104 104),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R u49 Z2682 49),Z6813,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4212,(R Z7481 u80 80),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1281 93),Z5263,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2033,Z6036,Z2033,Z2033⟩,⟨(R u113 Z2927 113),(R Z6942 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z522,Z4447,(R Z7565 u64 64),Z522⟩,⟨(R u60 Z1420 60),Z5477,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2298 45),Z6384,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4651 u106 106),Z7720,(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1567 29),Z5598,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z6668,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,(R Z7303 u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R Z7421 u80 80),(R u65 Z67 65)⟩,⟨(R u24 Z1111 24),(R Z5036 u106 106),(R (R Z7826 u44 44) u64 64),(R u24 Z1111 24)⟩,⟨(R Z1865 u104 104),(R (R Z5761 u103 103) u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2763,Z6842,Z2763,Z2763⟩⟩,⟨⟨Z315,Z4319,Z7512,Z315⟩,⟨Z1335,(R Z5293 u106 106),Z1335,Z1335⟩,⟨(R u45 Z2090 45),Z6128,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2997 u106 106) u126 126),Z7004,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z551,Z4498,Z7603,Z551⟩,⟨Z1445,(R Z5514 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6496,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,(R Z7172 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4930 u106 106),(R Z7743 u104 104),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1654 u88 88),Z5621,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),(R Z6756 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,(R Z7324 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4064,(R Z7449 u80 80),(R u65 Z116 65)⟩,⟨(R u24 Z1155 24),Z5218,(R Z7847 u64 64),(R u24 Z1155 24)⟩,⟨Z1930,Z5802,Z1930,Z1930⟩,⟨(R u63 Z2807 63),(R Z6858 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4347,(R Z7530 u64 64),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1359,Z5433,Z1359,Z1359⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨(R Z3049 u124 124),(R Z7067 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z570,Z4536,Z7630,Z570⟩,⟨(R u93 Z1484 93),Z5536,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2386 45),Z6552,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3434,(R Z7200 u80 80),Z3434,Z3434⟩⟩,⟨⟨Z926,Z4967,(R Z7765 u64 64),Z926⟩,⟨Z1730,Z5658,Z1730,Z1730⟩,⟨(R u49 Z2576 49),Z6777,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3708,Z7357,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,(R Z7387 u64 64),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z4993,(R Z7795 u64 64),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1811,Z5693,Z1811,Z1811⟩,⟨Z2628,(R Z6799 u44 44),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R (R Z7469 u44 44) u80 80),(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5248,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1983,Z5993,Z1983,Z1983⟩,⟨(R u24 Z2859 24),(R Z6882 u64 64),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u78 Z486 78),Z4426,(R (R Z7551 u44 44) u64 64),(R u78 Z486 78)⟩,⟨Z1407,Z5459,Z1407,Z1407⟩,⟨Z2241,(R Z6333 u80 80),Z2241,Z2241⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7098,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z611,Z4602,(R Z7707 u104 104),Z611⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5568 u106 106),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6620 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3563,(R Z7267 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7406 u80 80),(R u1 Z36 1)⟩,⟨(R u29 Z1050 29),Z5015,(R (R Z7811 u64 64) u104 104),(R u29 Z1050 29)⟩,⟨Z1837,(R Z5727 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6830,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4223 u103 103),(R Z7486 u80 80),(R u78 Z281 78)⟩,⟨(R u93 Z1293 93),(R Z5270 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z6060,Z2041,Z2041⟩,⟨Z2942,(R Z6951 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z534,Z4452,Z7583,Z534⟩,⟨(R u20 Z1424 20),(R Z5484 u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2305 45),(R Z6400 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3331,(R (R Z7145 u44 44) u104 104),Z3331,Z3331⟩⟩,⟨⟨Z746,(R Z4659 u106 106),Z7730,Z746⟩,⟨(R u93 Z1581 93),Z5602,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z6680,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3619,Z7309,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R (R Z7437 u44 44) u80 80),(R u65 Z71 65)⟩,⟨Z1131,Z5043,(R (R Z7831 u44 44) u64 64),Z1131⟩,⟨(R Z1870 u104 104),(R Z5768 u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2776,Z6846,Z2776,Z2776⟩⟩,⟨⟨(R Z324 u8 8),Z4326,Z7516,(R Z324 u8 8)⟩,⟨Z1344,Z5303,Z1344,Z1344⟩,⟨(R u109 Z2128 109),Z6148,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3002 60),(R Z7017 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z557,Z4516,(R Z7607 u104 104),Z557⟩,⟨(R Z1462 u124 124),Z5521,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2331 45),Z6512,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3385,(R Z7180 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4952,(R Z7748 u44 44),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5628 u103 103),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),Z6760,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3671,Z7343,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4071,(R (R Z7453 u80 80) u104 104),(R u65 Z126 65)⟩,⟨Z1174,Z5225,Z1174,Z1174⟩,⟨Z1943,(R (R Z5818 u103 103) u106 106),Z1943,Z1943⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6862 u64 64) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4352,Z7535,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1374,Z5437,Z1374,Z1374⟩,⟨(R Z2210 u44 44),Z6240,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3056 60),(R (R Z7075 u44 44) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z577,Z4555,Z7691,Z577⟩,⟨(R u93 Z1489 93),(R Z5543 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6565 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3463,Z7209,Z3463,Z3463⟩⟩,⟨⟨(R Z932 u84 84),(R Z4971 u103 103),(R Z7771 u104 104),(R Z932 u84 84)⟩,⟨Z1737,(R Z5665 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2586 49),(R Z6782 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3716,Z7364,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R Z7391 u64 64),(R u65 Z23 65)⟩,⟨(R u20 Z999 20),Z4997,(R (R Z7799 u44 44) u104 104),(R u20 Z999 20)⟩,⟨Z1815,(R Z5709 u103 103),Z1815,Z1815⟩,⟨Z2660,Z6804,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z227 65),Z4194,(R (R (R Z7473 u44 44) u64 64) u80 80),(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5252,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z1993,(R Z6004 u44 44),Z1993,Z1993⟩,⟨Z2877,(R Z6933 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z497 78),Z4434,Z7555,(R u78 Z497 78)⟩,⟨Z1411,(R Z5466 u106 106),Z1411,Z1411⟩,⟨Z2286,(R (R Z6348 u64 64) u80 80),Z2286,Z2286⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7119,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R Z617 u80 80),Z4608,(R (R Z7711 u64 64) u104 104),(R Z617 u80 80)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6636 u44 44),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3570,(R Z7282 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7410 u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),(R Z5022 u106 106),(R (R Z7817 u64 64) u104 104),(R u93 Z1082 93)⟩,⟨Z1848,(R Z5734 u106 106),Z1848,Z1848⟩,⟨(R u62 Z2742 62),Z6834,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u72 Z286 72),Z4231,Z7492,(R u72 Z286 72)⟩,⟨Z1315,(R Z5278 u106 106),Z1315,Z1315⟩,⟨Z2051,Z6080,Z2051,Z2051⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6984 u104 104),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z542,(R Z4487 u106 106),(R Z7590 u44 44),Z542⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5494,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2314 109),(R Z6420 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3341,(R (R Z7151 u64 64) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4922,(R Z7734 u44 44),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R Z5609 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6696,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3635,(R Z7313 u44 44),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R Z7441 u80 80),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z5210,Z7835,(R Z1142 u88 88)⟩,⟨(R u45 Z1880 45),Z5775,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2784 u126 126),Z6850,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u72 Z331 72),Z4334,Z7520,(R u72 Z331 72)⟩,⟨Z1349,Z5421,Z1349,Z1349⟩,⟨Z2156,Z6164,Z2156,Z2156⟩,⟨(R u60 Z3007 60),Z7028,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z561,(R Z4524 u103 103),(R Z7613 u44 44),Z561⟩,⟨(R u29 Z1468 29),(R Z5525 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6532 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3413,(R Z7187 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4956,(R Z7752 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5638,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),Z6768,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3677,Z7348,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R Z7457 u80 80),(R u65 Z130 65)⟩,⟨Z1191,Z5229,Z1191,Z1191⟩,⟨Z1949,(R Z5828 u103 103),Z1949,Z1949⟩,⟨(R (R Z2838 u103 103) u127 127),Z6869,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4371,(R (R Z7539 u44 44) u104 104),(R u65 Z434 65)⟩,⟨Z1382,Z5444,Z1382,Z1382⟩,⟨Z2218,Z6280,Z2218,Z2218⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7082,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4564 u106 106),Z7695,(R Z589 u44 44)⟩,⟨(R u93 Z1495 93),Z5547,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),(R Z6576 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3471,Z7243,Z3471,Z3471⟩⟩,⟨⟨(R u20 Z941 20),Z4975,(R Z7776 u44 44),(R u20 Z941 20)⟩,⟨Z1761,(R Z5672 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2591 49),(R (R Z6786 u44 44) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3733,(R (R Z7370 u44 44) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R Z7397 u64 64),(R u65 Z27 65)⟩,⟨(R u20 Z1003 20),(R Z5004 u103 103),(R Z7803 u104 104),(R u20 Z1003 20)⟩,⟨Z1821,Z5713,Z1821,Z1821⟩,⟨(R (R Z2678 u84 84) u124 124),Z6809,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,Z4203,(R Z7477 u80 80),Z247⟩,⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z2001,Z6020,Z2001,Z2001⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6938 u80 80) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z513,(R Z4440 u103 103),(R Z7560 u64 64),Z513⟩,⟨Z1416,(R Z5473 u103 103),Z1416,Z1416⟩,⟨(R (R Z2292 u106 106) u124 124),Z6368,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7125,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4628 u103 103),(R Z7716 u44 44),(R u78 Z715 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5591 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2505 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,(R Z7298 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R (R Z7416 u44 44) u80 80),(R u65 Z63 65)⟩,⟨(R u24 Z1096 24),(R (R Z5029 u103 103) u106 106),(R Z7821 u44 44),(R u24 Z1096 24)⟩,⟨Z1858,(R Z5753 u103 103),Z1858,Z1858⟩,⟨Z2750,(R Z6838 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z290 78),Z4239,Z7496,(R u78 Z290 78)⟩,⟨Z1327,(R (R Z5285 u103 103) u106 106),Z1327,Z1327⟩,⟨(R Z2056 u8 8),Z6096,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6992,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z546,Z4493,(R Z7597 u104 104),Z546⟩,⟨(R u60 Z1432 60),Z5510,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z7162 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z783,Z4926,Z7739,Z783⟩,⟨(R Z1629 u64 64),(R Z5617 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2522,(R Z6712 u64 64),Z2522,Z2522⟩,⟨Z3642,Z7317,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4055,(R (R Z7445 u80 80) u104 104),(R u1 Z102 1)⟩,⟨Z1146,(R Z5214 u103 103),(R Z7841 u64 64),Z1146⟩,⟨(R Z1920 u103 103),(R Z5792 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2795 63),Z6854,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z343,(R Z4340 u103 103),(R Z7524 u44 44),Z343⟩,⟨Z1355,Z5425,Z1355,Z1355⟩,⟨(R Z2160 u44 44),Z6192,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3045,(R Z7035 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z565,Z4530,Z7618,Z565⟩,⟨(R u29 Z1475 29),Z5532,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2382,(R Z6540 u104 104),Z2382,Z2382⟩,⟨Z3427,(R (R Z7194 u80 80) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u20 Z894 20),Z4960,(R Z7758 u64 64),(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5654,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6772 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3690,(R Z7352 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4084,(R (R (R Z7461 u44 44) u80 80) u104 104),(R u20 Z161 20)⟩,⟨(R Z1195 u88 88),Z5236,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨Z2843,(R Z6873 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z447 65),Z4387,(R Z7543 u104 104),(R u65 Z447 65)⟩,⟨Z1388,Z5448,Z1388,Z1388⟩,⟨Z2224,(R Z6309 u80 80),Z2224,Z2224⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7087 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z594,Z4574,Z7699,Z594⟩,⟨(R u29 Z1501 29),Z5554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6592,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3500,Z7251,Z3500,Z3500⟩⟩,⟨⟨(R Z983 u84 84),Z4982,(R Z7780 u44 44),(R Z983 u84 84)⟩,⟨Z1770,Z5676,Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z6790 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3756,(R (R Z7376 u64 64) u104 104),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R (R Z7382 u44 44) u64 64),(R u1 Z8 1)⟩,⟨(R u24 (R u20 Z990 20) 24),Z4987,Z7789,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1791,(R Z5687 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2616 113),Z6796,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4095 u106 106),(R (R Z7466 u80 80) u104 104),(R u72 Z180 72)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5242,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1975,Z5988,Z1975,Z1975⟩,⟨Z2852,Z6879,Z2852,Z2852⟩⟩,⟨⟨Z475,Z4404,(R Z7548 u44 44),Z475⟩,⟨Z1395,(R Z5456 u103 103),Z1395,Z1395⟩,⟨Z2238,(R (R Z6321 u44 44) u80 80),Z2238,Z2238⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7092,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z605,(R Z4596 u106 106),(R Z7704 u64 64),Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5562 u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2467,(R Z6612 u104 104),Z2467,Z2467⟩,⟨Z3540,(R Z7264 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7403 u80 80) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z1009 20),Z5012,(R Z7808 u104 104),(R u20 Z1009 20)⟩,⟨Z1830,Z5721,Z1830,Z1830⟩,⟨(R Z2705 u61 61),Z6815,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4216,(R (R Z7482 u64 64) u80 80),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1286 93),Z5264,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2035,(R Z6044 u80 80),Z2035,Z2035⟩,⟨(R u113 Z2933 113),(R Z6944 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z530,Z4448,Z7578,Z530⟩,⟨(R u20 Z1421 20),(R (R Z5481 u103 103) u106 106),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2301 45),Z6388,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3325,(R Z7136 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4652 u106 106),(R Z7722 u64 64),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5599,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2510 113),(R Z6672 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R Z7305 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R Z7434 u80 80),(R u65 Z68 65)⟩,⟨Z1120,(R Z5037 u106 106),(R Z7828 u44 44),Z1120⟩,⟨(R Z1866 u104 104),(R Z5762 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2764,Z6843,Z2764,Z2764⟩⟩,⟨⟨Z320,Z4320,Z7513,Z320⟩,⟨Z1336,(R Z5294 u106 106),Z1336,Z1336⟩,⟨Z2107,Z6132,Z2107,Z2107⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7008 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z554,Z4499,(R Z7604 u64 64),Z554⟩,⟨Z1451,Z5515,Z1451,Z1451⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6500,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3375,Z7174,Z3375,Z3375⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4931,(R Z7745 u104 104),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1655 u80 80),(R (R Z5625 u103 103) u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6757 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3651,Z7328,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4066,(R Z7450 u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z1158 24),Z5222,Z7849,(R u24 Z1158 24)⟩,⟨Z1936,Z5803,Z1936,Z1936⟩,⟨Z2810,(R Z6859 u104 104),Z2810,Z2810⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4348,(R Z7531 u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1360,Z5434,Z1360,Z1360⟩,⟨Z2204,Z6224,Z2204,Z2204⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7068 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z571,Z4538,Z7688,Z571⟩,⟨(R u93 Z1485 93),Z5537,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2393 45),Z6556,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3437,(R (R Z7201 u64 64) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z927,Z4968,(R Z7767 u64 64),Z927⟩,⟨Z1733,Z5659,Z1733,Z1733⟩,⟨(R u49 Z2577 49),(R Z6778 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3710,Z7360,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,Z7388,(R u65 Z20 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z4994 u103 103),(R Z7796 u64 64),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1812 u103 103),Z5694,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u60 Z2645 60),Z6800,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z218,Z4103,(R (R Z7470 u44 44) u80 80),Z218⟩,⟨(R u24 (R u20 Z1208 20) 24),Z5249,(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1984,Z5996,Z1984,Z1984⟩,⟨Z2867,(R Z6916 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z488,Z4427,Z7552,Z488⟩,⟨Z1408,Z5460,Z1408,Z1408⟩,⟨Z2273,(R Z6336 u80 80),Z2273,Z2273⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7099 u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4603,(R Z7708 u104 104),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z5572,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),(R Z6624 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3564,(R Z7268 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7407 u80 80),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),Z5016,(R Z7813 u104 104),(R u93 Z1070 93)⟩,⟨(R Z1839 u44 44),(R Z5728 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2719 113),(R Z6831 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4224 u103 103),(R (R Z7487 u64 64) u80 80),(R u78 Z282 78)⟩,⟨(R u93 Z1299 93),Z5272,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z6064,Z2042,Z2042⟩,⟨Z2946,(R Z6952 u44 44),Z2946,Z2946⟩⟩,⟨⟨Z536,Z4470,(R Z7587 u64 64),Z536⟩,⟨Z1425,(R Z5488 u106 106),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6408,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3333,(R Z7146 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z747,Z4675,(R Z7731 u64 64),Z747⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),Z6684,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3620,Z7310,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7438 u80 80),Z88⟩,⟨Z1138,Z5047,(R (R Z7832 u44 44) u64 64),Z1138⟩,⟨Z1871,(R Z5769 u106 106),Z1871,Z1871⟩,⟨(R Z2781 u126 126),(R Z6847 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z325 u8 8),Z4327,Z7517,(R Z325 u8 8)⟩,⟨Z1346,Z5418,Z1346,Z1346⟩,⟨(R Z2133 u106 106),Z6152,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7019 u44 44),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z558,Z4517,(R Z7608 u104 104),Z558⟩,⟨(R (R Z1463 u84 84) u124 124),Z5522,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6516,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3386,(R Z7181 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4953,(R Z7749 u44 44),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5632 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2550 113),Z6761,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3672,Z7344,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4072,(R (R Z7454 u44 44) u80 80),(R u65 Z127 65)⟩,⟨Z1186,Z5226,Z1186,Z1186⟩,⟨Z1945,(R (R Z5819 u103 103) u106 106),Z1945,Z1945⟩,⟨(R Z2835 u127 127),(R Z6863 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z406,Z4355,Z7536,Z406⟩,⟨Z1376,Z5438,Z1376,Z1376⟩,⟨(R Z2211 u44 44),Z6260,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3061 60),(R Z7078 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z579,Z4556,Z7692,Z579⟩,⟨(R u93 Z1490 93),(R Z5544 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2397 45),(R Z6568 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3464,Z7238,Z3464,Z3464⟩⟩,⟨⟨(R Z933 u84 84),(R Z4972 u106 106),(R Z7773 u104 104),(R Z933 u84 84)⟩,⟨Z1750,Z5666,Z1750,Z1750⟩,⟨(R u49 Z2587 49),(R Z6783 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3718,Z7365,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7394 u64 64),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4998,(R (R Z7800 u44 44) u104 104),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R Z1817 u103 103),(R Z5710 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2666,(R Z6805 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),Z4195,(R Z7474 u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z1216 24),Z5253,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1996,Z6008,Z1996,Z1996⟩,⟨(R Z2888 u88 88),(R Z6935 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 Z502 78),Z4435,(R Z7556 u64 64),(R u78 Z502 78)⟩,⟨Z1412,Z5467,Z1412,Z1412⟩,⟨(R (R Z2289 u106 106) u124 124),Z6352,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7120 u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4623 u103 103) u106 106),(R Z7712 u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z5588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z6640 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3572,Z7284,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7413 u80 80),(R u1 Z44 1)⟩,⟨(R u93 Z1083 93),Z5023,(R Z7818 u44 44),(R u93 Z1083 93)⟩,⟨Z1852,Z5738,Z1852,Z1852⟩,⟨(R u62 Z2743 62),Z6835,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4232,(R Z7493 u104 104),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1321,Z5279,Z1321,Z1321⟩,⟨(R Z2052 u8 8),Z6084,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u62 (R u60 Z2959 60) 62),Z6987,(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩⟩,⟨⟨Z543,(R Z4488 u106 106),Z7591,Z543⟩,⟨(R u60 Z1429 60),Z5495,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),(R Z6424 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R Z7152 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4923,Z7735,(R (R Z772 u77 77) u80 80)⟩,⟨Z1606,(R Z5610 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R Z6700 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3637,Z7314,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3885,(R Z7442 u80 80),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z5211,(R Z7836 u64 64),(R Z1143 u88 88)⟩,⟨(R u45 Z1886 45),Z5779,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2785 u126 126),Z6851,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z332 72),Z4335,(R Z7521 u64 64),(R u72 Z332 72)⟩,⟨Z1350,Z5422,Z1350,Z1350⟩,⟨(R Z2157 u44 44),(R Z6168 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u60 Z3009 60),Z7029,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z562,(R Z4526 u106 106),(R Z7615 u44 44),Z562⟩,⟨(R u29 Z1469 29),Z5526,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6533,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,(R Z7188 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4957,Z7754,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5639,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2554 113),Z6769,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3680,Z7349,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z139,Z4080,(R Z7458 u80 80),Z139⟩,⟨Z1192,Z5230,Z1192,Z1192⟩,⟨Z1957,(R Z5839 u106 106),Z1957,Z1957⟩,⟨(R (R Z2839 u103 103) u127 127),Z6870,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R Z7540 u104 104),(R u65 Z440 65)⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨Z2219,Z6284,Z2219,Z2219⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7084,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z590 u44 44),Z4568,(R Z7696 u64 64),(R Z590 u44 44)⟩,⟨(R u93 Z1497 93),(R Z5551 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6580,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3472,Z7245,Z3472,Z3472⟩⟩,⟨⟨Z962,Z4979,(R Z7777 u44 44),Z962⟩,⟨(R Z1762 u106 106),(R Z5673 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2602 113),(R Z6787 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3735,(R Z7371 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7398 u80 80),(R u65 Z28 65)⟩,⟨(R u20 Z1005 20),(R Z5005 u106 106),(R Z7804 u104 104),(R u20 Z1005 20)⟩,⟨Z1822,(R Z5717 u103 103),Z1822,Z1822⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6810 u104 104),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z257,Z4204,(R (R Z7478 u64 64) u80 80),Z257⟩,⟨(R u29 Z1255 29),(R Z5260 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2003,Z6024,Z2003,Z2003⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6939 u44 44) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z517,(R Z4442 u106 106),Z7561,Z517⟩,⟨(R u60 Z1417 60),(R Z5474 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2293 u124 124),(R Z6372 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7127 u64 64),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4631 u103 103),(R (R Z7717 u44 44) u64 64),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1564 29),Z5592,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6656,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R (R Z7299 u80 80) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R Z7417 u80 80),(R u65 Z64 65)⟩,⟨Z1101,(R Z5030 u103 103),(R Z7823 u44 44),Z1101⟩,⟨Z1859,(R Z5754 u106 106),Z1859,Z1859⟩,⟨(R u62 Z2752 62),Z6839,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u78 Z291 78),Z4314,Z7498,(R u78 Z291 78)⟩,⟨Z1329,(R Z5286 u103 103),Z1329,Z1329⟩,⟨Z2083,(R Z6100 u64 64),Z2083,Z2083⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6994 u44 44),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z547,Z4495,(R Z7598 u44 44),Z547⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5511,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3368,Z7164,Z3368,Z3368⟩⟩,⟨⟨Z784,Z4927,(R Z7740 u64 64),Z784⟩,⟨Z1639,(R Z5618 u106 106),Z1639,Z1639⟩,⟨(R u49 Z2523 49),(R Z6749 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,Z7318,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4056,(R (R Z7446 u44 44) u80 80),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z5215 u106 106),(R Z7842 u64 64),(R Z1147 u88 88)⟩,⟨Z1924,(R Z5796 u106 106),Z1924,Z1924⟩,⟨(R u63 Z2796 63),(R Z6855 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4343 u106 106),Z7525,(R Z352 u103 103)⟩,⟨Z1356,Z5426,Z1356,Z1356⟩,⟨Z2161,(R Z6204 u104 104),Z2161,Z2161⟩,⟨(R (R Z3046 u124 124) u127 127),Z7039,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z566,Z4531,Z7620,Z566⟩,⟨(R u29 Z1477 29),Z5533,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),(R Z6541 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3428,(R (R Z7195 u44 44) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z900,Z4961,Z7760,Z900⟩,⟨Z1712,(R Z5655 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2558 113),Z6773,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3691,Z7353,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4087,(R (R Z7462 u80 80) u104 104),(R Z163 u8 8)⟩,⟨(R Z1196 u88 88),Z5237,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1971 u104 104),Z5960,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u24 Z2844 24),Z6874,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4395 u106 106),(R Z7544 u104 104),(R Z455 u77 77)⟩,⟨Z1391,Z5449,Z1391,Z1391⟩,⟨Z2225,(R Z6312 u80 80),Z2225,Z2225⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7088 u44 44),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z595,Z4576,Z7700,Z595⟩,⟨(R u29 Z1502 29),Z5555,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6596,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3501,(R Z7256 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z984 u84 84),(R Z4983 u103 103),Z7782,(R Z984 u84 84)⟩,⟨Z1786,(R (R Z5680 u103 103) u106 106),Z1786,Z1786⟩,⟨(R u113 Z2612 113),(R Z6791 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3758,(R Z7377 u44 44),Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38565 ok38565)
