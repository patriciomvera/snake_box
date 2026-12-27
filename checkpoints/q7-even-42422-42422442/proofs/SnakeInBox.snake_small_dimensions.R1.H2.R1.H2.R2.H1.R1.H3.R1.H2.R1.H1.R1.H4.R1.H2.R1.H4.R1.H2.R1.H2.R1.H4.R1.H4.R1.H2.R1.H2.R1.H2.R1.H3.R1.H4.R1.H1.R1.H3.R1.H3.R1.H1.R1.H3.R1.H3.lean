import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s18112 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1130500272888872972) (lf 57349) (lf 57349)) (node (lf 101166882275492) (lf 6125057704176870785044) (lf 101166882275492) (lf 101166882275492)) (lf 972895731106496662) (lf 3342703)) (node (node (lf 9740205143287027277828) (lf 16845832248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 64324987297813) (lf 13288210502) (lf 64324987297813) (lf 64324987297813)) (lf 7986815079) (lf 123158389964846)) (node (node (lf 97316511015049) (lf 1130522266879852612) (lf 97316511015049) (lf 97316511015049)) (lf 12953559221) (lf 2023543) (lf 123159664787472)) (node (node (lf 119307280507029) (lf 1107960283043332104) (lf 119307280507029) (lf 119307280507029)) (lf 48933166948361) (lf 3326247) (lf 123158993813580))) (node (node (node (lf 1089541) (lf 1130504671069667342) (lf 1089541) (lf 1089541)) (node (lf 1351139265060618276) (lf 7969732112650693017622) (lf 1351139265060618276) (lf 1351139265060618276)) (lf 1810587) (lf 3383707)) (node (node (lf 1140957189) (lf 828752501791981604) (lf 1140957189) (lf 1140957189)) (node (lf 65424767508503) (lf 17181868148) (lf 65424767508503) (lf 65424767508503)) (lf 197919140266084) (lf 123158187761728)) (node (node (lf 46732801187861) (lf 138004547862608) (lf 46732801187861) (lf 46732801187861)) (lf 1153027620231151800) (lf 140753999134904) (lf 7084360455804573614104)) (node (node (lf 103914386137229) (lf 118756651761676) (lf 103914386137229) (lf 103914386137229)) (lf 1663115) (lf 3211577) (lf 963880283500249140))) (node (node (node (lf 11074117765) (lf 1130500273425743892) (lf 11074117765) (lf 11074117765)) (node (lf 131403384938639) (lf 118758262374436) (lf 131403384938639) (lf 131403384938639)) (lf 942183) (lf 864780748853870616)) (node (node (lf 918820095555379332) (lf 137999850012710) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 35737953558553) (lf 828752498369429540) (lf 35737953558553) (lf 35737953558553)) (lf 15906676941) (lf 5756068777307456864272)) (node (node (lf 87421443301511) (lf 1130538762373087342) (lf 87421443301511) (lf 87421443301511)) (lf 125907840344261) (lf 3187075) (lf 123155503546392)) (node (node (lf 1351843) (lf 90169483231246) (lf 1351843) (lf 1351843)) (lf 1062962225558880396) (lf 3227973) (lf 117660629762112))) (node (node (node (lf 9597689991) (lf 1130500273559961622) (lf 9597689991) (lf 9597689991)) (node (lf 1581233) (lf 17181311024) (lf 1581233) (lf 1581233)) (lf 7047258181) (lf 123155771580444)) (node (node (lf 11745222791) (lf 1130538758212337712) (lf 11745222791) (lf 11745222791)) (node (lf 1515673) (lf 101162049732664) (lf 1515673) (lf 1515673)) (lf 17181819116) (lf 123155906691088)) (node (node (lf 7896026205551489900678) (lf 9127657480) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8486466154191170060422) (lf 3408153) (lf 963882480912924700)) (node (node (lf 10847144912192639614982) (lf 9076536752677232869390) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 14430134419) (lf 3318163) (lf 1130500272620437512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 972862741059141644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882259080) (lf 738671709728833556) (lf 101166882259080) (lf 101166882259080)) (lf 1777753) (lf 3252619)) (node (node (lf 10268778629) (lf 16846094424) (lf 10268778629) (lf 10268778629)) (node (lf 134702591025317) (lf 852048) (lf 134702591025317) (lf 134702591025317)) (lf 7449927719) (lf 900818886352986164)) (node (node (lf 96766755176584) (lf 1130537660042870852) (lf 96766755176584) (lf 96766755176584)) (lf 12953575599) (lf 16577650871) (lf 963856092365029400)) (node (node (lf 828746454143238280) (lf 81373255860236) (lf 828746454143238280) (lf 828746454143238280)) (lf 57729796874249) (lf 3506477) (lf 1008905284254859310))) (node (node (node (lf 4630585349) (lf 1130522263255973902) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 7305658333195195957270) (lf 1433647) (lf 1433647)) (lf 1126020867216195738) (lf 734172510832263184)) (node (node (lf 5167620109) (lf 1130512369127571492) (lf 5167620109) (lf 5167620109)) (node (lf 11437512781245968695334) (lf 7305658340891777351716) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 197919140249672) (lf 109956800512067)) (node (node (lf 86321931657349) (lf 138003205652568) (lf 86321931657349) (lf 86321931657349)) (lf 565315) (lf 2056435) (lf 1008905282778464280)) (node (node (lf 990895282651873428) (lf 6125057699778824273932) (lf 990895282651873428) (lf 990895282651873428)) (lf 59928820162573) (lf 3473723) (lf 117659824455732))) (node (node (node (lf 13221798021) (lf 1130512368053829652) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651726) (lf 134151425392676) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1876131) (lf 918817891968114712)) (node (node (lf 1215997189231337478) (lf 1130534359494672422) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12416639157) (lf 7969876235535350530084) (lf 12416639157) (lf 12416639157)) (lf 7449927727) (lf 7084234350616960499728)) (node (node (lf 118209782161559) (lf 81372987424776) (lf 118209782161559) (lf 118209782161559)) (lf 1026932878649893058) (lf 3318163) (lf 123155906789404)) (node (node (lf 1351717) (lf 108861181181966) (lf 1351717) (lf 1351717)) (lf 13624729743) (lf 3227975) (lf 123158724771912))) (node (node (node (lf 10134610055) (lf 1130512368188047382) (lf 10134610055) (lf 10134610055)) (node (lf 7717969971) (lf 12348883000) (lf 7717969971) (lf 7717969971)) (lf 7852564549) (lf 95668451655726)) (node (node (lf 44531361898509) (lf 1130522266074546232) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548467) (lf 972885278631592004) (lf 1548467) (lf 1548467)) (lf 7986913395) (lf 1008901983706660880)) (node (node (lf 31337759301653) (lf 7231952413996934955016) (lf 31337759301653) (lf 31337759301653)) (lf 57729259987013) (lf 3440925) (lf 123159664885788)) (node (node (lf 15503646887) (lf 6051207677487115059220) (lf 15503646887) (lf 15503646887)) (lf 64327403610133) (lf 3260771) (lf 137997836746760)))) (node (node (node (node (lf 1335429) (lf 1130534357749841932) (lf 1335429) (lf 1335429)) (node (lf 15771984011) (lf 90170020102166) (lf 15771984011) (lf 15771984011)) (lf 14564384921) (lf 3375485)) (node (node (lf 13490069641) (lf 16846274670) (lf 13490069641) (lf 13490069641)) (node (lf 9002857885867424759972) (lf 2097232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16577847527) (lf 123157382455348)) (node (node (lf 14161191059) (lf 138001997692998) (lf 14161191059) (lf 14161191059)) (lf 12819226783) (lf 16577896665) (lf 918821195603345432)) (node (node (lf 972878684850667656) (lf 6051207673089068548108) (lf 972878684850667656) (lf 972878684850667656)) (lf 119310502125705) (lf 3277107) (lf 963875885051019310))) (node (node (node (lf 2483200005) (lf 1130537656418992142) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 140747555340310) (lf 61026184060943) (lf 61026184060943)) (lf 123160135041180) (lf 864780748316999696)) (node (node (lf 86321394720901) (lf 1130534359360454692) (lf 86321394720901) (lf 86321394720901)) (node (lf 7010591510958326464662) (lf 7305703376888051138596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906726091) (lf 112155823800387)) (node (node (lf 6641530511650192507012) (lf 1130538760896692312) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1663171) (lf 3113068) (lf 864774696976515096)) (node (node (lf 855771350710796430) (lf 7969732107153134878732) (lf 855771350710796430) (lf 855771350710796430)) (lf 1495254455082844172) (lf 3408193) (lf 1008916279908171830))) (node (node (node (lf 2617319431) (lf 1130533258775068692) (lf 2617319431) (lf 2617319431)) (node (lf 3288719377) (lf 101166210285606) (lf 3288719377) (lf 3288719377)) (lf 1990891) (lf 810737553593761820)) (node (node (lf 9731956871) (lf 1130511270421233712) (lf 9731956871) (lf 9731956871)) (node (lf 1515703) (lf 8781623046772594769956) (lf 1515703) (lf 1515703)) (lf 1958119) (lf 1008889889078575120)) (node (node (lf 100615985488007) (lf 675614716265152520) (lf 100615985488007) (lf 100615985488007)) (lf 1026932878448541828) (lf 3178761) (lf 963869286773194780)) (node (node (lf 15369281669) (lf 130851414065166) (lf 15369281669) (lf 15369281669)) (lf 15973564558) (lf 3490125) (lf 15034138708))) (node (node (node (lf 13355901063) (lf 1130533258909286422) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 17181376568) (lf 16308936883) (lf 16308936883)) (lf 15906676933) (lf 10940039252)) (node (node (lf 26939175837705) (lf 1098979474550980664) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564843) (lf 972886378143219782) (lf 1564843) (lf 1564843)) (lf 9224480056519836713138) (lf 1008906381753237520)) (node (node (lf 31337759285257) (lf 7969876220142187741192) (lf 31337759285257) (lf 31337759285257)) (lf 44535120453641) (lf 3178789) (lf 900818892124389428)) (node (node (lf 11208532105) (lf 96766955749396) (lf 11208532105) (lf 11208532105)) (lf 12544308436063486509076) (lf 3211625) (lf 1130534357481406472)))) (node (node (node (node (lf 1204363) (lf 16845488142) (lf 1204363) (lf 1204363)) (node (lf 7315267621) (lf 6493992586751244533782) (lf 7315267621) (lf 7315267621)) (lf 1008925627905540248) (lf 3473789)) (node (node (lf 9597722763) (lf 2097403) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 2097256) (lf 1499191) (lf 1499191)) (lf 16577781927) (lf 900825489529700416)) (node (node (lf 15944596496389) (lf 1130538759688732742) (lf 15944596496389) (lf 15944596496389)) (lf 175926222979120) (lf 17248985305) (lf 7084333434206809341976)) (node (node (lf 1269899) (lf 101164465455116) (lf 1269899) (lf 1269899)) (lf 118760746303624) (lf 3522869) (lf 123156979941422))) (node (node (node (lf 10000343173) (lf 16845537300) (lf 10000343173) (lf 10000343173)) (node (lf 11142049619144025096206) (lf 101166076067876) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 17181712604) (lf 89620802109464)) (node (node (lf 702640716170477700) (lf 828753601303609382) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9076653869361651826838) (lf 1153018272636338212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 893035) (lf 15033720916)) (node (node (lf 810733705035423876) (lf 138005219033192) (lf 810733705035423876) (lf 810733705035423876)) (lf 97926681115943860034904130) (lf 2105537) (lf 918817892505059352)) (node (node (lf 303139) (lf 9002749775282748817420) (lf 303139) (lf 303139)) (lf 121509793800333) (lf 3522881) (lf 963880284305555520))) (node (node (node (lf 4764852231) (lf 16845553686) (lf 4764852231) (lf 4764852231)) (node (lf 1450159) (lf 101166881374256) (lf 1450159) (lf 1450159)) (lf 8929278100447367282850) (lf 918823944650850332)) (node (node (lf 96217938911371) (lf 138000521297968) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622745) (lf 6789194543922755797030) (lf 12416622745) (lf 12416622745)) (lf 17248936173) (lf 1008892088101863440)) (node (node (lf 6715326495144419672198) (lf 101164197019656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12027736542807803314182) (lf 3244303) (lf 1008911880116764700)) (node (node (lf 56628540203047) (lf 7231862345302922264590) (lf 56628540203047) (lf 56628540203047)) (lf 1513254010118275088) (lf 3342673) (lf 1130485978969063432))) (node (node (node (lf 40133852274697) (lf 11007123492) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 13154189380) (lf 64324987412517) (lf 64324987412517)) (lf 15369543845) (lf 810743601377476654)) (node (node (lf 10035244958226898321416) (lf 140749837656120) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 2056371) (lf 13724904574675183108148) (lf 1008916277358034960)) (node (node (lf 10330428896601853558792) (lf 7969885227341442498568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 48933703852101) (lf 3162407) (lf 123158188507200)) (node (node (lf 12416589989) (lf 9932963860) (lf 12416589989) (lf 12416589989)) (lf 135804250415255) (lf 3342697) (lf 10403020812))))) (node (node (node (node (node (lf 155653) (lf 1130504670935449612) (lf 155653) (lf 155653)) (node (lf 96768164659336) (lf 6493992585651732906004) (lf 96768164659336) (lf 96768164659336)) (lf 1108004270019068054) (lf 3482023)) (node (node (lf 9731907719) (lf 16845930564) (lf 9731907719) (lf 9731907719)) (node (lf 11363716797751741530148) (lf 118760544075846) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 7047274567) (lf 819754099167117364)) (node (node (lf 792713258540826760) (lf 138001863475268) (lf 792713258540826760) (lf 792713258540826760)) (lf 12953559197) (lf 7986896951) (lf 6420169582758764707864)) (node (node (lf 101715094462601) (lf 140746615816200) (lf 101715094462601) (lf 101715094462601)) (lf 57729259970569) (lf 3375405) (lf 14362591316))) (node (node (node (lf 872488965) (lf 1130511268139532302) (lf 872488965) (lf 872488965)) (node (lf 1351139265060618252) (lf 738672809240461334) (lf 1351139265060618252) (lf 1351139265060618252)) (lf 1728715) (lf 684626310546522128)) (node (node (lf 1946296333) (lf 1130504672546062372) (lf 1946296333) (lf 1946296333)) (node (lf 65424633258023) (lf 6494001601647080685604) (lf 65424633258023) (lf 65424633258023)) (lf 1621353597059760200) (lf 123158390112320)) (node (node (lf 86321931657363) (lf 138004682096720) (lf 86321931657363) (lf 86321931657363)) (lf 1153027620231151792) (lf 135256306548920) (lf 7379508360984463310872)) (node (node (lf 121506572181645) (lf 9396092940) (lf 121506572181645) (lf 121506572181645)) (lf 1679437) (lf 3277113) (lf 1008916279773954100))) (node (node (node (lf 13221601413) (lf 828747553519894548) (lf 13221601413) (lf 13221601413)) (node (lf 7010555477762724118670) (lf 11006705700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 106994141370981130044981282) (lf 900809545872900120)) (node (node (lf 1171471) (lf 1130522264866586662) (lf 1171471) (lf 1171471)) (node (lf 35737953542169) (lf 8781478931584518651940) (lf 35737953542169) (lf 35737953542169)) (lf 130307833233612) (lf 711652313672122384)) (node (node (lf 100615985504407) (lf 1130538762775740532) (lf 100615985504407) (lf 100615985504407)) (lf 112713432342661) (lf 3219847) (lf 123159664853016)) (node (node (lf 1368227) (lf 91268994875406) (lf 1368227) (lf 1368227)) (lf 1062970472097464460) (lf 3293509) (lf 123158187900992))) (node (node (node (lf 10134560903) (lf 828747553654112278) (lf 10134560903) (lf 10134560903)) (node (lf 1450129) (lf 107764488110136) (lf 1450129) (lf 1450129)) (lf 7047258149) (lf 123156242333724)) (node (node (lf 11745353871) (lf 1130511270958104632) (lf 11745353871) (lf 11745353871)) (node (lf 417835) (lf 972885277557784644) (lf 417835) (lf 417835)) (lf 15973843120) (lf 6715398548333900709904)) (node (node (lf 7896026205551422750854) (lf 129751499767816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1646665) (lf 3424537) (lf 1008918477186629660)) (node (node (lf 12282355879) (lf 1153011674090078222) (lf 12282355879) (lf 12282355879)) (lf 1089988771729391762) (lf 3514795) (lf 1130504670667014152)))) (node (node (node (node (lf 1106053) (lf 1130522263121756172) (lf 1106053) (lf 1106053)) (node (lf 385067) (lf 6789149498030877360148) (lf 385067) (lf 385067)) (lf 48933972287513) (lf 3449251)) (node (node (lf 13490004101) (lf 2056296) (lf 13490004101) (lf 13490004101)) (node (lf 134702859460757) (lf 15838576720) (lf 134702859460757) (lf 134702859460757)) (lf 7986798663) (lf 918833290969448500)) (node (node (lf 1204243) (lf 1130538759554515012) (lf 1204243) (lf 1204243)) (lf 12953575583) (lf 135805995245751) (lf 1008892088638734360)) (node (node (lf 972861642219094152) (lf 6051198665889813790732) (lf 972861642219094152) (lf 972861642219094152)) (lf 57730333745161) (lf 3359023) (lf 7379517380278345973806))) (node (node (node (lf 1409392645) (lf 137998239596558) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 882787995705966614) (lf 26941189349415) (lf 26941189349415)) (lf 15101305037) (lf 89620802043920)) (node (node (lf 86321394720907) (lf 1130522264732368932) (lf 86321394720907) (lf 86321394720907)) (node (lf 11437512781245968695318) (lf 7969741127546529169444) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 7449976939) (lf 117661167542344)) (node (node (lf 99516339658901) (lf 1130533263338471512) (lf 99516339658901) (lf 99516339658901)) (lf 581699) (lf 2056427) (lf 7084369463003828371480)) (node (node (lf 990895282651873420) (lf 6789140486433576091660) (lf 990895282651873420) (lf 990895282651873420)) (lf 59928551661581) (lf 3506491) (lf 123157382594612))) (node (node (node (lf 1105927) (lf 137998642053140) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715618958) (lf 135250937036836) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1925351) (lf 89620398899224)) (node (node (lf 87420906365067) (lf 1130537658029604902) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639157) (lf 7969885242734605287460) (lf 12416639157) (lf 12416639157)) (lf 1648378493627318318) (lf 7526956208386795044880)) (node (node (lf 100615985488019) (lf 6124994647185017716744) (lf 100615985488019) (lf 100615985488019)) (lf 918844288368394372) (lf 3350935) (lf 1008901984511967260)) (node (node (lf 10773348927598900822020) (lf 9530114062) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 16040648847) (lf 3293511) (lf 123159665246280))) (node (node (node (lf 11208351879) (lf 137998776270870) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 129754720993336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 7852564517) (lf 98966986539060)) (node (node (lf 26939175854089) (lf 138001058168888) (lf 26939175854089) (lf 26939175854089)) (node (lf 1548459) (lf 1107993268392362052) (lf 1548459) (lf 1548459)) (lf 7852679219) (lf 7379508356586416799760)) (node (node (lf 31337759301641) (lf 828737103596027912) (lf 31337759301641) (lf 31337759301641)) (lf 40136939708425) (lf 3473693) (lf 95668115505198)) (node (node (lf 8486322024707295297670) (lf 6789077440436839301140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 64327135043605) (lf 3309923) (lf 1130522262853320712)))) (node (node (node (node (lf 1138823) (lf 1130537656284774412) (lf 1138823) (lf 1138823)) (node (lf 7315218469) (lf 107762206408726) (lf 7315218469) (lf 7315218469)) (lf 15101272265) (lf 3391869)) (node (node (lf 13490135177) (lf 16375832692) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759956) (lf 14496366680) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16040911047) (lf 100066497560630)) (node (node (lf 14161207443) (lf 1130533262130511942) (lf 14161207443) (lf 14161207443)) (lf 864796144030826654) (lf 17249001689) (lf 117658348617752)) (node (node (lf 1286299) (lf 90169349013516) (lf 1286299) (lf 1286299)) (lf 119310502109321) (lf 3326259) (lf 1008911881324724270))) (node (node (node (lf 4630683653) (lf 1130538755930636302) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 140747555536918) (lf 25841409253391) (lf 25841409253391)) (lf 141302345474265) (lf 89619862028304)) (node (node (lf 112709673787525) (lf 1130537657895387172) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653869361651925158) (lf 7969786163542802956324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15906726059) (lf 123158993854540)) (node (node (lf 702645114753925252) (lf 138004547862632) (lf 702645114753925252) (lf 702645114753925252)) (lf 1728707) (lf 25502318700) (lf 963875883574624280)) (node (node (lf 87421510402190) (lf 738667311682322444) (lf 87421510402190) (lf 87421510402190)) (lf 12249124497688531337228) (lf 3440961) (lf 1008918478931460150))) (node (node (node (lf 4764803079) (lf 1130534358286712852) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622097) (lf 11140726822) (lf 35737416622097) (lf 35737416622097)) (lf 1925283) (lf 819744752848519196)) (node (node (lf 96217938927759) (lf 1130512369932877872) (lf 96217938927759) (lf 96217938927759)) (node (lf 106115288703129) (lf 9076770951952484466724) (lf 106115288703129) (lf 106115288703129)) (lf 16040911023) (lf 6641530507245635469328)) (node (node (lf 118208171532423) (lf 675614717875765256) (lf 118208171532423) (lf 118208171532423)) (lf 1630279) (lf 3211529) (lf 1008905283046899740)) (node (node (lf 1026919682161262724) (lf 134149948997646) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15973531790) (lf 3178833) (lf 1130480481410842632))) (node (node (node (lf 13356032135) (lf 1130534358420930582) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 108864805060676) (lf 12282388627) (lf 12282388627)) (lf 15906676901) (lf 14362632350)) (node (node (lf 44531361882121) (lf 1130537659237564472) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564827) (lf 118754235842640) (lf 1564827) (lf 1564827)) (lf 2007157) (lf 963875883037753360)) (node (node (lf 48929945329673) (lf 882780300735184904) (lf 48929945329673) (lf 48929945329673)) (lf 57730333745223) (lf 3195173) (lf 123157383200820)) (node (node (lf 12416589991) (lf 107762072190996) (lf 12416589991) (lf 12416589991)) (lf 119311441748119) (lf 3228009) (lf 1130537656016338952)))) (node (node (node (node (lf 1335435) (lf 1130493675953225742) (lf 1335435) (lf 1335435)) (node (lf 7315267597) (lf 6789140491931134230550) (lf 7315267597) (lf 7315267597)) (lf 1810643) (lf 3506557)) (node (node (lf 7453250302387237781643) (lf 747687708499165220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 134156257230956) (lf 31339772796967) (lf 31339772796967)) (lf 15503777959) (lf 918839888039215168)) (node (node (lf 29139004497941) (lf 140754334302278) (lf 29139004497941) (lf 29139004497941)) (lf 21475369016) (lf 17248985273) (lf 7527055291976643887128)) (node (node (lf 156132597465100) (lf 107761535320076) (lf 156132597465100) (lf 156132597465100)) (lf 118760746287240) (lf 3359031) (lf 123159665033262))) (node (node (node (lf 11074084997) (lf 1130493676355878932) (lf 11074084997) (lf 11074084997)) (node (lf 11142328842871013457958) (lf 107763145932836) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 17181712600) (lf 783715955561054232)) (node (node (lf 918813498284261508) (lf 1130504672680280102) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1515577) (lf 7231952429390097743908) (lf 1515577) (lf 1515577)) (lf 893029) (lf 15033073731)) (node (node (lf 1237015) (lf 1130534364192292972) (lf 1237015) (lf 1237015)) (lf 97926681079912863791333380) (lf 17248821441) (lf 963882480644489240)) (node (node (lf 319523) (lf 9076536751577721241612) (lf 319523) (lf 319523)) (lf 130305886822541) (lf 3547567) (lf 1008916280579260480))) (node (node (node (lf 2617434119) (lf 738675561106538518) (lf 2617434119) (lf 2617434119)) (node (lf 12953460911) (lf 11811815472) (lf 12953460911) (lf 12953460911)) (lf 1876069) (lf 918820090991370268)) (node (node (lf 10671480971) (lf 1130533260654116912) (lf 10671480971) (lf 10671480971)) (node (lf 12953526425) (lf 882802289357127728) (lf 12953526425) (lf 12953526425)) (lf 16040960177) (lf 900806796556959760)) (node (node (lf 7895918115861830975622) (lf 107761266884616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 14430052551) (lf 3408145) (lf 963880281889636380)) (node (node (lf 10846928735012479320070) (lf 7305649321597894688782) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 184723389906960) (lf 3424597) (lf 16845438984))) (node (node (node (lf 9740205138888510980100) (lf 16845668388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638464533) (lf 129755526299716) (lf 31339638464533) (lf 31339638464533)) (lf 1099008066820014244) (lf 864786796906020910)) (node (node (lf 10035389073414974177288) (lf 140754334187576) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 2056363) (lf 16443662517) (lf 963882480107618320)) (node (node (lf 10330573028832560971784) (lf 891787499989942280) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 57729796874309) (lf 3227943) (lf 123158725378120)) (node (node (lf 11879620745) (lf 129752305074196) (lf 11879620745) (lf 11879620745)) (lf 118211661586583) (lf 3506539) (lf 16845471756))))) (node (node (node (node (node (lf 286727) (lf 1130512367516958732) (lf 286727) (lf 286727)) (node (lf 101166211170440) (lf 6789140490831622602772) (lf 101166211170440) (lf 101166211170440)) (lf 1108004270018969750) (lf 3277173)) (node (node (lf 13490004103) (lf 16845946950) (lf 13490004103) (lf 13490004103)) (node (lf 11363716797751741530132) (lf 13288407110) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 7047274535) (lf 864790095440904244)) (node (node (lf 96766755192972) (lf 1130533261996294212) (lf 96766755192972) (lf 96766755192972)) (lf 12685058205) (lf 16577880279) (lf 7084252369413516525592)) (node (node (lf 119307280507017) (lf 972852293282758664) (lf 119307280507017) (lf 119307280507017)) (lf 57730333810761) (lf 3391789) (lf 15033679956))) (node (node (node (lf 1409359877) (lf 1130512367651176462) (lf 1409359877) (lf 1409359877)) (node (lf 1351139264657915916) (lf 8781388851895389683734) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 2056403) (lf 734170311808974864)) (node (node (lf 42333143965709) (lf 1130511269615927332) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633159703) (lf 6789149506826970382372) (lf 65424633159703) (lf 65424633159703)) (lf 1621353597059760200) (lf 918844286085726280)) (node (node (lf 99516071190675) (lf 138005084799056) (lf 99516071190675) (lf 99516071190675)) (lf 1153027620231119024) (lf 140753998905528) (lf 7527082313574408159256)) (node (node (lf 846763051944411276) (lf 134149814779916) (lf 846763051944411276) (lf 846763051944411276)) (lf 59928820162629) (lf 3359035) (lf 918833285667848244))) (node (node (node (lf 11074183301) (lf 1130504671472320532) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959783715651750) (lf 129753378816036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1892581) (lf 900803493190197272)) (node (node (lf 25839664226315) (lf 137999850209318) (lf 25839664226315) (lf 25839664226315)) (node (lf 1405154423445291032) (lf 9076626836764408348708) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1957999) (lf 6420151563962208682000)) (node (node (lf 118208171548823) (lf 76974940848136) (lf 118208171548823) (lf 118208171548823)) (lf 125907571875973) (lf 3260675) (lf 86871888265244)) (node (node (lf 1400995) (lf 96766553096206) (lf 1400995) (lf 1400995)) (lf 1062970472097415308) (lf 3342661) (lf 123159665180736))) (node (node (node (lf 11208302727) (lf 1130504671606538262) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 108863999754296) (lf 1466419) (lf 1466419)) (lf 7852630117) (lf 123155771842588)) (node (node (lf 6420178585566483398790) (lf 1130512370469748792) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 21072592938) (lf 107759119499332) (lf 21072592938) (lf 21072592938)) (lf 17181819056) (lf 7379481334988652527632)) (node (node (lf 1253401) (lf 134149546344456) (lf 1253401) (lf 1253401)) (lf 44535120453701) (lf 3375389) (lf 117658213842972)) (node (node (lf 11745419399) (lf 6789194530728616263694) (lf 11745419399) (lf 11745419399)) (lf 64327403610181) (lf 3162467) (lf 1130511267736879112)))) (node (node (node (node (lf 1138821) (lf 137998105378828) (lf 1138821) (lf 1138821)) (node (lf 7181033515) (lf 1153018271562596372) (lf 7181033515) (lf 7181033515)) (lf 15101272279) (lf 3187075)) (node (node (lf 10268844169) (lf 15838961772) (lf 10268844169) (lf 10268844169)) (node (lf 134702322458773) (lf 15972810832) (lf 134702322458773) (lf 134702322458773)) (lf 7986798631) (lf 98966985932852)) (node (node (lf 3422724115) (lf 138001997496390) (lf 3422724115) (lf 3422724115)) (lf 12819292335) (lf 1112522164304265398) (lf 783713206781984792)) (node (node (lf 972878684850667668) (lf 666609716033650700) (lf 972878684850667668) (lf 972878684850667668)) (lf 119310502125765) (lf 3457327) (lf 963870387492798510))) (node (node (node (lf 2483134469) (lf 1130533258372415502) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 882787997316579350) (lf 26941189316623) (lf 26941189316623)) (lf 15101304989) (lf 783715955024183312)) (node (node (lf 112709673787531) (lf 137999715991588) (lf 112709673787531) (lf 112709673787531)) (node (lf 101717107859607) (lf 747687705076613156) (lf 101717107859607) (lf 101717107859607)) (lf 1630363545496281130) (lf 123158725681224)) (node (node (lf 99516071190661) (lf 1130534362850115672) (lf 99516071190661) (lf 99516071190661)) (lf 1614019) (lf 25502318700) (lf 1008906382290108440)) (node (node (lf 8117414155484147122316) (lf 7231862344203410636812) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1495239061920055308) (lf 3350935) (lf 123159665082420))) (node (node (node (lf 1006706695) (lf 1130522263658627092) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 17181212708) (lf 1450033) (lf 1450033)) (lf 1990887) (lf 123155503407128)) (node (node (lf 9731956875) (lf 1130538757541249062) (lf 9731956875) (lf 9731956875)) (node (lf 12953526455) (lf 891802893152731172) (lf 12953526455) (lf 12953526455)) (lf 1958123) (lf 684626313834856464)) (node (node (lf 118208171532435) (lf 7231799291609604079624) (lf 118208171532435) (lf 118208171532435)) (lf 8412634141899923931268) (lf 3514795) (lf 7379508363183486566428)) (node (node (lf 12148056197) (lf 9530310670) (lf 12148056197) (lf 12148056197)) (lf 15973564614) (lf 3342663) (lf 123158993207372))) (node (node (node (lf 13355835527) (lf 1130522263792844822) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 130854232637496) (lf 12282405043) (lf 12282405043)) (lf 6778560549) (lf 105564056305728)) (node (node (lf 44531361898505) (lf 1130533261190987832) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056381) (lf 972886377069412422) (lf 2056381) (lf 2056381)) (lf 16577896691) (lf 810727103401459728)) (node (node (lf 48929945346057) (lf 828737105206640648) (lf 48929945346057) (lf 48929945346057)) (lf 48933703852103) (lf 3490077) (lf 117659422408750)) (node (node (lf 11879637157) (lf 90169885884436) (lf 11879637157) (lf 11879637157)) (lf 1531272257522401300) (lf 3342691) (lf 137997836943368)))) (node (node (node (node (lf 1204359) (lf 1130538755796418572) (lf 1204359) (lf 1204359)) (node (lf 7315218445) (lf 10066984982) (lf 7315218445) (lf 7315218445)) (lf 15101272217) (lf 3416479)) (node (node (lf 7379382255801213173892) (lf 16846323828) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 9002839869819446395028) (lf 129756868477016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16040911015) (lf 123157517459510)) (node (node (lf 7748434236364146507923) (lf 1130534361642156102) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581121) (lf 17249001657) (lf 123155906756632)) (node (node (lf 1302683) (lf 91268860657676) (lf 1302683) (lf 1302683)) (lf 118760746303684) (lf 3424565) (lf 963882482120884270))) (node (node (node (lf 4630814725) (lf 698140415546802196) (lf 4630814725) (lf 4630814725)) (node (lf 61026049810471) (lf 91270471270436) (lf 61026049810471) (lf 61026049810471)) (lf 15101296856) (lf 123154966536208)) (node (node (lf 112710479126669) (lf 1130538757407031332) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653869361651925142) (lf 792723701350400036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1941613) (lf 123158993141827)) (node (node (lf 810733705035423890) (lf 138004682096744) (lf 810733705035423890) (lf 810733705035423890)) (lf 1613893) (lf 25636552814) (lf 1008911879848329240)) (node (node (lf 104464276209814) (lf 8707601870102859120652) (lf 104464276209814) (lf 104464276209814)) (lf 112713566560397) (lf 3473729) (lf 123157516812342))) (node (node (node (lf 1543626759) (lf 1130537656821645332) (lf 1543626759) (lf 1543626759)) (node (lf 4362477585) (lf 130853024677926) (lf 4362477585) (lf 4362477585)) (lf 1990851) (lf 864780749122306076)) (node (node (lf 10671497359) (lf 138000521101360) (lf 10671497359) (lf 10671497359)) (node (lf 12953526453) (lf 1107975676206317604) (lf 12953526453) (lf 12953526453)) (lf 1958063) (lf 702640712344371216)) (node (node (lf 118209782210711) (lf 90169080578056) (lf 118209782210711) (lf 118209782210711)) (lf 1468229558448218178) (lf 3293449) (lf 1008906382558543900)) (node (node (lf 1368103) (lf 6125057700878335901710) (lf 1368103) (lf 1368103)) (lf 130855441318030) (lf 3244369) (lf 1130481580922486792))) (node (node (node (lf 1122313) (lf 1130537656955863062) (lf 1122313) (lf 1122313)) (node (lf 16308953267) (lf 13153992772) (lf 16308953267) (lf 16308953267)) (lf 16443547845) (lf 15033720990)) (node (node (lf 44533509398541) (lf 1107986673805738040) (lf 44533509398541) (lf 44533509398541)) (node (lf 2056383) (lf 135247849914448) (lf 2056383) (lf 2056383)) (lf 7852679253) (lf 1008911879311458320)) (node (node (lf 48932092846101) (lf 9076680864566774104072) (lf 48932092846101) (lf 48932092846101)) (lf 48933166964745) (lf 3309861) (lf 123157517418550)) (node (node (lf 11879637129) (lf 9932767252) (lf 11879637129) (lf 11879637129)) (lf 135804250415303) (lf 3260777) (lf 1130538755527983112)))) (node (node (node (node (lf 1335443) (lf 1130494775464869902) (lf 1335443) (lf 1335443)) (node (lf 7315169293) (lf 7231862349700968775702) (lf 7315169293) (lf 7315169293)) (lf 1810635) (lf 3539325)) (node (node (lf 1155085) (lf 1130494776941264932) (lf 1155085) (lf 1155085)) (node (lf 31339772698647) (lf 135255768875116) (lf 31339772698647) (lf 31339772698647)) (lf 1108016365720617126) (lf 105564055699520)) (node (node (lf 46731190542357) (lf 138003205521488) (lf 46731190542357) (lf 46731190542357)) (lf 21475369008) (lf 16443449529) (lf 783709903683698712)) (node (node (lf 19059154964) (lf 108861046964236) (lf 19059154964) (lf 19059154964)) (lf 1679563) (lf 3408183) (lf 1008906384169156660))) (node (node (node (lf 13221568645) (lf 747682760227078164) (lf 13221568645) (lf 13221568645)) (node (lf 11142328842871013457934) (lf 108862657576996) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 843877) (lf 810737553325326360)) (node (node (lf 918820095555379338) (lf 1130511269750145062) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 35737953558581) (lf 7305739405685070168100) (lf 35737953558581) (lf 35737953558581)) (lf 893005) (lf 15034138691)) (node (node (lf 10256632912558071889926) (lf 1130537662727225452) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 97926681115941660810297348) (lf 17248821441) (lf 1008918476918194200)) (node (node (lf 352291) (lf 6051198666989325418510) (lf 352291) (lf 352291)) (lf 1062970472097464516) (lf 3178821) (lf 963882483328843840))) (node (node (node (lf 4764917767) (lf 1130493676490096662) (lf 4764917767) (lf 4764917767)) (node (lf 11879702673) (lf 130853695766576) (lf 11879702673) (lf 11879702673)) (lf 7315726437) (lf 89620667334684)) (node (node (lf 96217938911367) (lf 1130534360165761072) (lf 96217938911367) (lf 96217938911367)) (node (lf 1581241) (lf 882806687403638840) (lf 1581241) (lf 1581241)) (lf 17248936113) (lf 86871082958864)) (node (node (lf 7896026205551489900690) (lf 108860778528776) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 15503909063) (lf 3457297) (lf 1008916278163341340)) (node (node (lf 10847144912193109418018) (lf 7969732108252646506510) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 184723389874192) (lf 3490133) (lf 1130493675550572552))) (node (node (node (lf 9740205143286557491204) (lf 16845684774) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 64325255864357) (lf 134153572876356) (lf 64325255864357) (lf 64325255864357)) (lf 1892455) (lf 123156980588590)) (node (node (lf 79724190736521) (lf 1130512371275055172) (lf 79724190736521) (lf 79724190736521)) (lf 2056347) (lf 16443547829) (lf 1008918476381323280)) (node (node (lf 84122774184073) (lf 972852292208951304) (lf 84122774184073) (lf 84122774184073)) (lf 44535120437257) (lf 3260711) (lf 112160789921868)) (node (node (lf 12416491657) (lf 134150351650836) (lf 12416491657) (lf 12416491657)) (lf 135804116066455) (lf 3244399) (lf 1130493675819008012))))) (node (node (node (node (node (lf 548871) (lf 137998105182220) (lf 548871) (lf 548871)) (node (lf 101166882275464) (lf 7969732111551181389844) (lf 101166882275464) (lf 101166882275464)) (lf 1108003719927611542) (lf 3309941)) (node (node (lf 9731907717) (lf 2056272) (lf 9731907717) (lf 9731907717)) (node (lf 101716973625493) (lf 14496235600) (lf 101716973625493) (lf 101716973625493)) (lf 7449927751) (lf 900818892459933748)) (node (node (lf 96766755192968) (lf 1130534361507938372) (lf 96766755192968) (lf 96766755192968)) (lf 12953575607) (lf 16577781975) (lf 7526974227183351070744)) (node (node (lf 119307280490633) (lf 1107960283043528712) (lf 119307280490633) (lf 119307280490633)) (lf 48933703852041) (lf 3457325) (lf 15034138782))) (node (node (node (lf 2483101701) (lf 137998239399950) (lf 2483101701) (lf 2483101701)) (node (lf 1351139265060569100) (lf 9076536757075279380502) (lf 1351139265060569100) (lf 1351139265060569100)) (lf 2056395) (lf 684626312694005776)) (node (node (lf 5167521805) (lf 891802896575283236) (lf 5167521805) (lf 5167521805)) (node (lf 11437233557518980268054) (lf 7231871364596804927524) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 197919140266056) (lf 109962102210632)) (node (node (lf 99516339626131) (lf 138005219033168) (lf 99516339626131) (lf 99516339626131)) (lf 1153027620096901296) (lf 140753864687800) (lf 963869286504759320)) (node (node (lf 990878240020267148) (lf 17181016076) (lf 990878240020267148) (lf 990878240020267148)) (lf 44535388872717) (lf 3391803) (lf 1008918478797242420))) (node (node (node (lf 13221666949) (lf 1130511268542185492) (lf 13221666949) (lf 13221666949)) (node (lf 8781442908838841073806) (lf 130852890460196) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1990885) (lf 918823944382414872)) (node (node (lf 1215980696489771014) (lf 1130533259983028262) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 106115288719541) (lf 7305793448880598712356) (lf 106115288719541) (lf 106115288719541)) (lf 7449960495) (lf 6641512492847125954576)) (node (node (lf 118207768879239) (lf 78074452492296) (lf 118207768879239) (lf 118207768879239)) (lf 125907840311429) (lf 3293443) (lf 117658348650524)) (node (node (lf 1466531) (lf 107761669537806) (lf 1466531) (lf 1466531)) (lf 16040681671) (lf 3162439) (lf 963882483865714760))) (node (node (node (lf 13355786375) (lf 1130511268676403222) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 12348686392) (lf 3691421747) (lf 3691421747)) (lf 7315693605) (lf 123158389817372)) (node (node (lf 1187857) (lf 138001057972280) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 1107993268392165444) (lf 1564861) (lf 1564861)) (lf 17181802672) (lf 963865987432955920)) (node (node (lf 13745439023113) (lf 7305658325498614562824) (lf 13745439023113) (lf 13745439023113)) (lf 48933166964805) (lf 3391773) (lf 123155771981852)) (node (node (lf 12282290311) (lf 8781478919489890746382) (lf 12282290311) (lf 12282290311)) (lf 48933972254741) (lf 3195235) (lf 1130512367248523272)))) (node (node (node (node (lf 1204357) (lf 1130533258238197772) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 9076626827968315326484) (lf 11745452171) (lf 11745452171)) (lf 14564384969) (lf 3219847)) (node (node (lf 110511187435657) (lf 16846258284) (lf 110511187435657) (lf 110511187435657)) (node (lf 6936804533563976614036) (lf 16375513168) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6912794663) (lf 123157383241780)) (node (node (lf 10134659219) (lf 1130522267014070342) (lf 10134659219) (lf 10134659219)) (lf 12819292319) (lf 17249001717) (lf 864778000074801176)) (node (node (lf 7969822186296669536392) (lf 82472767504396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 110514274869385) (lf 3162419) (lf 1008906383766503470))) (node (node (node (lf 4630618117) (lf 1130534357884059662) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 82470352060438) (lf 61026184060967) (lf 61026184060967)) (lf 14832738461) (lf 810737552788455440)) (node (node (lf 112710479093899) (lf 1130533259848810532) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 7231916400593078714404) (lf 135801968320663) (lf 135801968320663)) (lf 16040960235) (lf 112161125466188)) (node (node (lf 99516339626117) (lf 1130537661385048152) (lf 99516339626117) (lf 99516339626117)) (lf 1630403) (lf 3113076) (lf 7527136356769936703512)) (node (node (lf 105014031999119) (lf 7305649320498383061004) (lf 105014031999119) (lf 105014031999119)) (lf 1495254455284244492) (lf 3375425) (lf 1008911881861595190))) (node (node (node (lf 1543577607) (lf 137998642249748) (lf 1543577607) (lf 1543577607)) (node (lf 4362477615) (lf 96768163708966) (lf 4362477615) (lf 4362477615)) (lf 1892515) (lf 89620802142236)) (node (node (lf 87420906365063) (lf 1130504673351368752) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526455) (lf 972867686445547556) (lf 12953526455) (lf 12953526455)) (lf 16040943791) (lf 963853892804870160)) (node (node (lf 118209782145171) (lf 7305586267904576503816) (lf 118209782145171) (lf 118209782145171)) (lf 1026930679425286276) (lf 3547567) (lf 7527082315773431414812)) (node (node (lf 15369412773) (lf 129751902421006) (lf 15369412773) (lf 15369412773)) (lf 13557612686) (lf 3457357) (lf 123159665279052))) (node (node (node (lf 11208417415) (lf 137998776467478) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 134152767569976) (lf 12148170899) (lf 12148170899)) (lf 16443613413) (lf 112161126072396)) (node (node (lf 44533509398543) (lf 1130534360702631992) (lf 44533509398543) (lf 44533509398543)) (node (lf 1564851) (lf 108858631127110) (lf 1564851) (lf 1564851)) (lf 16577880275) (lf 1008905282241593360)) (node (node (lf 48932092846103) (lf 882780299124572168) (lf 48932092846103) (lf 48932092846103)) (lf 57729796874311) (lf 3522845) (lf 123156980547630)) (node (node (lf 12416508069) (lf 91269397528596) (lf 12416508069) (lf 12416508069)) (lf 1531287650685190164) (lf 3178857) (lf 1130533257969762312)))) (node (node (node (node (lf 1335431) (lf 1130485979371716622) (lf 1335431) (lf 1335431)) (node (lf 3288637453) (lf 6125057705276382412822) (lf 3288637453) (lf 3288637453)) (lf 14564270233) (lf 3441021)) (node (node (lf 1006739467) (lf 16846340214) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 16375513192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16577781959) (lf 123157516673078)) (node (node (lf 1220629) (lf 1130537660177088582) (lf 1220629) (lf 1220629)) (lf 175926222979120) (lf 16577667257) (lf 6641611576436974796824)) (node (node (lf 1269907) (lf 96766418878476) (lf 1269907) (lf 1269907)) (lf 110514207752328) (lf 3506485) (lf 1008918478394589230))) (node (node (node (lf 9463472261) (lf 10403086356) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 96768029491236) (lf 61026049777679) (lf 61026049777679)) (lf 140752589652184) (lf 734172511369134104)) (node (node (lf 112710479093893) (lf 1130500274633703462) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076626847213796245654) (lf 9076590807967389319204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7315742797) (lf 123158994116684)) (node (node (lf 810731505810817156) (lf 138005084799080) (lf 810731505810817156) (lf 810731505810817156)) (lf 46734412161093) (lf 2105569) (lf 7527172385566955733016)) (node (node (lf 104464276209806) (lf 8781388846397831544844) (lf 104464276209806) (lf 104464276209806)) (lf 130306960629957) (lf 3506497) (lf 123159665098806))) (node (node (node (lf 2617368583) (lf 1130538756333289492) (lf 2617368583) (lf 2617368583)) (node (lf 12953460911) (lf 134151559610406) (lf 12953460911) (lf 12953460911)) (lf 1990819) (lf 900809546141335580)) (node (node (lf 11745239183) (lf 1130522265537675312) (lf 11745239183) (lf 11745239183)) (node (lf 1515701) (lf 140748495061028) (lf 1515701) (lf 1515701)) (lf 16040911023) (lf 963856091828158480)) (node (node (lf 118209782145159) (lf 96766150443016) (lf 118209782145159) (lf 118209782145159)) (lf 12027736542807803314182) (lf 3326217) (lf 963875883843059740)) (node (node (lf 30239724199943) (lf 6789140487533087719438) (lf 30239724199943) (lf 30239724199943)) (lf 44535388905489) (lf 3293521) (lf 1130484879457419272))) (node (node (node (lf 40133315338247) (lf 1130538756467507222) (lf 40133315338247) (lf 40133315338247)) (node (lf 1482805) (lf 118760409858116) (lf 1482805) (lf 1482805)) (lf 16443547813) (lf 15033679939)) (node (node (lf 44533509398537) (lf 1130538758749208632) (lf 44533509398537) (lf 44533509398537)) (lf 1466539) (lf 7852433461) (lf 7527172381168909221904)) (node (node (lf 48932092846089) (lf 891787498379329544) (lf 48932092846089) (lf 48932092846089)) (lf 57729259986953) (lf 3326245) (lf 105563720155200)) (node (node (lf 12416508041) (lf 118757188632596) (lf 12416508041) (lf 12416508041)) (lf 119311441649815) (lf 3309929) (lf 1130484879725854732)))) (node (node (node (node (lf 7158066364012550996100) (lf 1130500273023090702) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279309082636) (lf 7305649325995941199894) (lf 1351106279309082636) (lf 1351106279309082636)) (lf 2056413) (lf 3359103)) (node (node (lf 1946263563) (lf 1130500274499485732) (lf 1946263563) (lf 1946263563)) (node (lf 65424767508519) (lf 17181802604) (lf 65424767508519) (lf 65424767508519)) (lf 1621353597059760200) (lf 123158188548160)) (node (node (lf 46732801155093) (lf 16845176912) (lf 46732801155093) (lf 46732801155093)) (lf 869299194305118384) (lf 17248755897) (lf 1008901984243531800)) (node (node (lf 19059154956) (lf 9395896332) (lf 19059154956) (lf 19059154956)) (lf 1925323) (lf 3178809) (lf 1008911881727377460))) (node (node (node (lf 10000375941) (lf 1130494775867523092) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 11006509092) (lf 97318524477583) (lf 97318524477583)) (lf 876645) (lf 819744752580083736)) (node (node (lf 918820095354028164) (lf 1130512369261789222) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339772813337) (lf 7969822192339821985828) (lf 31339772813337) (lf 31339772813337)) (lf 15906726093) (lf 15034138819)) (node (node (lf 87421443301523) (lf 1130537662861443182) (lf 87421443301523) (lf 87421443301523)) (lf 97926681115943859833552900) (lf 3162371) (lf 117657945407512)) (node (node (lf 417827) (lf 6051207674188580175886) (lf 417827) (lf 417827)) (lf 990904631520952460) (lf 3195205) (lf 1008918479602548800))) (node (node (node (lf 4765048839) (lf 1130494776001740822) (lf 4765048839) (lf 4765048839)) (node (lf 12953460881) (lf 134152230699056) (lf 12953460881) (lf 12953460881)) (lf 7852597349) (lf 117658684194844)) (node (node (lf 10671480967) (lf 1130537658700693552) (lf 10671480967) (lf 10671480967)) (node (lf 12953526425) (lf 882806689014251576) (lf 12953526425) (lf 12953526425)) (lf 17248919729) (lf 117658348552208)) (node (node (lf 7896026202252887867526) (lf 9127460872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 14430036103) (lf 3277079) (lf 918820091528314908)) (node (node (lf 10847144907794593103878) (lf 738668411193950222) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 16309215443) (lf 3539285) (lf 1130494775062216712))) (node (node (node (lf 9740205143287027277830) (lf 16845766704) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64325255864341) (lf 17181474884) (lf 64325255864341) (lf 64325255864341)) (lf 7449944167) (lf 123156979802158)) (node (node (lf 97316511015053) (lf 138001863278660) (lf 97316511015053) (lf 97316511015053)) (lf 9224227824150015983770) (lf 134706416615604) (lf 123154966675472)) (node (node (lf 101715094462613) (lf 74773770665992) (lf 101715094462613) (lf 101715094462613)) (lf 57730333745221) (lf 3309863) (lf 117661435674700)) (node (node (lf 12416589961) (lf 17181081620) (lf 12416589961) (lf 12416589961)) (lf 1108004270019068102) (lf 3285391) (lf 1130494775330652172))))))
set_option maxRecDepth 524288 in
private def p18112 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74e0e081d286970cb41a54351865a0d421b0c32f06c10f8e19983e2836706540d941b1832a06c21a6c32d06990d261968348978f125c5e34b2980e62ca259cc32d167130062428be497ff016402f89d4974f0bdc17882b286ab172c2f085f7094d0cae241832b174e0d525fec13f003d2f961bf8be497f7121402b85f90101078624281bb169e07825fcc41d07a12fde26a84e2887f132c21f84a097eb13542724b9b80662e6a5f9c481169e2e625f8c391065e0fd415c4bef807a0e525f6c41d079d2fae2418b6c8c1f11c4307458184ee04da2acc5ad0b01031e3048559018d2d460dd8b43045e2d425f4c39d07852e7e2418b9e97cf120c5b54be58066150c58e8b9a97c702045a7cb4f09492f861ce83cc970b10bc5c24bdf88be12825cdc32908c22e6a5eec1c304092f6e589831697b306ec11b81de867b0ca419e4bd7837607825dfc1bb090a2efa5d9c1bb0bce08dc5d94b5f80de070c1578b5e97ab120c1ab4bd3887e128a0b9c02502e601f25d1c1bb17452f462428bb4979f118423f84a2979b03c403d4bcb88be2dfa5b8c55716e2128a5e4cb710aad2f1e197807107fa0d825e2c46907d613e25e1c29f084202022fec6090bf9180626585810b5a18022d2c6210b4a0b925dac1bb17690d66195848f06b22f0614e8bb6830f061c01c80949757017c5d58bb69763142415b448b80be122a5d5cbb10b010d3e196834e86b32eac1ac4bbf853a07825dec42307fd183e19680430c1d122e2458bab01012eee1ce83d0810306ec04041b5836a2d925d5cbab0b95183e1dd834c876b0ee41da84288bcf121c1ab45c38c1e179c22145498a92170a2e3c1bb00a2020624685c680ff01fc000808096a70ca4014833c967f05fc59f45bf96a616fa5dcc02917412ede0dd848f03c12ed611681de9767172c5d581de976316b42e68b5689170cac2458358975f17dc25245f98bf216022afc29d04fe10842af4bad890a0a742af8b4f17512e7e5cf8580975717842bf45418a8216f25d4c45d09492e9e2528ba58af217ba5d1c22f03bd2e86194846907ca0cf25cfc5ad0b9a0d5a50ac32f071e28525cec4ed08ea11625cdc3e706792c0e23a8b04827b0cb45814003809e04f4001807c97330a942af45f98b5a17e42504b9796fe014c5cac5f700fa15562f085548573125c0338360856f0adc17782b8972700dc07e8b628ac706e42b1455f8376157a0aec15f02ba003c06a8094972306ec14f81e1169e129a550c57b0c12156222ac455089a0fdc1b0455f890a016c0f042978bfe157a14ac29705d20a520b0c35b07fd05760b0801502b929365508a4d050227fa5c7c94912ca0a044aa4b8d873a0f3a5c5c10f02612e262098b878a6e10ea5c2c019015e2c1a5c1c0a7064a12f41118b818c32161e301858696ff120c2524b7d88f2074a5bdc09901712de606d801e83d70c3c18881ea96ef0cb423c81d3024e007c057835096eb0c341584b73821e056a5b8c5ad0bf12dbe02f8b6d894a2dae2a085ee96d3043c09b4b678a72139a5b2c09901c92d8e04c80ba96c3070c5afc49903d52d76196842b06a12d6e16e82ac96570c4459541ab832606aa5acc2dd063d2d2e0298b4a8b8f0a7c0f045418a82171c1ab4b57891e0d5e19583568c0b17fc3024b558386125422c43f382260fcc1f14b538c1e154a5a8c1df169f2c042f745d78bc2175a5a6c5790ba52d2e195835700f62d262e3860d0aa12d1e479827b10a92d1603083ce965b185c2edc60b0bb52c161968393142b00f41a7459f88b214a4277842886770ca419d45798c1a171a2bbc063012915ce194846106f60cea2b1c27b08c600c40e5454388c20dfc2524421858a15e4306859e8183043c09940bd817a00340604327861e2c12192c4bd0a6106de0ca81b4827310840db4135826a003c09c42ad864e0b9c192423f808e0d2a03bc60b0ac5001602980f3150203cc0278a1501e6014c026800513962cb4546400581e203cc03b8051009a012c002800114b6272c529823f16522a2415682af03da11fc5338a3f08c615dc2528a750be2150c2b981cb04ee09ec10e89f51516043c023813709be06042924b4388fe129a5a0c047026d168659b85a0967f043c0af45a38bfe168a59ec32d0382012400f43b788e20edc1a44607967612922a4c5490c0d2cee59b85f0967311e4024834c966f183c2b94b23821e011414681368aef029c591454b8a9615da04dc19901352cd62158b33873a0efa598c1c303d52cbe0878158965b0f2c5404b2b832a038c0db4b2583262c92594c1c3093607aa591c47f000d16660c98b228a9f153c2cc4b278c1e16fa2c2c6150b092c962178b23860606aa2bac5c30bc215d2590c5950c1615a2003c0070002118419d8b1f894a2c762df860f0be12c6e2ca860b0c2d186e2a6861a85a70b4c57c4b19816e06aa58bc1c5038e0bfa58acb0d06352c4e2d885678c2a159a588cb0d06312c3e198833308512c3630985b096170c14584c12b03512c1e0d581a7060a04da582c195028606d2581c475069d2c06306857895ff094c18e45b98a9e16e22f2c5410bca110a2c6c6030b19162e310858a95fb043c00f4afb832a06da309c6150c25187e310861e95f30c0418f4af7888617bc30685e48b6f093c2b6c31d014616dc0cf854d8a9a15b22adc5670c2a156a0d4c1930351) (ReplayFast.packedGroup 6 0xd8c265454183fe0d8c1c7854109522af22a0c0550997025c5df402f805e2702088c57916ad00be15c8363147e00bc5118a170222287c5ab85790bde0d8c25341119446285c242805703fe216c42e80930122022c1b18391071e288450d8a1d092e28245f28543053227a42f88b27099617f41e38991018b03142a0811108511506277850c8223068c09940c58032044421481a3017100be062802f05720214049809101160d8c2a08acd155a2eac14c815f00322e3405d454186c615042bdcb97155115061b18a3d09532d5c2bc84a8818b00bc15c808501260244045836307220e3c062453f9582121450240c5947e290c0628a3482172c9c063c5f1094d03160dd8057090a031c564832908c2282414c815f0032042c0878a070066150419d85bd0b822c0429f85ab07b203140ef4541874602ea063c48500ae28ec5048be50532057c08789ec812f2c04254402f83fe0ae4042809306c628fc2bd85e91366031c04b802f15521504553402f8376289c0178329158d025e4d789a9135a2d5c23085790bde2dfa017c09700ae2a845138ac7005e2802063c363012617a40428091072626c42f08175018e26bc4d4898b021e189c5d540c781d2025c4da8aa900b2120c0638356936b289c51e49b3957a2a9451389aa93632b2c5558a27136117a65668aad144e26ca2f0caa3135e26a402c848b09062d5c2f48bab137615e44db8299092217bc0af85e1175200744dc89b5095e1772551c0e90d9d292e2fb84a6944f015c04b80e916ae031e06385c88af707fc15c80850126024451f8391071e15ea504c46103c128062fe85bd160214fc5eb810b0c4f0a640af457b8af62e444f68a390c4705d4520457b9546188431186270216043c51d857b1402262c5048057012e00bc5a6457b9476188c3138033144e2aac4d88acf00ae15ea513ca3b07ce1b3215cca27057201943068b9a944b117c25245fd805e2b422acc46906790ae615c89c087bb17bc5808bd685730ae451383dd0ab117ee1ec84a307462e721eec2b9144e0f740ff8bfe8af7025c5a642b987ba289c0338bc10572292c0ff85fa8997288c50b8a2500ae08dc0ef857b160217f42f78bd309952a86242848f1599289e51f8b51147e289c55040c981de0322513ca2700ce0d842228b0495432a8451f4bff947a284451c835914692e7622d834c957f0c3c0d84a4b949628e2502cabb140a2b045f28abe948f09bc08a45fb973a01545218a35148e17ec51b4b9d9446285c5128b9d14312f0e21781a6969b2d345684a2794760dec521454189060164017854115a1286e5118a1b143a289c50b846100ae17aa254c5ef094f12a421e84a6976711c45f448a7914e22a42144b4d8a7e16f2551c9c101d2264a1eec06307ba003c04486208b9b2c745f1443f97c6118401985f1164e0cf21eec43f00c617340c2809501ce2ecc1318bc307ba07dc4eb8ac1172e2af21eeca3f15460f744ed8b4d13a90f761ee85d3160215e45ff8acd16ae2ab25ffcbd115522ffc5ea4bd180ae2f42601c48503bd2a8e5518ab1169b2d345ab4be388c2128a5e0c49306c12ece03185cd030a10fc51f8bc117862ecc0fb8ac106de2af25d9cbed04022ecc20c4bcb8bde12825e1c3610c1a124c100841907a210745d9c51f0871173621f8bb3178617325a6cb4d07b9173651f85cd147207dc2ac4bc3887e2f060ff8a38976710fc0318a3f06c218342498a3903fe2a8451b89c1148628d45238b9d80ae17ea550ca43070a2902064c057045a077c55080c895a30e9c2b944ed8a4e13b42924559938228f451a8a3700b2156221fc43f15a22e6e4e08a43147a2e5e02c835589060d52568c063178e18344e08a4b948628d45688a4a9723043c3104b7788460f3a21fca3f087e018c0c2809504c60aec100860d16a3290c1b78a3c887f0aec0318a3f087e080430685cc887f018c0fa85cd178e10fc1c28a42963302ac00f46158a7a0ab22e6c61515960dbc567455996ae123c11685cd0ab2077a1aac35506ad2c1e29c82ac95a711742504ad180ae182a21fc9dd159e2aac5698057087e0202310c15b02be0c3c57d443f890a015c2bf85cb087e2b2c1b78356887f2c042f7857b0bfa12141b08493087e2b4230ac38506da2b32306c49b06c110fe11b843e82bb01a40ae460b890a2e42304c377172d180e0e08b768bff064c58345fb890a2d422f6c485094d17ae2428be28bd3121c5d945e380a22f0a1acc05f06b117861b98bca8bbb0cb45ce45d580be2f020e5c42f163106e60dc81ca86730ca419c433f86520cfa0edc1bb03b5077e0dd81de83bb06ec0ee45bb86fe2e6a2b7c5bb0add17462f185dc8b5b178c2e845918b5a16422abc5ad0aad151e2f085468b9717842e545cf8c06173a2aec6030ab9165630585948b1f18542c7459b8c42166a2a2c5ff0a8916ae30485d484d71834135453f8c1a14fa256c5fb0959110e2f684428b5317ac22145a78bd2110a172c5ab05c9164e2d482e48b1f169c172426b8b1e09aa2c8c59304d515162c8826a80131514004453f8a7e00222a3c5470011179e02c85e6976f10b421a445580e211525bec05f176d0ae619782b883d7070c0f543f383822df2199c33307e52d5e02f8b56847f0cb411f43b7865a0eda08ac197022913c629484f0834b064c0d241a78326069a0d6c1930359)) (q (ReplayFast.packedGroup 6 0x2b560388ad497730e045dc4559806615624dec063137930461858afa8397064c0e54bc588e62f12306c0730c190fce02483f2981f0c2c5584c0d823a0672605c1e316e9302612a831697670c4407181b090172ecc1df4809901620242144abf82aa2afa603c61f0a6a0a8c2d24c0581aa2bea4b3c30d12cd300e0a1830f05610b9617283d097ff011c5034bf3885e06aa5e9c0a5033d0b965b2806d07990a6e127820b062e0b9414d8238978b01040e94afd88de2bf25dfc48308c22dfc2f785791629182601384630c112eae0288c02963f118458f8bb897472cdc1644b9d80c6043c0be815e97370a040dc4b4f80be17ea0efcb4f03bd1b4e14e81e082c701a40b141998326066405c46c797361b1c08e86d29737048408f86c0972f03dc3134b9388c20cea2a4c54917892dc60b5807e96df014403d4b6d891203225a8c5870b69121e1b88486969b117c5b7448f82da123a5a5c36909062f8a5a4c32f07992c6e0a48b1a967f114c261410381ae040a58dc50905692aee0228aba88a31144261462780a6189a58ac05306ad2bf62578b5495af07040e1820095ab065c0ca83f702b52b4624084a481930dec0644acf80a62b360bb807c8897112c26143ab87560e0c19d45bf867616fc03d4acb865e0f52564c09104052b1e054819e897f12fc260845895872c542984ac18a1205542014abd829a054c00f4abb851a092a55cc20f04912ade196833107792ad61878155036d2ace0a281b2956305140db4aad84b22ab2557c0a3033d2ab60f18246955703441af83d2942302341318a10955304ac14a4aa5849e2a92125c47703a5091e12582f1048d26fe18289be954f035c26a825d04912a961058222834f02d40d34aa38b1608e2550c20b04a22e0a16dc2db149504561f0811494970984583431f86120c7a521c35f17190c7e12b831e94830e8404d49bf82560692277c9bf09ee15bc30e8a26864313bc1f142d585aa0c8212fc2dd04bd0a0e58d8282947b10b421c4a2984c20ab2513c4bd0a6528662168a1894470e741de4a2184ce287e27b89d6943b135406b83d094230b8410445a9874228422a3c5470b51286e279852e943314dc21c4615882a2e1a16fc2df0c29277629c89dc942f13dc2974a11819a026a504cb0d0a5d281e238834e8bbf2c44297454f8a9e177a0f3c1e705612816586853093af275c2974a03896a14c2500c12b052527a61ae845893c714e416f82ac93c3045c14a49df885a276a4eec2d50559276e29e8438859f0c1c167832081a70c4406949d9823606724ebcb1b0509275613385a4844b09e411249bf81521586090819a81a7034c57d425f84be0ab20bcc1790ace1582163c307058e2be24b3c1e3048516662168598929f10b40d5494b937e253c02f805d1295253e4df896700b6253a4dfc04f00a2014c514448f80a20dd4247807d16920d5a4dec17d16e526ee2e5827d0b4115d601a85cb0aea2e824dcc06915f926de0878b3c82df01ac0b7459384161632002c07d000a01fa2c6c48500a2300c5eb8267047a16342c949b5808204222acc3eb0ab126ce01486089363121425246cf88f21b3a164c46d059126be2d182c4935b010c1a549a9804626a24d5c47900920d424d4c98b00f5189e2418377004e118c3134991805201f24c5c55514951b3e024834e8c4f2dc403d4607846e300a301c603017117f60b3807c8bf711fc5b6413d808e04f21e4c3c9085117a62448ba28b9709f42e545e188da0cea2e6c61d0a65172e23581b8890f121c01180f3169516862d082c48b930dbc2514577830a15da2e2cb1f067516ee03080fd030a02522c0c05b053a2f5a2bdc05f090a11841b48b6c8a9706e459d84a68a8300d41b481b9166e17c45bf453f806a11b429f827b0b8a152c0dc453f87ce0cf2254c3730951132e2b184630c0d127e2b18b370be2128224acb3703710f1e14e8a08878b04ac18283c1885e06a21aac03508c6128c2f88b2706760e8c5c942c9806a16040dc417380a205ca15cc3c1083a0f12120c48306de0d5c2e485790b5617bc2fd416f8482125459840c98b9a17f2062c05d06ad00be01789c0812f17c424f402f948600bc02c82b906c60d52017c02f147a0ae41c88a40805f290c51e8a3f012e00bc15c838f018a01941b181f7012203bc51d8a39094e17c459385bb13da2e44508816f0d9d031604982b8812f00bc0fa8a3681170e942b940858ace067202ac05b177d00be51f802f00aa277c5568ab5040203242468ad50a2a2b5a02ac02f04020ae40428363012e0b2402a808b078d025e1b1838f012e27544ec846117e6278428a89e2812f28d404b8aaf08c22fcc55b85151571021601782b904020d8c04280c50593275425489da818b15ec045c09709522ac2042c0850126022c1b18391071e03144df89d513ba27642428be5137a043c59f82c9026d031651a8097156603145574097812e2f42062c48500ae11842a18be503c217bc14c8b0117a2286459f8a02805f290c01781ff05720d8c06289d513ae016c2428bbf053a15fc2e581e106c611844ec838f06ae276a062c02f057228fc0628a34878f0d5455440c58a82132c0ff8abb08c2228c450848500aa024c048808b06c612940f08bf30be217bc14c8ac5164e2c042bc85fd03be2d5c4d58237157a2b0c1c8853f092e0f1c06244cb80aa) (ReplayFast.packedGroup 6 0x106c60b812f1576179604a8204847b08f42a345b9847213145dd87ce8a9b18742dc831d0f89151e3df86a30d3e2e0413744bb83b2079c0a185390ae21e4c61287970cfa1a0425d879b04df30ec1ce826f09b2317a137c42f060a2fa405b80af157a09bc0938c588287076418282710ae2151c2a6876f041609b418e85b10c26161461283050f0210bc29781ab09e602740a1454d863a16bc0738c250ede082c3c08775085e08e40d584c5073a0b922a3c77904e314e40f3ca290a9a079c2b88271063a16bc2d8861f0c2614842808535098a151c298427194521a7c35181d90846039c554827088470c14097829500820692138c69f0d460c145008291052601140938b7915f606cc18785210a4e0fe431085ad00262fb45c68c3484df0a541498423039a09c41378c19189d16b6038815e8b13290400f41e783ce076451485710a9a13cc1058a2708ce0c14351869f0f7e10bc0e581a9024e31820f3c54d145215c40ec830503261e4c33e868101121c7c6128797085e29c45c281cb03520b04093878f003e09b418781e6897713cc25d454d945215c40ec876f041615341828779063a30942d8878104cb09942178c1c84cb1614132858e8ae3095412887928a9b28a427984bb04a2119c3bc4547896a138225dc79304aa119e504831c875f0764044879304a2082c5138c4685c70804104806516610a6e2d683ae84d3310c11141d9949607643ac80890e9609443a482e305361d6418e85b10b5e1d2c10586650cc21d542c4823914b2163c26484c709be09a45358a6909762bdc25042e38eb229c42c4829b956a1da211cc58b0ccd07660ec85b704aa30f462541d9853609dc5258793014609441058aaf08ce0b8c2a682e70472030c57d877883af07640eb854688cf15942c1819b08ce087a2a6c2910526072408b854c8553187c2cd82a90b49099613281438286087a2a6cc5d0335119e08b8c5085373114525875904aa1d6411ec31d0b62184c50d4239841609442b2856b0ace15342c585a50aba161c2d8823d047206fc07c8223043e1324263805108ce009c0dc857116022f5c134829b0d421792622c4f318892e065c0832f171931865bc8b81977613f427d8c18944f289c5c08c1a95f30c2c57c4c5f897e0d741e64c45988a2aba62ecc43043d17362b785cc8ab7028c2ad4c5b96260c6a0a0c141036531665bc81b298770f7c28284fb187529760db806915f5293e52789c5046e297262bc35b0799315601b809498a70f8c214455b833e156c07c417982f2067209fc1b7027e2bea5b0c209040201945b041e782a2079a0bdc40b02f505562848155056931262178be897ef2ddc2004b0985820c6a2c4c70b05821d521d9c58907ae0eca554c2ef04de2de457d42a9855214d2296c411028a063209fc13f16f1108e27e81cf05290b662118400844f0734147414383920a42044c2d9011104e6030806903150226624814301ce09640448255184a0c742d885850c261e040958305085e06b45fb809d096a14b45548226811304e404483c5839a082209cc30506220f144df8b0916c604e2554c1c909e62aa2624c14304aa3122620c4d51881312618e85b10ace31240ea8c4c98a3072414a4c49955e1da2620c0e317752a8e0e38c3883ab05145d9418f8c36067a0a1c18f04aa0c742d885671882095418e85b10c2609b40a18a1b1401050e12a831d0b62159c626825504da0c3c601814303aa06c40618aa287670cdc2d683b2831f095418e85b10ace063c620cc25155e1e5c1e2874a831f095418e85b10c2616bc2c580e7031e0c140958c331882030c3ba8c25041631443c04c4184aa0c742d7858b01ce30941058781047a10bc1ce84c505ca06b2619c3c5137e14bc2798a0115520bbc624418f84aa0c742d88567189a095418e85b10ace31042d78c33031e030c557858b0ec6082c628cbbb098a199e603823a831f095418e85b10ace31042d78c33031e045c092812d033a199c331876304162a8c60384c5189f2de45dd418f863a16c43098a1b0b5e16142b3829503922abc3b4820b154605142088c070442063c26284b503f6138a5fec14117f93136557874898972abc3a54b7981be2de2171c2650b490aa617182350551312657d804116c5311e1e287be959703745654c458c3614ba621c5870ad53106557875495470c741058aa30b5d30fe093812f003d30f6589831c887f0fac21f44d3881e134a565c0d9003d0cc61988aca987709c427845498a92156261cc26f003d108e21183cc986b06a461a81aa986f01045bd4c35807e02ea619c613064930c612a8c24985f03cc4cb4c2d865a0cbc1ca4b4986622d22615c04306a130a600c815e984f030c09d81b0983712f460d4c25864a18742dc831c954b161c5524c2388460ef2610c25914b1307e0e78208983b02740d544f589ea170a60dc0a70445306626684d108b1305e18281a889a70d6c20244cf899e134c22c46038092180a5dfc369177d2c7e1c58b1e969f0dbc5a74acf890a2ea2566c051159917ee1ba8ace8a830dbc2fd446d88da15022e4c4830b912e160068b8490170e744054c1588be2b425cdc46b173528061828a00800b008c0024173871605ca303c0510c0d2ed602b8bb484d706fc1354591837e16422a2c1bf0a89157e0b4855e982710ac5f445e1806a17820ccc0410331))) (q (q (ReplayFast.packedGroup 6 0x4444724231988a2c042f48579010220cc4a083cb16ae24620b1c1f110f905760f8832f007614ac29481c11886116445e8477039e232c2ac8c4b107d03be0f881fb03fa311440f84a70be22c9c580852b084e14a417e841f03820004077815d065e125c5f883fd178e167c621850d08ee0a640b188c3117a2e84465416397a2077411781631052208c5d0883082c71e5c448415d83e204fa077c1f101de04fe442805f10f903be0f881fd01de21f4440829f112d03be19782f905ea07c40fe82b303f6311440f8b010a560bec29481c1027e090c077815d17a208bc4178493188611644118473000e20b41d2882682bb0cbc29585290382207411888c90926310c22c88bd08e6001c46383a5118103be0ee878b103a024446080ef0dc504fe0f88c45160204fc0ee887c827f07c443e81f103f607f4622881f045e0be417a82b318a2109409f838f02c20f2c5ce892d120e2f94429413f83e207f411482f905ea0acc628832f007614ac29481c10a4611dc22c832f06ba0574046813f02c5207e58082f505f222dc467848500aa218425385f1164e311c15988e1053e02045be805711a6207c6268c5187220fdc0c2815c989b235c62688d1189f11e450a4c4d800200ec5f28ba11082237c1468c4b82fa2da2623c4a70be22c9c2bc852b084e0bf420f81c1188e235c5ab88d3065e125c2cf8c4308e611dc46888d511b60ce446f4c478af22fc45ab88d2988b17bc253888a988714ac29481c1065a11e422c433988ca0f941d28338987b08b41e5882a98732ea4512893c9867120c24288be985f2444481836b0fd92426230845f121130ae02f81de9853015c11681de98430c0c0d24c1d84fe15220efc48503bd302e215843897e70c2c0db442188422df25e6c02317992e6e15e83188bf7009c2fd403180622e6a5f5c05f17d52f7606a8106977b0fdc59c4349865e070c1a4497192e20dec4c24b8585222e0e09e828e9703125c2864b5b882e10441b04b4998b6067a59fc42707a12ce60388360928f004c00580b8847b126c22c412d877608f2072c12d01ca251c07b89ca964311141b04b0f87420f3a177c2ef05ce0a421e6c427079916de2db870695c70e0c5714b07987e06a257bcbc70a452bb659482069547093c18e4957958e15bc30e83248693126c25f423f96720d2411f8475052911464a284e281eb03d44ab4447888e1142149c30515460a4c14881c1187d2ade5af83fe955b07045ee4aa9869a004422c462d84aa093c316426584ca02fa550c0b3003d29ae2248b3e8897111422540e5825a03ac077895e801b003400580e494ab2bb4579837712f9290651c821d14d5267e5de83cc928b11c41a4423d88e230aa096c9c5047a296a092c12d024a2de207ac0f5133e03c44af40f581ea03dc4a2495794b630bc4ab43e386c211341f1479184a21e42514c3050326289e58b8c3905fd287e118822d14a9286e05a8bf29403004c61446c98e321b24550872e93d3035455949e1861e30124ebc30b180907a60f48206937b11cc0e941638f9e058a0c1c183036d1f3e00c801501c91e5e1e583948d6f11d427f424781c2091a333cb11142d051e0a38061032116e608d85b882b714240ad453584e6199a246c489091a14d2359c789057a1e3a351c3df08511a0628283df07fd05065bc8141003d167e24b859e8b1f082c2c7467d888a11cc171466785a2302a330c2e1040d09c613882d28c37006c00b80e48b9b13dc08f89d68b73047c3b3458985a6186c50b45838586316c4ec4271824209c22b6c1211311092e100824b040d12ee25d89668a9b09642a3c53916b512ee17b8c0a8847135455643af84c20b34583433184aa15b2125c03b04950c7e29c82dd145105e608d817886130a0429742d382420672163c121143d09c6590828484df17340cf4265808200fc147423d81da255a113c11d1291050e1498045052102260a18b2b01120b2c113814301120c3413681e318160964159877904aa08f45308509060a143c10389bd052508f63bc8c3d1899089e044814304ae0b1a044c2d70286022411387750ef21c5412a82c11841089e0a18301063d022604482270286095c169422782860c24044c0890ef1087e27989e082a30d6c5fb414b82a2052c00f414385ae050a0f3c3e108510766182812f044d072e1e883d3073e27a20a1c1e7028612ec138825104162e0c0ec821f061e09b418281b714ba2bec0a580db0396108c148826f038210bc5bc8ab709b22d220aac30f02a9087e0f38143097609c4128820b1706076418280e7043e06dc52e8afb01b608f42a68c3302be003c08781a9034a10bc5b1423d84160c140a681cb084608f418e85b104ca09be35986b7003d08f611e87be839713cc23383050f7e1a8c34f81cb18c108f6351869f04dd087e0a184bb04e209441058b8303b20c1407382ef05ea08f41d7854d1866286c14982910846049c0e081c916f206cc2d6821f0b722e343d9421f8b0616bc10f831d013a2fcc3df423d83b2079c25d825104162e0c17a8143075e09c417882ef060a08f414982910846049c0e081c904de2de419887b2875f064c587842f0d6d0cc610581b30a8e054c18e85af0b6208e42c284c5043e0cc404e8588847b050c0f384bb04e209441058b8303b2039c279850f0a320ebc11e80df035e10142018b2906b6) (ReplayFast.packedGroup 6 0x20141c480f313510576002888101de081c23c832d0a56109c17e841f0382167c02d815d09be14920aec8c7153a24ac028838b0c150016440800302ba001402dc38d0d9d0016621849308f20704196841f0a56109c17e859f00e2117423e800500b621f2002c45d188611f44668941126201441c581771752077c2fb82370aaa20cc0b9800500fe215c0fd881482bb11744408c4308fa000c45f805b1232124448a81db0bde17dc58085550c0e2094034815d121e0e2c0bb8173000a01fc424880503f7039c04c860283b7310c23e8ad280b717e42e3402387162b32001c0ef0a520bd417c82b100061f8c45d88eb10ca0144242802311ee016c0ed88e317c617dc0fd855511ca07f424b816d0a1a0fd447441fb890a01445b541db81de1f8c475805b00a214ac21382fd083e070419684790b3e23945f380ef0fc623ac02d81fb03b623ca0fdc4851449076e0e0832d083e14ac21382fd08f2167c4728abb108a0094247851111d1016e1c1837711c6239424b8c42804703bc00187e31176014443288eb173215fc58085550bde008c1b183830d9e238a011cc1511e62aec42280250bf90086011845d0755000e001802100b6231443780510b8e05ac2bf855503b6240c014807d03bb0df448f41db918a05ac1f982770bc5016e001802100b6129c1b1838907061b3c47f405b8bde17d42fb8b010b4615542e3885f009e0a840b582c503fa09dc1f988bc80ab243c480892d0926310a010c0ef0fda1f7c3ec8b99160217bc02d848501de182c250836308c20772001c2f905ea0ac40778529000600843f687df0fb21fd42428055092e2c04621850d0bde1f941fa85430fd50086197852b084e14a417e841f03820084462885f119a013c0b584970b3e310c2868477117a0fd446581fd118607ec2a9402180a2008423e8497127221dc02a816b0afe2c042aa85ef03fa242c0ed83630d9d07f61c1899080430144197852b0a520704621845908b611dc01081fd078e14341fa8296878f1b4c43b4297890a014436984a510ce21d443681fb0be107f6010852910de24e4481893702d61434014807d07ea154c49481fb964e2ee2010c529004224e4481850d07020fd449440218a520e2c1c1890b12020fd4286400381de00846218003185e07ec1bb838311f907ee07781fb0fcd000e4a5829700061fb43ef83c70fc9000e14b800303f90a5e437886910ce30cc1ab8ba51695000e14e816b0006175402a8910800715f42bf82970aaa000a0fec8c510be22fc45e816b08c226ca010c0ef129611f401088c50fbe217c45f88cd06ee124446481fd0aa215e406241fd82d60ddc03e8025107e2aec465845f0a822302010c47d01de252c010849112721fd443b891906ee01540b5857f160215542f781db80fa289401289431576215a010c0ef12961274010829d0fb221bc434837717ce076a0fdc36301de1fb41b481dd8d9e1f92010c47d17ae2c042f7802101de244448a8b430fce0e2c0ae890e804311f45eb8b010bde15fc2aa857d0b46111407781db004207743f6836f0fd10776077816b06ee0b14617827707e5008607784a70fda05ac162807d04ee00840e941db8fb221bc4398377168503be0f881fd01de222c0ed81fb03ba205c24b8c430b031604480837b1239205e0ee8817121e0e14486481786e61e361b7891c8f1723a41b988e483bb0d8c5f886cf186607741b48867117a238c02a8b010bde1444118c9090941077661981dc83f7076c44580ef06c607f40f881fb18661b3c11881dd91ca22fc43488fd03ba0152118c369110507ee0f881fd03b603bc1b181fb084a019c118840317820bec17a8245084a100c17c82b110fe220444b887d11220a7c117878c8dc722241c288868463076c44580ef03fa07c44438881112e216443e837b090201544418b01160617bc5ef889483bb2c042308bca83b703bc1b181fd03e20bd417c806303b62f1c15981dd07ee31445e08b3e83bb08c4077836303b62f1c197888b03fa07ec0f8852b0a520704291847708b211f424981dd0b030dfc44141dd9186235c4748931125a240414f822f08c217e40ee4231989e076e077888b06c61b3c44183691109058e0b1836906e624020b1c90f06fe23f20aec513123503be077816302ba24420b1c0ef188a07c408888c482bb03bc6228b0103fa23ac0f888c503f623640ae886f0a52058c415822d00ae2ed40ed808108fa0a643c5893882c707c40fd81fd01de23641978c45160223ac462852b084e0bf420f81c1079624d4244822f03ba058c14f859f1271058e23984e282bb016c2ea829d0bd224440ed8c3d126903be6228579160207f40fd81f105ea0be440f84a70be22c9c07782b102c612145e8815d0462016c2c085e9104223bc06283cb11c908c6294842510ca205c436823110ee1b8c434840100be14342f4849110e51b8e295842705fa107c0e0832f092e167c621847308ee219c4388875067221aa118c29f09161b8a0aecbd1090a05744328817046221dc14f8b7d0dc70774434822f079621ca118cbf116ae21a20aec4850b022e6447b8bf116ae2392077c1f1094e17c459380ef08fa12140ae8c3281df07c40fd81fd188a207c580852901de058c5e88bd7053208c43718831892e1e2e1fe850c8dc715e41ab88848463311458085e903fa08c441088ef0796)) (q (ReplayFast.packedGroup 6 0x17dc2aa8b7100fe21a40b2817116462122002c041000607bc0f680ef0382015400280ff09360204621845b03a200840ae84a30be217dc59385550116238c468886701ee2dc20aec8d9120621bc07b8029074a013c2df40218102116c039810b02ba016c01088eb11c623cc21f88448043060407b802107b207341d28555175e240a010c5d90bae155c2fb807f175200820c0c8d111c2237c0c08840839b0f6403f83a502e2211a0c0c4e9183905ce25e873682170cbc087801f021605761cd8af682170bd41fb818116e6036c57d40ff80462212045c0290115001601180030382001402fc47901022212002c05f00aa010400181ef03da03fc23981d1039e23b448288db127a30e407b85f10bee2c9c2aa855916e201fc428800510e103fe02f80550082008c001852b0382020448b88fd144a00a42f88b270ae60e8c2618912810314ac294832f0479017e01180030a5614a40e0891112660cbc24d808080ab0104011800303de07b42958529038211f4621805f00aa2444499832f010311cc22c4055800607b40f78023008211f462181c100be01542958529090211fc04080f701fe11cc22c832f122a136448d40ff91da2a7449e84a70be217dc593855517722dc4495805b10e10206011800303da14ac21382fd083e070446988e111b60cbc239859e80bf017c02ac8e31206234447e848101ee242c25385f70aaa2dc443383fd00a9017e21e8029074a0cec2e08b270b5617c425388d901ee0f62011c0ef00461f6a02dc3f900a9008e011888a80ab14a424c82af0a19000e43e8003008303bc3ed40258fd20e143f5400391160094001837700a22e7a001c025160217bc445800300b6010419a8081123a01541c48b428083010402f4081871617b202dc025160217bc2bf85551116121400181f90a3a0204250805108ba117c02d88df122e24f41c48bcd071a183c4094081800614740128b010bde222c02fc48504610096028888b000607e4012838907060ddc16b805f07e6234202fcbd10bd2248c48683cb104d016e22f8924804b000c020888b004a016c040805f11290206028800303f2222c012887f0bde17a45e8890710460f2c08888fc80bf222c012805b0be22c9c484848503760ca45a984f5000607e4445802510fe016c2fb855500522dbc07b85f1164e01445c98bcd175608ac2f484b7053612b202dc90913610106294828908ee13fa012c00303f221fc028888b090a000c2f48041124603dc02d8289050e24fc429845f004a128c5e48b6e80b701442f48479065a14ac21382fd083e070402d89410b3e24544c58bcd10222f1449d8acf022217ba02dc0510bd22f444178c430a022e6424e887300da016c408898b1799016e0288bc5013224ec59e8acf021e17dc4298555004a01ea020c88b094e222c0288be7188612442498bd1104a24644868b9901ee21a44c5806900a22f3403d8805004a02644db88488007000c445402182e2213a002c16516d1000e440800301de081c00280210fbe1f94242846100b6000402b87d5094212142f88b2701de1fa407780c90ae61f4c1d1804101fe2d8a02dc0ef0af61f9c242852900b617bc580808117ae1fd414c883080b7118424284a080430084011c377094e0ddc0298be68043001444080030382008445e80510046182c022c38911fd008e47e85291216016c1fe8497178e116c286836305320782010c3830216000c440802102e60e0c23080230aaa17dc25289b10882232c0e68c1d107d008e0018881004205cc1c1802302ba01144658559107d01161c184610a5201440f081fd053205c402f884907f22e02011c46100520e0c0018881004205cc0e08045021e0734028802303c207f414c8165026e073c442852b084e0bf420f832f0b5a167c1fb8930839b043c022852b084e0bf420f81c1117e232c466832f17722f1c2cf88c3082e073c09b41738706118417a82f90a02120415984a50be217bc5938b010b8e22fc465807117721564461883f07ee043c0c0815e80430e0c23080290a5614a423b8173090212942f885ef0bee2c9c58085550676171c1d184ff039a0a34261883f118e05c4010807d00fe1ffc02680e716c620720b9c4770706118429584270a520bf420f81c102e60cbc22c859f08fa12942fb855502ba0a3427f41738706118401488bf123226c42fb855500461444487415d919a215c028817103f9016e295842705fa107c48588fd065e167a002c00500b60d4c07783990d9d017e0bb81711099016e002805b06ee014c23c88810a52017c0b988cb09fe0a340ae883e82e7310c23e8b6b1449017e02d80051886017c248851106ee310c23e847900920d440b9892508be2faa0b9c377022217bc512893f090e2b3c40983bb1279017e002805b06ee014c621847d1102017c0b98b4d128505ce23c852909fe0a3442b815d804a05c45ca84a680bf0ddc245405b800a03bc44087df00be016c0ae86cf06c6144430587f482bb310c07787f308be1b3c02f83630bd61fa43fa8b4f09221fc202dc0ef09521faa002c479065a03bc10388810a56109c17e841f038200143ef87e70b3e1fd414f815d00b61fac2918c4308fa03bc26f83f315761fbc13b87d715a605d44d785f482bb11e40e0832d083e14ac21382fd0b3e016c2924005988600140ae88bf1226014422583bb121a) (ReplayFast.packedGroup 6 0x142e1404d80520114077887d05460aec17082d70c8a1a242e686a88063140c0774005913200140148031008a222c03f887d090a000c25285ef0bee2c042aa8bab098e083449188b1004e06e4026858c81df01fc4458045113200140148031000603bc45888c908c601440f040ef80fe222c02288990006044402880f701de145445a4111805221f207bc47f000601445eb8b010bde3054077851b116503be23181e080ff1f6c002807e81d708dc02b81de80ff07fc43f40459132001402288d90a3e247c494838703fe1fb2022c899000a011428f81ff004901ee13c858f0b61011602288d48063137446c88d5006201161c280448063137446a88d90006227c23188b7090a131417a851b0a2a129446f88e10be217bc59b8b0100622e644208861021e05fc03d806305a22fac0ac88d307962bea03dc5f70aaa17bc58085f1166e2364001889f08c622dc3f08027175601342c981b880bf000c231845f11650096012838907162472014c005113200a426e887e8053226400281f3079a237446c847f11aa00a40e1808103ee1f8402f88d108e2138a02fc003113e118c01a85c5074a236c23788df163e011628f88d6805307cc46c88d5071207dc3f04005805200143078043800621ec10b87fa800b010c0fb80051132010c022824d05f60bd402f8229048a090c1e582191266244c46384631855017e44c8043008a001402f807f03fa118c10c882d1852231a02fc05f0052010c01e8427079e01ec02a405f80be010a002c8990086147c077804503fa07dc00288c1070a147c4614005808a118c03f8005104e0e1428f8828800b1214002407f849a014a03dc2f501fa060a022c003147e22b402283850755011621284270006107c4568045114e22bc22e824d03ee2274614881b00a70f2c2714045800628fc1b788af08ba17242f781f702222272021c0291132011400180430c1e13640298a3f0fba22a43fe84871161014e10b880d100e1f4c5cb880480870934001807b01d603dc02188af1266189c489404381d603dc02a80430006086445688a900a60902022c02900060114075807f115a07f610c893281d7000c3ee82190fdd01fe0148045111e093403d80f7071201ec25385f30b5612f41ec407b847a248202ac00300aa0cf445740558432085c4074045849a000c295852908e2130c1a482028053222c02a8899000614ac0148a3f11fe00d426c892308fe0cfc0fe83a3098611bc49280450a3e2472014c0551132220c01484d900f5017e033805e80f72244027847f06f614ac10b81fd0746130c237807b06aa2cfa03dc035084e107c2128813008a147c404402991320154441837b08c2000c2958427083e00a41df84c308de136403d847f179e03242f887fd0676204a03dc0031162085c408402982ba226402a888306f61184001852906a600a43ee807b0fe22bf43f9833b018d01ee00187dd006a14ac23f81fd0746130c23787f3008a147c3f5402980aa220c014804f800621ea014c89906a603dc014837b08c214ac26c889108fe2f3c0fe85f10bee0e8c5938b370aaa03ac0dc807f00f6047c02784c308de05740e1842707a2026419d885510ea00fc4dc4353849a000c1014183812a060c5b2405580aa000c452821912090cfe28f858080ab093444c8003067e0dac23d8353047a0e9c001837b043222cc02a83ab8a3e22aa1d3c003074d0d4e0ae841f084e0ef4001852b0a5211f422c8353074f0864456435383861204242835311820e94352436b8a3622621a9c37b0b02145c493433f924224cc1bd851b02ba24cc001852b0a5211ec49e833f08fa121422c81c3118d0cfe00188af006a011428f892a867b086c3fe433b806a2c9c59b80eb09ee06e219cc47501010cbe0018200865b17c44d8419b823a066a16ac3c317fe2cca056c15d015a2a82162c15d01622c6214fc0ab02610a6e53d83eb15350a5e161831a8513030c50f8a4e850f14e413084e4847b000c51f821911a908c6181830b04c22d620fec461006a17120fdc09d020907e610d819e83df13dc4fe40f181e227da0eec42f016a06b20d3c42f034d076e539895b06ee29e20e8c36b12c10736589819c831f0c2c16a4181885610d20aec15d065a060453a415d82ba06040c783691511063e1978a8103030574197832d030229cc1b78a7883030d941bd8a8482bb0574616840f08261afa0b8cc0d023a15a42ed83ec82170e9c1d2810a82bb1ab45c386ab081a1ab2085c18f0a6103b61f5833e809b0134076838900f503fe027802702d601f2077c0ef15262a1c1b78a8281e303c44f983e513f903c61f483e714f903be0778a8906e62a02077c38506da2a12075c0350679025e0628864811704b4271405f884e2d1202ac339164e17c45d4404597422c742a1404188c215642a48b270882025a011c05317a9008621383d4800b17e45e8400381de000c00280ff0936310c010802303ba1fb2011c38306f61fa2010c7e5008a240a002c0ff00420014020800303da0704040847303a2008c0738427083e235407880eb077a201c5b1882680470704001808103a211dc03980230042001402081ef01de015448f88e710d6262c5b84055923e2494085884b094e2c742ac40239106008601180030382017a002c0410046000c0f781ed0382001423b808111ca244446980f7094e)))) (q (q (q (ReplayFast.packedGroup 6 0x1402080351132222c00680250a32013402a805b0045015600182f905da0a3c0c488590e461f6c0b388388047000c01188e51152245c48c884902fe3052011c05f00062dfc2f885ef166e15e401187dd0fc6158c3eb404191320014006800305da0be40fa80410a320a42020c899000a222c0068029008214640128003110a21ec441805508d9010601282f505f2011c1a7844500822d0400a810f1662144c15a404180060594442887b0c121f6a01ac899000a222c0068025006322141b788868053135444c8005111600341e6802585ea0be424d860d177a0fd415a8b2909aa0092013c03d0695009628c82f90c1a0fd417a849b177a0ad4594807303860204012847100060bec17a82590412092406b8187009a20e4443889511060dec020402580060bec17a847b16b609641048249007a035c04a400d801a00a40e18005004e020423a8523000a003401481c3004e020423a800305f20bb4148860d004a2f1c01a8509006100d60e1808108ea0154027402782ba003401280290386222c00280030a56109c294841f084a009c4538483006a09dc031849908b2177422d804d16fe011c2f78579018a2c541ab885d0fba012c02c8b5f055e043c0be881b15962cba031c5290d6e148a01ac42500060014006802505da0be401a850107fe1e845c18522806b05740148027084a109c001841f114e222c01281c30a5614a445a849908b2116c195402782ba0014014800d004a070c001852b0a520bb417c8425004e11d409e8459051e12641ff87a11116118c0028025001a009c09e832b11ca09ec424402782ba0014014800d038614ac294802708e2116424c8522804f00144458463004a009c4768913127a120c5bf827d0be217bc59b8579037200041ab402780060be417680050522222c2318029004e0034012803500c601342418b7f008e17bc2fb85790aaa0874062888102ba070c13e85fb102621d43f9806f021e05f400f829f012900d600182f905da00141488025113214dc3d14027801a0094014888b000a000c213841f084a22ac4748463006a243c5bf85f1166e158c426813d125e172c013802d0fd620240fa860f11ae08644954035800622ac002800d004a00a40e182ed05f202043068475052201f42918509178e00c65948bb30ee1003601280290386222c002800d1202025c04080c7000622ac01a8463164e2cdc2f081b9006201f204bc0031156118c294890f08da2dfc13b807d0be22c9c2f084ff006311bc25e892a801b0094014888b000a2264006804f110603bc472848308c62efc5bf8be50fc617c42f78845006215e404b40ef88c615d407780ff177e245c07b803508c614a45938b370bc206e413b84ff08de12f448940ff88c614a43f387f308da2dfc13b85f1164e178427f846f097a1fba077c0ef110903de2f88ad10a1e2462077c53f0aea118c294848308da2dfc13b85f10bde15e406280ef10aa13fc0fa846f022103be42c8031821e05f401c8ba2801b013c01480251116001444c80310386020407784a70be217dc59b85550ac607d40e1808100e6183424d8003084e107c26f84dd08f60ef459f825904c62cc400687e502c605dc07f81730292219a006c2f505f210945608b1b001a1f3c164883881df116c471803509be137447688e711de0e9423f85c4806300944458005113203bc01888cf11c605b407b8217100505b646784d9043223b207bc8ef167e11fc1aa40ef800a000c104888b0052070c040845b004a220c01a854b004a00a40e1808101de220c306889904ee225429f846f084a143c20180f7022200e45b4411190a2086442040f7884a100c0be883881df15d4441402591161604002888b0052000c0e180ef115603dc0408471125605b401240f78f1a243a077c373070a24341c280ef09e6183407b89230a46142426a8b2881ef009426281c3010211c40fa84e281df070c07788e90f1623cc1bf808108ea238a077c1c301de0dcc1c2837f01ee04444928163010224320b1c47508de241207bc38506e6070c07b815d0a5614a40b18917122a11d45aa411181de0dcc001847f0222058c48b88a9027a2124569817f9676158a088c0ef070a070c07bc081124a11d42c040ef81ee03bc0e18003115624bc0888163010211bc495816d843207d446b411182ba000c4558463038614ac2948475027a1164426847d093d03de0e1838b06ee0e0c497890f06722402077c1c30fd61fcc1b9837f0fce0ce43f24029800a000c102841f084e226407784df04c605b4002888b0dc600a407b83c302fe0d2c088417f807a044207bc2ed083e00dc0d48b7a805300a407b416d9132222c07786e309ba000c43d887d11222064075c46301d50446444887d1072300444140f790b221f44408bad111d03be002832e80ff0af418d4029807205f4014407d91d209f4497405580aa2202031c91704fa239202ac27d1129014600188cf113e09f446f404d8006013445188b304fe20ea026cb4704fa0a0442240458006015444f8801043a236a018c003041100a603182630129001644c888b000a146c02f400580fe22640148045111603bc43e80510576000c00289b10be217bc2fb8b37160215545d58515116a009c0dc807d04ce163c2ce82ab02da147c4984005911600a4022887d065a0134018888b005221f424281bb166e) (ReplayFast.packedGroup 6 0x1c27982d103820c3c177866a805f014400382d10142039c008801d038209dc017809300f6013405d82e7026e040205dc1c3038e1424159404d81ce070405082d1000e01ec028802f09e6024c0088277003a04dc00d801101760e7405c842f0326007422b804d18a501ee4c9827d133100be073801705a2070c0e3805100220254601802f029219ca017c2d10386071c02880e70022005c04a8c0303820b4400380e70386071c5ba861b05620c1c028866d0cd22ec403d827d005d01ee51c807b181101461688aac800f0b440e181c1040a03ac05082d101d2039c22784490386004400b8457003602540798007031a2ec409e836100a202e409584fe80a326544cc89a1133a263c4d1899b06fe0d62003c0eb01ce004400b809502ca0a6405082d1000e0c3c173844f038e07040be8149051e0d840288101133226244ce899304f61082080c011003602e41e080ba80a3070c0e08a51146a01444f740f3838600442888577056d03ae003830f171219d2028c27b0cd5001e07482d10142039c0e18011038a071c00d829905660ac400380b90ff61fe417f89990382264c008851113422ab44d1805113120a2c0be8b8a80a309ec2b181750b41001e0e182d1038e0ac407384490022071400b845700360a64556800700a213fa003c1c30022005c0e0801b083e0bb443d887d111606a461a8463090a05f41d1809506c60784003813f071e220a074c2d10142039c00881c5002e071c0e0801b134a224c5378895149202e4074805b01e6297c07582ff034227f413d82550d0903ae0e18a57061e0c3430d80eb13a503ce00d801105a2005c07380a1134a02e444a81c314ae07045248a6f112607140e3829904b203cc1878c03155a2a5c17f8095090a06841b184cb13f903ce0e18a570382292430d89d300ae2a5c231848507ba1282075c62d045a19ea074c1930201028607480a3014e028404e80f3156a0c9c05180a1013a043c075865e821f070453582d1148103ce334864f0cde09442178b25035603cc33640e98146029c050809d165603a4327866f0cda10bc12a81ab01e70c1433586670ce103a6166825715ad0326158815b0565028615d809d0022071400e81c70382029c051810f01d2028408881410296087443d82ff019228fc15c80f312aa03ac099839300e2188c4f6414b813a00440e2801d038e223c17f80c915160ae4079896301d604cc1c9807113f605d454a414181ce004400b80951559044643c821d111903ae008801d085e17fa064c6590c8e0c14181868b05861a6a050c10f01d604440738011002e025415d84530892070c0e08ad709b6137c2618a99014228d42428be101920e3c51d40a186c6028423184a70be22cdc0dc85cb0ac609dc2248011003a115c09b84ff13f903ae15d8aad0142029c0738011002e02541b181c30382294c51f8a8908c612142e28a7517d60e3c54040e981ce050407481c1147e08740e18011002e07042f281c306c62b5c54584db14a62a240758a8c82830c3c186861b0386004400b81c11382270c10e8217139e271426d8aad139a272c4e8809508c62db45a789c7071e2722087c0a30576070c0e38c03021e193a088c1c103860aec102410f8576043c04e89bf0576059405080a703820a644dd8125022225540798a3e824b1a2c27b86ae8223070c0e3842f178606ac0be82e70561043e04e89bf0892115c27f84530386071c0e08a49043a2a6c261842f178606ac54782e701e60ac40be896482030c1c1818b1680e3028c31b406980d201c45f640ff81121be207bc35b171903be0cd83370ad6173c1d640c781aa06ca062c303085a253c06281a8802b006400a805a818b2fcc01f8c108183281418e4097839a0c6a042c1170109018e5bb8160807f026401f806281032bec17381aa80fb12bc249801e80df14dc272406d868602dc1df4065833e14c404e84b51825018e0ae89b880bf0574554405d82ba2c1a02dc15d052501660ae812480ab0574513405182ba28a2027c15d187d01160ae814a808705740a0404182ba2ff201ac15d18b100c60ae81ca805b057460c402982ba2de2012c15d099d008e0ae8abc8043057425f401f82ba1162006c15d003d001600688990a26009401180051116008400688990006080443e851905f20bd41598881112a00c4443806d07121f6c0808c51030e21642af8838804b00144458021001a226428c805f0a2621f4440881917f6225a011c021001a222c00288990046000c43e887b1102206423180570bd60092011c0050042000c0118204804b144c44b4023800a0084001820100c201d40618005001a04040c3800305f20bb4147824d083e21ec44081a9107209ec3a6855b0dd50086002800300460824011802911320014445800d004a0bf417a8065005a06140468041008606d4010402d804600d444c800511160034012802d00820112021c04310fd0116001888510f62244443885908c601742a0404185ea01940148899000a222c0068025084e0bf41e7804101fa06d2020c02311321364022402d804a109c01684d9079e0154022402d804a000c0208055009e200444f88d3005a118c5bf85f1166e06e428c8050809f010425385f1009e2cdc02a82ed083e085c40185630fee00e40d580c080ab00dc2dd40419122129c44285ef0af2179c40c402383ea)) (q (ReplayFast.packedGroup 6 0x49c5234101819606ca067c3290201032e06780cb001904ce0338b21142904c629c80ec824b10345c3411587c610a207fc115170e10240498537082a192435880ff147a196a071c39d085606545d980e317762e3426b8b3907f6001421441158a6e2e2419483a3152210e453f83b7135a2a7c1d489a682230b04050410f84da0552085c35b08020b645fb83df07c21e5c01483450049040619284bd0c32173c1d840ff865205c206cc3a1072a0e6401e8020818b03fc3d140018002036201fc001007d01f6000807c815b0004062409580020b1202ec00101590166000805c809f000402c40458002013a021c001008901060008042806b00040204031800200d2016c001006100a6000802c804b0004014402380020092010c0010045007e00080208037000400f400d80020032003c1a505ce06da000c0010a8e001c000801a800f1a7c000800715ad01461828a1a8003098c000404d816a10bc06a8080803b02d46244017882610ea008c40d0301000613080110d3e0144126808900021a3c34a82bd0cce1ae2008c01114320132008ca190c2a014432a86410022005c00e8b89012a1a6403c8133044e1a72028c2610c620934319831d0b62184c0e381c1142e119c31784f305ae014414840f983ca091a06ec4e5095e139a06cc0dd01b20034022853481e7096401dc20700760802078c2730229002e007800b02bd01b6217806c81db0c040c74033806603b200ac00f002903a60dd81d680bb0c1402e405f84ea13c2028c1c1060a014402f400785ae001a064c289149e274411789c2810b0af4133828480c70d6c0314071821629fa028c467063a13cc2d880850529013602f80c905760c5402881c1009a13cc14a8117033a159c2d88070809b013423340c9862a014416b831500a2017c0e080e9043e025a02fc66300be024e29b8c0a80e3013418e405f8cb214dc229844f0892115c5c4865700be197419b8a7e809b093400dc01b05c22b5a00dc011003a070400d8071009a2b5c05c82d7026203c404989ed042e2622049c2550c4a18bc08d8628809b01c4008801d012604c4064804d13fd03260388093003a00440988449038607040798203012201341a780c913f227cc1bf89f681e7147c56b40f180e200740088131009a27c2038c07101270b5c56b407180e2151c0288ad705760b4400e8011026e03cc07881a714d6024c008801d026e070409240f38d1e03cc27b825514bd03ce0e086931812099c12a8ac30b5e28dc10985a481e31894087862e81d7099c2e640e994120c6a050cc5b181901c6224845709fd013602680710c95013602680f30d1901c631e81210c6d001e02880bb00a218542248011002e007422b8007060604c4050841309fe0254064834f01d201c403c80f080e3004400d80b9003a04c431e86250c6e01c42b6864a8143007430a801100a2001c18181310a76114c224845709fe10dc2158b5d0986028431e86370c96048408840a181421a3432e811b0221001e028853b059e18542248011002e007422b8b89012a10ec20684ff026e0d3c064815f01d204045f985990c5601e431e853b059e18fc16e8006817714ec12f40518c2a014432086850892004400e845709fe04dc05d869c80a3185422984490022007422b81c100a203e427f813701d6069c26181258222049425e8647023e1aba092ca4505022a6a088c9fb13fa12f409240eb8c2a03e40758625021f01ec31940f980a203ac30a862f0127114c2248011003a115c27f81370d1a069c3458351098612f414d89fa80a318542248011003a115c09884ff00a2024c328868d023a14dc4ff40938126047c079c11b0cb9024e4fe84f7012503c631786290c66046c0f740eb971211240088615069e007409b845709fe039c00b80950a6e070406480e900f2293431e40e98382256c4a48b8f12ca0fac34640c98022007409b844908ae13fc32186870d4e02ee08f81ee8143013407840518c2a014432540658ace184c03240938b06197203dca17161a0a5a028c63d0b1218da026c11d023e1942017c07902f5001e026801d002200bc098800703820144320807b162e211445182810bbe093456b407b80a2190431b8267009a0074008802f026201ec31c83110c76024c09d81af063616bc2cd85a5054e08cc115823513ca13744f340938c76099c0e080a1012614041548b610b5e093418c409384ce07040498a0f05522b14308830881270a9404989ea8143070c50580938242192a03dc04d14e101460268051061618e2028c007162e14e447d404d805e013402882bf057a1902028c63d05821a12026c26115ad001e008801d032a064c0178131009a19ac00e8017032a001c0ac81c30382014445c88a110c6210c152828111ea23c428788f880a3070c0e0805104f6216c14e889a80a320f414e8834809b00740038011032600bc098863f0ca61a0c08d8836800f0bcc0ca8006805f004400e81c7038204cc14740078386005c00e81c70191000607381c30022005c0e381c100360a6405082d1000e13cc028802f009a0ac403d805b052a02e40be8993132a02541b1846b1346129c0f085f10002125203dc1c305a2071c02682b1005e014403a80a10cd62ad4601807b012619e412880f90aba16d456b8261063a1a12049c02f165619aa03dc017003a030c310404d805e) (ReplayFast.packedGroup 6 0x1692034c0c701aa01a45fc8bc117d901be25e806f064902e6131817080df2a9430c404381a20532000c043000201bc05d80b90d96277c05e870701461c4409881350e4a15b439c40b98176277c05e817d01721c0c38684bd026209bc38b84f70e3902e605c825104c2265a05cc6c3026205d2021c00100de010a04dc94509cd01fe1828c17024e02540d540438002010c03f872f0e361b2c50c85b680ff01fc38c8c310d8901fe05586c880870004021872f0e36093c29b826314c1010e0008537147a026c03f8537147a12f410580ab0e621c1427781530e42093405c82d713c2010a03fc53700fe255c51e870280ff02ac387400180021534000871500fe1ca404489d70da101fe38a871f0416000439e823102a21c2a000c0010e5a062439a873d0e2a01fc394808901a61b4203fc325161a01fa000c18900021c520c4c73d0e6a02ac38f418381aa04120bfcae515e60e044bf417d814e02a4360411b82361d3c08f875e8237046c08e87a481e70b0c18b40dd808a06b2021c0dd0cfa130a000c2d104b2078c079800112ce010c25d417b849a088a0bbc4d109c901b62d7806d063905d607f8135131105ce12e8bf4817f035c2114037820a041c01b80be82e302440844153958e02a41344151897a2b1c05485650ad609bc2d2858704490536041810680df09640374133871e04ca019c4690065042e268850706ba267a080c35b021503661ad840f079e03640a840cb805200b2058c14d02a60252055c24f1849026e4ab8702810304dc04080b10156032c01081b2810304dc04d81010042032c040409b860a04bc0d2408195f60bc404d808082db2ca459884d107a5042e207810b0731059e594840116522ada02fc3df00bd058e1c88aec81e3053c078405f8a16017a0b0c42718ae00120aec2830a6505261c5837f12dd050620d8c22827b00a41ae8be082172fbc085404d881e0d6c0a0804c82170d6c085802101b62c3a091c1db02460da40e84123950a0e0c4ae410f832e079a07fc6c70daa1b3408d86ec81ef2ddc20340ed82ae053c00640eb8596043a067c35d0a0e101204dc41d013502b61ad839880630afc0754023828a0b84018852c802f033c1268017015a03b416f824d01ee105429b82e101fe13b429384fd0046139207fc2e109da149c07f852481db005c06780ed049a278a076c0cf015a09543e240cf819e185400b40cf815a033c04487ad063a16c43098a170fa1033e3e282db002d02e629b84e6815f02e406740178246005c05780ad04aa0c742d886131406135429b84e081d313e430280ec815f02bc0498122815f005c05680af155e159c2d88c3115fe1e5201ac03501d1002601a8008825700d422140ed806a169a057c123002e02b429b8a3d18621d8200bc0170e66048c057853d0e261cec4ef870901da1c9c277873e802f04ac09e8123015e005a067cc13140e2cd200bc123002e0574067877f015a028c0b040cf815a02940b08bd30ad6161c3b680cf0291058629e80ed017a04d44c4811b023a1ea200bc123015e005a0afc4f70a65005e00b874682bb096c037c4d500dd005e3b287610a7a02b407680170ea204d405e875b023e029c1eb898c827b04ac09e8122829709440a4c20b183504fe27d84fd005103be05283d701dd04f609e842b0eae060420487c1181a04742b4856f0bb6187429884b514460cd41f6413d8eae255c3de412b9432048e09180ad0f8a1d0c04487ad00f61f42091c12b0f0e1e6c11880ad0e861da404487ad13b215ac2c38539014609441058223096a048a095cb2b0f0d048e13084e681ff092c24c81e30a1903de12a8790819f09443b640ad81ee1b5c38080ad019e1bca07bca190e0102b636f8701015a1b5c4ab80af0df5033e4ab86fb0dbe019462085b115461b9a057c42b13b502162d88aa280db159430881f90a6100d607f86bb010a193403686a1006a1af405780a10b060aec1608691021e1a5a021c20f008502de06a8bba815f03fc33b408581fe19dc35e89e903aa18d433f80ff00da1a8401a80890d22094c18e85b10ace0b4c35d406d81fe1aec07f8035065201b4326811d010a18d4044869105a615a42ed8148810b03fc4eb867680db03fc33b8c0f0d7901361ad8be08063048c018403581fe00d433b403f885e064c1ce80f700da10a406680d107c2003201ac0ff0cca00d401f86a1010a2f0c0d286b5060a1a44067813d014e18d4069804d0cfd021607f8665006a1aec08b808505ce0bc40d5841d02961a44093812f006206bc35e809b0041021608b80ff007e1a8435d866502961a440958127025e193457d815f019618d201fc0ff0cca00d435d830b18422bec52e811701fe19940a5869101b6011201ac0ff006a0214350830b007e3042042c0ff010a193407f866502be18d405a815c810b03fc33280350346045c35d832916161a44193869709ee0fbc2a78084806b03fc35d8665027e1ad421780b7015e06a460b82e70d22052c08f864d006a06da0afc0ff0d76022403d869082bb04fc35a415b804206c20acc35f02ab02bc05b800c82970ca427b8a17165a0fba0a4c4f707dd04e604c818b027200dc00641418d020e541a08028827f0274067404d81fe093c18c85b10c260c9402686b4827b03fc16182bd0c9a0c9c34b403f807e06da09dc325049e2c4209bc3e1029a))) (q (q (ReplayFast.packedGroup 6 0xd60488bdc805f06240d7819b036225e2012c087136900862158160803f12245ec40079656001a00dc2c105861e72009c79f0f8600c43d74007800e006c0008039006a004c11881010076007c3c487ab00421e9a00fc05d01ce068c07982c30b6200bc2c2811f00e9006e01c842f073a04040ca80050316043c21484cd09a20f7c00f801b00820092017c05d062e16c42d9858500ee00bc03ac79902961f3202ec7930f8600843df403b8f461eec03d87c880732ad402e8767007600e402e87cc807301d4003803b0002025c00982bf00ba00e418580a102021f22050c0a513b215ac2ae83d700f203ec6138178812f1ed402ec00700760004009805d0eaa1ecc07781010f61017600380750076000427b8267057e09c43b1805d02021d7201dc03b007209845b3403b807200d4620830b012e2ca40508bbb09b60b7401d40a180720f2c1434097812e0f7c5f084db09b20c8c15682e90a0a0ffc28e84f0812f130409e801e80eb004c01a8075012e1e9c62082510f11025e01a87530026001c39480e70202031407787aa80eb00d401c8753000e1ca409a87ab023a14e41308a0c8073004c01a800716562ad401c87530e521e743cf8075058203843d54039800e2ad401c870b01461cd201cc035012e160c01c40978eb201ec3b340758f12094c3cf404f823a1eaa009c04f04c601d402789d70026035455f8035000e025c050870b01471cb415e8267058e1d02050c5830eaa00c43b340978ea61e7439482c1010302843d5407581aa031c0588104809f2ad437880070da206ac01ac04f000e00d403a871f0342000203ac035009e035455f89d701ce004c03a82bb05821e3c131831109aa2ae40cb815a80eb00d402789d701ce004c040807518821d2c050879880eb013c06a8263020a013c131803513ae039c009808101aa02740378311154e135455c82f705d60b5c132406f96921d2a01ac04f0102275c073801301aa2afc13b8007041601bc01a80010e161cb405b806d098a301a01ac22913ae2a8c2d785b10c3e16942b38613091a00d43aa80ab180e05643b14035837606740cf85310a5e043408c846509d600d42c884b9025500d660384c7013e00d2037c04f0102275c073801301aa2afc003806f00021c2c396824f016e0544036406f809e275c0738013010208a403a8aa30b62184c04b852f0a62119403780ab0ec501be2758aa30b62159c2d7858b037e09dc606806f0992131c074409793ae039c0098aa30b5e162c05b84c500dd01d62d280ac80df093c11d404f82622cac04480070da201bc36c804f023a1bfa037c0750dd20c1460b81a5085e02740374075822e1bd4374804f0db204bc00386d101d61bc416081371876009409d86fc809f001c36880eb0de21bd4160809680830d1c0a040398f3e069c3ac400788222e1c55982e1028a10440c8818d0072036c02083e108020f2c02780df000e27a40678ab103d62ad40ea8c0f00ea1d6436c874b0ea61d5412982bd1736294453685af046a275203ac14508222acc170819100ea030c55a89e903aa303c05186f10f5e1e3c129855a81472acc1708145082206340278117156a075460780a30f261acc04b40a395660b840a28411031a013c4f48117156a303c0c782e1028a10440c68117014e2acc1708145082206340278c0f0f3e1f0c133820b014616942b28560814f073457f405d89ee047c0ba4021814e12f41d9814a80271bd406a8abf0f5e27a439a8013010206d2009c6f504c6035401083a1079e00645958793002603640028195036604141fd805d086210a2010c0d516561e4c05481b3030602cc0104013802604a4054c7bf0152082c19284bd0c3200dc2c3817a836b1e7c01887c2836306bc1b78984835f06240cd838506da25ea0cdc389070e066a0c4c18914aa0e2c1ba8aee835b10ac51141ab8dde00c437f41a78b121f0a0bfc6e1011216243b9417d84c6081a055c74b01561d620aac47109cd051e294852b003503865ed8c0c809b019c1b040238046005c2088bb7000e1de2011c023002e10445db4023802e1044003817d085e0e7400b804d0822064c0708023000a058408783df0052202c0aa835f16ee0b840a3417d98621e0209cc17d0272069c0bf837d15d1069e1c48ae2834715c437a824f0dd101ae594806b1661063e37786f50de20af437786f114421bfa037c6f500de1bf20b0c39d085103860c984d5177603840b0418b832a2f841af816197c210bc1ce8161021e0d74214815507be062a011c39d02c21a8c0c740079566008c0a2800682932cc405e40d3849e034a09cc409029104a60688a42800f003c0948139000d01fe5fc807e801b076400641a1873a28720cdc37115e1065e04383c4831f0e745f082e506ba062e00f8be8815b16bc551403f807e00742948161098200a201fc305007d023e208808f015900ee100803b1379056626280b680fb0b5c13181cf05c50096012815917762e34260807c82b310bc1ce802517d205641e7403f885e00fa0bec14902f901ae03583d28293062c0a4817e83170de41c2838712e506264bf8a5506e625da0bec97112f905d614283370816165c2e883f082a707a400d4151898a08e20a6c26309cd049e0488106807f077405a839d007e0b52069c20b15462d4411040bd84c6023433040a981521d6205dc1bd037e) (ReplayFast.packedGroup 6 0xaec16b8080806b001c38a4031800e1de400380a300620b043ba4031804600ec1318a591586086c5a440118022006e00387788023006c0038787006a002c0038715004600ec0058007007200440518031007e1dca01ac0070ee9006e00387750036002c00082c1000e008c01d81730161006e3df84bd00161ebc011803b04c605cc0a684e502ee111c014807d00361e7c133805f0f85004e0058012803f1dd43b9803100c9002e00580230076098c00f8661004b2844024841700b1007e011808d0075002e011803b0822042c00581a102520522005c02300761044085800b003e01ac594816f16ee059a00fc023017a00ea005c08f0822098c26a808d08a2025a003c0230076007c003826317ba061406340078016007c00384188017008c01d82630016277400f8041081e00d401b80a3004a03540fd40379656098c02882d7032e02440b18c1f06a201da01ac0230076010459582630576024405c805702c6041c0b7808b00ed00965a487c4803f007c16b800a803f002c011803b00822cac1318197003e2ca4017808301222cc422280b2803f008c01d800b004a01041318207011a007c00387c50e860b043db401f800e008c01d800b004a01041318201040e02340e48b2b0e861f143db879b1612093c10580d30b5e035456c89e5003e08e2012c26315f1002e00380230076098c01a8037004600ec18f804104c6002c012805b0036010c0c1405b804a008c01d8263011a030a021ca6914ce024c05480a512b2298c532808701fa124c5dd834c804b0b8415d800b004600ec020831f1656098c06a8c05018e1344021806902da04141738b91019202740d4805a801700dc011803b0082009417080d5018e2ce40058019171a0d32012c0230076098c595804105c600dc01281d2806f008c01d80411656098c222803705c611e406a80c7024e01b201bc0230076098c01a82e1088a008c01d8263006e147c0aa80c700db2ce400c4037804600ec0208445032a098c002806d01aa301406380690086188408282e71722280408983b5035200da036c0a1009a025a011c31f01ce008a031c165019e0b0c020877280bf13dc0af815d0c2e07242ca8a11050a047c000405b80de1e4a020c0db01ce0ebc011403980ca1dd40888714804700e402080790ef200ec011877300ca01ec38a405384c60244104404f92b602a44b0404b93ea27e40498948808b012c02280ab015225b2025cadd12d60174570404592d2024c56f4033815629e2016ca2f015628b2015c0c512bd009e01381650a6e013a013c0270236059401580ff00a602b44c1402b84c6026a00cc019005629e404c8a84805702a40528a72801b098c182826d059630ec02f800d0522050c00a802b03e200cc1af804b00b5003661d84fd027e2aac01680cd001a0114078400d987613f409f802d019a0b2c136806306be0032031c50900c6055c06880f680c70b2c136800c80bf14241ad84d3081e055c0a7806307fe0254066841b00e1012e04a81cf02a608442d44033860a09b403a82910286005401581f100ed00ae2848bb1174e055c07680950b510026004804104c6022413b82990056093c3cd402b814601b44ab831d08ce03042d88567033a067c10a85a5021a13ac13585d307b6296a004c0410112037413b80a3017e098c03680090b622a8c3b740098176255c14c85670c2606740cf852f0a62045c015809f043a085427981f901e228dc2d2805f021a13ac13585450b7a174c004803307b6012c56d8b3d08f2033406540dd93c2010206dc9e10075028e0518748815f02f45088049805e012404b40a3800e1da200dc01b019e1cd200cca8114ea028c544400f8032003c05740d99666202c5828108819f006c3d782bf0f3d0316544805d14e9030e103820900b3183402c40b794d2298c0548a6681670d3c050401f8956007c24482370c0102160fb802e80cb004418f877680231e14032877d00221e0a032c06518621b72032c785010a14f4032408584be01963bb808500ca1df2042c7850a6e28f44ab874480cb1e140d0876b0a6e28f43a28065010902c63c0813b0edd029e2498b388143029c5428a93014229e2053c0b3014e02c453940b39506028c53b405d87060172058c37f00b902b61eb805c81570df402e40a986f60172053c37300b902961b7805c81470da402e40a186ce017204cc36500b9024e1c4805c80af02440be401f80ae007a011c0e7004501e63a4817f0f0901ce3b987150b061d2200dc01b0125004e009873480b31b3c03b405380f20172024c05300b211e450a81ed0092041c01d404988f201243678b5d071a10d2029c053025a07b4367817103da1b3c02c89ab00e60e3421a803a80a707b4029407388560ee40b8803a80b311e450a81ed01ea039c0508c370092028405183b900e6026402c83f28147039c5b140a183da11e450a80e4812f04e41cd805c81271cb415e8728805f0e64017805c80ef0e5c091805c80e30c1406e405d863e017404987b880bb01c404b805c80e30cc403886db00e201dc04b805d12ae1bdc0718065010a1b9204bca1900ed01c60388093824a01da038c26300ee14dc0498a3d0f8e026c02e8071152101de3bd80070f95013e027870b0e5204843a0404f8b72013c3a940758d9e2e1202ec75d024a1d6a020c08900771b8401cc007002d)) (q (ReplayFast.packedGroup 5 0x7fc0338038800f0064001c0010a3e00a400184e704c6005a001c00d076e000a002c02b0066013a001c0010a3e002a000c00100120034014801b000a01dc3068003005a00d4003400395aa1154199820500060082003c013001a00a4004800500ee1834000801d040a000c003802f073a003c4a381990229001e0c9800d0052002400280770c1a081c1268205000600b400d80450002292c017800700422f1425a801500220adc15080c10e5500560148511002a0c82009c00d005200ec002c00500ce00040308b8c800b006c0008009001a00a4002801318a90016000801d00122cca000c009001a00a400d8001004e18340028031004a007c01a8bf100ce0134290844d088a13fc01b80b702d200f44f94037830e0a3401b403d953202a45484035808a05ac027895e804b00940054005801a00f40028034807b00340138bbd089600340148027014e007c2704035801a009c22a8333177a111400d8029014e2b541e48025006a1382018c031001a009451880a9146500c60048a12804f002400cc00d003100260128009004a006c006803f007a011c0188026807f00940068031069500de1318200804f000411f8027009500b601b802d00ba024c51540338056024c019403b84c6030a01ccbc109c900de4a8894d0152254a01ac4c309620f42011c0250045001e0d68006801f003c00340218042001a018cc0b000d00be59a80068053103400340258a6e001a011c43b000d007e2198006803b10ac003401b882a001a009c01300ce006a009c0070302004c59a801b01fa2f045dd401b800e10ac59980fd1719004e003842b04c604cc5c680fd01b100460088013130202a44c3401380ba02ac57a401195d625d40498ae6801b104c003400b8872001a004ca3d000f008c01d800b017e003400484b50182001c127876e8017003418a800a801b0c7c00d4009804600ec003814d0a721de4011803b0022001c38a8035029a14e4005826309c61354004800d003a018c05840098a72002c003800900e500460468011082202ba008c08d004a02f2005c0130326008c008803b000e098c017800b05ae0c1400f83130062138c268807d005230ec01ac0070f0d00c6011803b04c6065c26c844b0cfa051c03584c3040e0e7c259808307a2033402a401f804600ec13180d709aa03e403f400b801600bc0008007003d00be0098023002200ec00e842f016a1304599805107e600c40d0802f016a10bc59982630a3e2c14104402f87e6008c01d8263005e021c503402f84062ca4017403184c602440298ac90206147c59480848027002c01a803700260b5c01840378016028c01a85830062) (ReplayFast.packedGroup 0 0x8c014800d0006000428f8007000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18112 : (runProg 6 (evenMask 217) (s18112,get4 s18112 0) p18112).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h16 h22 h31 h46 h47 h56 h62 h63 h64 h80 h84 h103 h104 h106 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u22 Z1509 22) 29) 62)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u41 := (R u47 (R u45 Z2302 45) 47)
  have u37 := (R u47 (R u45 Z2303 45) 47)
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u45 Z2385 45) 47) 63)
  have u43 := (R u63 (R u47 (R u45 Z2394 45) 47) 63)
  have u15 := (R u63 (R u47 (R u45 Z2398 45) 47) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s18112 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6056,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1037 84) u116 116),Z7202,(R (R u84 Z1037 84) u116 116),(R (R u84 Z1037 84) u116 116)⟩,(R Z2237 u111 111),Z3825⟩,⟨⟨(R Z167 u20 20),(R (R Z6308 u16 16) u80 80),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1327,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1327,Z1327⟩,(R u49 Z2577 49),(R Z4404 u48 48)⟩,⟨⟨Z385,Z6544,Z385,Z385⟩,(R u93 Z1527 93),Z2999,(R (R Z4889 u43 43) u48 48)⟩,⟨⟨Z595,(R Z6861 u104 104),Z595,Z595⟩,Z1833,Z3506,(R (R Z5280 u15 15) u48 48)⟩⟩,⟨⟨⟨Z35,Z6128,Z35,Z35⟩,⟨(R (R u22 Z1117 22) u30 30),Z7313,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,(R u109 Z2317 109),Z3881⟩,⟨⟨(R u22 Z259 22),Z6358,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1370,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1370,Z1370⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z4535 u48 48)⟩,⟨⟨Z478,(R Z6612 u104 104),Z478,Z478⟩,(R Z1655 u80 80),(R u124 (R Z3100 u116 116) 124),Z4980⟩,⟨⟨Z714,(R (R Z6939 u16 16) u80 80),Z714,Z714⟩,(R u109 (R u103 Z1912 103) 109),Z3582,(R Z5611 u43 43)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6188,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1193,(R (R Z7404 u16 16) u80 80),Z1193,Z1193⟩,(R u49 Z2496 49),Z4078⟩,⟨⟨(R Z299 u86 86),(R Z6420 u104 104),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1419,(R Z7516 u116 116),Z1419,Z1419⟩,(R u120 Z2772 120),Z4733⟩,⟨⟨Z543,Z6696,Z543,Z543⟩,Z1750,Z3318,(R (R Z5037 u48 48) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7068 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z1973 u104 104),Z3635,(R (R Z5732 u43 43) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6248,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,(R u49 Z2525 49),(R Z4169 u48 48)⟩,⟨⟨(R u103 Z345 103),Z6488,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7706 u104 104) u116 116),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u120 (R (R Z2887 u104 104) u116 116) 120),(R (R Z4779 u15 15) u48 48)⟩,⟨⟨Z563,(R (R (R Z6787 u16 16) u80 80) u116 116),Z563,Z563⟩,Z1815,Z3433,(R Z5159 u43 43)⟩,⟨⟨(R Z960 u20 20),Z7093,(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2122 109),Z3756,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6074,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z7209 u116 116),(R (R u84 Z1041 84) u116 116),(R (R u84 Z1041 84) u116 116)⟩,Z2242,Z3854⟩,⟨⟨(R u84 Z181 84),(R (R Z6324 u16 16) u80 80),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1348,(R (R (R (R Z7462 u16 16) u80 80) u104 104) u116 116),Z1348,Z1348⟩,(R u49 Z2588 49),Z4431⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6560,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,(R u93 Z1581 93),(R u124 Z3035 124),(R Z4915 u43 43)⟩,⟨⟨(R Z612 u80 80),(R (R Z6902 u16 16) u80 80),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1837,Z3533,(R Z5516 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6144,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z7323,Z1148,Z1148⟩,(R (R u109 Z2328 109) u111 111),Z3978⟩,⟨⟨(R u22 Z267 22),Z6368,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1382 u31 31),Z7492,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4563 u106 106)⟩,⟨⟨Z496,(R Z6632 u116 116),Z496,Z496⟩,(R u49 (R u1 Z1669 1) 49),(R u109 (R u93 Z3150 93) 109),(R Z4986 u48 48)⟩,⟨⟨(R Z720 u80 80),Z6946,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1940,Z3594,(R (R Z5632 u43 43) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6200,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1198,(R (R Z7408 u16 16) u80 80),Z1198,Z1198⟩,(R u113 Z2510 113),Z4087⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z6436,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u84 Z1441 84),Z7524,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u63 Z2805 63),Z4740⟩,⟨⟨Z548,(R (R Z6749 u16 16) u80 80),Z548,Z548⟩,(R Z1759 u106 106),Z3326,(R (R Z5068 u15 15) u48 48)⟩,⟨⟨Z883,(R (R Z7073 u16 16) u80 80),Z883,Z883⟩,(R u103 Z2016 103),Z3645,(R (R Z5769 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6260,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u49 Z2530 49),(R Z4198 u15 15)⟩,⟨⟨Z357,Z6508,Z357,Z357⟩,⟨(R u93 Z1485 93),(R Z7748 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2895 49),(R Z4821 u48 48)⟩,⟨⟨Z568,Z6829,Z568,Z568⟩,Z1821,Z3454,(R (R Z5178 u43 43) u48 48)⟩,⟨⟨(R u84 Z971 84),Z7174,(R u84 Z971 84),(R u84 Z971 84)⟩,Z2152,Z3771,(R Z6000 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1088 93),(R (R Z7293 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u124 Z2278 124),Z3873⟩,⟨⟨(R u84 Z186 84),(R (R Z6336 u16 16) u80 80),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1355,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z1355,Z1355⟩,(R u113 Z2612 113),(R Z4451 u48 48)⟩,⟨⟨(R u65 Z441 65),(R Z6580 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1593 93),(R u124 Z3081 124),(R Z4928 u15 15)⟩,⟨⟨(R Z616 u80 80),Z6918,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1853,Z3559,(R Z5536 u43 43)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6160,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z7376 u64 64) u104 104),Z1158,Z1158⟩,(R (R Z2381 u106 106) u126 126),Z4006⟩,⟨⟨Z284,Z6388,Z284,Z284⟩,⟨Z1407,Z7503,Z1407,Z1407⟩,(R u113 Z2713 113),(R Z4595 u106 106)⟩,⟨⟨Z506,Z6648,Z506,Z506⟩,(R u113 (R u65 Z1704 65) 113),(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64),(R Z5005 u106 106)⟩,⟨⟨(R Z771 u80 80),Z6952,(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1949 u37 37) u46 46),Z3615,(R Z5667 u48 48)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6216,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1204 22),(R (R Z7412 u16 16) u80 80),(R u22 Z1204 22),(R u22 Z1204 22)⟩,(R u113 Z2515 113),Z4138⟩,⟨⟨(R u103 Z333 103),Z6456,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z7548,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u120 (R u103 Z2819 103) 120),(R Z4746 u48 48)⟩,⟨⟨Z555,(R Z6771 u104 104),Z555,Z555⟩,(R Z1763 u106 106),Z3351,(R Z5121 u43 43)⟩,⟨⟨(R u84 Z925 84),(R (R Z7078 u16 16) u80 80),(R u84 Z925 84),(R u84 Z925 84)⟩,(R (R (R u103 Z2027 103) u104 104) u111 111),Z3677,(R (R (R Z5838 u43 43) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6276,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2554 113),(R (R Z4226 u15 15) u106 106)⟩,⟨⟨Z365,Z6522,Z365,Z365⟩,⟨(R u93 Z1490 93),(R Z7776 u116 116),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2942,(R Z4844 u48 48)⟩,⟨⟨Z579,Z6841,Z579,Z579⟩,Z1825,Z3488,(R Z5237 u15 15)⟩,⟨⟨(R u84 Z1018 84),(R (R Z7190 u16 16) u80 80),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R Z2162 u46 46),Z3794,Z6016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6112 u16 16) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1108 22),Z7308,(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R Z2290 u106 106),Z3877⟩,⟨⟨(R u65 Z221 65),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u116 116),Z1360,Z1360⟩,(R u113 Z2616 113),Z4514⟩,⟨⟨Z470,Z6596,Z470,Z470⟩,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u124 Z3090 124),Z4968⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R (R Z1869 u104 104) u116 116),Z3570,(R (R Z5567 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6176 u16 16) u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1169 u31 31),(R (R Z7400 u16 16) u80 80),(R Z1169 u31 31),(R Z1169 u31 31)⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z4054 u15 15)⟩,⟨⟨(R Z294 u86 86),Z6406,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1411,(R Z7511 u64 64),Z1411,Z1411⟩,(R u62 (R u22 Z2743 22) 62),(R (R Z4654 u48 48) u106 106)⟩,⟨⟨(R Z511 u106 106),(R Z6668 u116 116),(R Z511 u106 106),(R Z511 u106 106)⟩,Z1733,(R u124 (R u120 Z3308 120) 124),(R Z5022 u106 106)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6956,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1968,Z3619,(R Z5711 u43 43)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6236 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z7423 u16 16) u80 80),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,(R u113 Z2521 113),Z4154⟩,⟨⟨Z340,(R Z6472 u116 116),Z340,Z340⟩,⟨(R u124 Z1455 124),Z7567,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u120 Z2868 120),(R Z4763 u48 48)⟩,⟨⟨Z559,(R (R Z6782 u16 16) u80 80),Z559,Z559⟩,(R Z1789 u43 43),Z3385,(R Z5143 u48 48)⟩,⟨⟨Z954,Z7085,Z954,Z954⟩,(R (R Z2053 u39 39) u56 56),Z3696,Z5968⟩⟩,⟨⟨⟨Z159,(R (R Z6294 u16 16) u80 80),Z159,Z159⟩,⟨Z1316,(R (R (R Z7447 u16 16) u80 80) u116 116),Z1316,Z1316⟩,(R u113 Z2558 113),Z4370⟩,⟨⟨(R Z374 u16 16),(R Z6530 u64 64),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u93 Z1495 93),(R Z2970 u60 60),(R Z4863 u48 48)⟩,⟨⟨(R Z586 u16 16),Z6849,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1829,Z3498,(R (R Z5263 u15 15) u48 48)⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u84 Z1026 84),(R u84 Z1026 84)⟩,Z2225,Z3800,(R (R Z6042 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6060,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1038 84) u116 116),Z7203,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,(R Z2238 u111 111),Z3830⟩,⟨⟨(R u84 Z173 84),(R (R Z6312 u16 16) u80 80),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1329 u30 30),(R (R Z7454 u16 16) u80 80),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u49 Z2578 49),Z4422⟩,⟨⟨(R Z402 u104 104),(R Z6548 u116 116),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u93 Z1529 93),(R u63 Z3012 63),Z4907⟩,⟨⟨Z599,(R (R Z6862 u64 64) u104 104),Z599,Z599⟩,Z1834,Z3527,(R (R (R Z5292 u15 15) u43 43) u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6132,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u22 Z1119 22) u30 30),(R Z7314 u116 116),(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,(R u109 Z2322 109),Z3973⟩,⟨⟨(R u22 Z261 22),Z6360,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1375,Z7489,Z1375,Z1375⟩,(R (R Z2651 u20 20) u56 56),(R Z4536 u48 48)⟩,⟨⟨Z486,(R Z6616 u104 104),Z486,Z486⟩,(R Z1656 u80 80),(R u124 (R Z3102 u116 116) 124),Z4981⟩,⟨⟨Z715,(R (R (R Z6940 u16 16) u80 80) u116 116),Z715,Z715⟩,Z1924,Z3585,(R Z5612 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6190,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R (R (R Z7405 u16 16) u80 80) u116 116),Z1195,Z1195⟩,(R u49 Z2505 49),Z4082⟩,⟨⟨Z300,Z6424,Z300,Z300⟩,⟨Z1425,Z7518,Z1425,Z1425⟩,(R (R Z2785 u86 86) u126 126),(R Z4734 u15 15)⟩,⟨⟨Z544,Z6704,Z544,Z544⟩,Z1751,Z3320,(R (R Z5042 u43 43) u48 48)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7069 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1974 u104 104),Z3639,(R (R Z5733 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6250,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 (R u84 Z1246 84) 120),(R (R Z7434 u16 16) u80 80),(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,(R u49 Z2526 49),(R Z4170 u48 48)⟩,⟨⟨(R u103 Z346 103),Z6496,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1477 29),(R Z7741 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u120 (R (R Z2889 u104 104) u116 116) 120),Z4814⟩,⟨⟨Z564,(R (R Z6788 u16 16) u80 80),Z564,Z564⟩,Z1818,Z3434,(R Z5160 u48 48)⟩,⟨⟨(R u84 Z967 84),(R Z7094 u64 64),(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z2133 u106 106),Z3763,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6076,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 (R u22 Z1044 22) 29),Z7216,(R u29 (R u22 Z1044 22) 29),(R u29 (R u22 Z1044 22) 29)⟩,Z2257,Z3861⟩,⟨⟨(R u84 Z183 84),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1352,(R (R (R Z7463 u16 16) u80 80) u104 104),Z1352,Z1352⟩,(R u49 Z2589 49),Z4434⟩,⟨⟨Z406,Z6564,Z406,Z406⟩,(R u93 Z1582 93),Z3041,(R Z4916 u48 48)⟩,⟨⟨(R Z613 u80 80),Z6903,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1838,Z3536,Z5522⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6148 u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,(R Z7354 u104 104),Z1149,Z1149⟩,(R u109 Z2357 109),(R Z3982 u15 15)⟩,⟨⟨Z275,Z6376,Z275,Z275⟩,⟨(R Z1383 u31 31),Z7494,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2682 49),(R Z4568 u43 43)⟩,⟨⟨Z497,Z6636,Z497,Z497⟩,(R u49 (R u1 Z1675 1) 49),(R u109 (R u93 Z3151 93) 109),Z4991⟩,⟨⟨(R Z721 u80 80),Z6948,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1943,Z3595,(R (R Z5633 u48 48) u106 106)⟩⟩,⟨⟨⟨Z88,(R Z6204 u104 104),Z88,Z88⟩,⟨Z1199,(R (R Z7409 u16 16) u80 80),Z1199,Z1199⟩,(R u113 Z2511 113),(R Z4094 u106 106)⟩,⟨⟨Z328,Z6440,Z328,Z328⟩,⟨(R u124 Z1443 124),Z7532,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R Z2810 u39 39) u56 56),Z4742⟩,⟨⟨Z550,Z6766,Z550,Z550⟩,(R Z1760 u106 106),Z3328,(R Z5110 u48 48)⟩,⟨⟨(R Z907 u20 20),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u103 Z2022 103),Z3649,(R (R Z5774 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6264 u104 104),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1278,(R (R Z7439 u16 16) u80 80),Z1278,Z1278⟩,(R u49 Z2531 49),(R Z4202 u15 15)⟩,⟨⟨Z359,(R Z6512 u116 116),Z359,Z359⟩,⟨(R u93 Z1486 93),(R Z7757 u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2902 49),Z4828⟩,⟨⟨Z573,(R Z6831 u104 104),Z573,Z573⟩,Z1822,Z3455,(R (R Z5228 u15 15) u106 106)⟩,⟨⟨Z988,Z7177,Z988,Z988⟩,Z2156,Z3773,Z6004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6092,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1102 22),(R (R Z7297 u16 16) u80 80),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u124 Z2285 124),Z3874⟩,⟨⟨(R u84 Z187 84),(R (R Z6338 u16 16) u80 80),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1356,(R (R (R Z7468 u16 16) u80 80) u116 116),Z1356,Z1356⟩,(R u113 Z2613 113),(R Z4486 u106 106)⟩,⟨⟨(R u65 Z447 65),Z6584,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1604 u127 127),(R u124 Z3084 124),(R (R Z4931 u15 15) u43 43)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z1859,Z3561,(R Z5537 u48 48)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6164,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z7387 u64 64) u116 116),Z1160,Z1160⟩,Z2473,(R Z4022 u106 106)⟩,⟨⟨Z286,Z6392,Z286,Z286⟩,⟨Z1408,Z7505,Z1408,Z1408⟩,(R u113 Z2714 113),(R Z4602 u48 48)⟩,⟨⟨(R Z507 u106 106),(R Z6656 u116 116),(R Z507 u106 106),(R Z507 u106 106)⟩,(R u113 (R u65 Z1705 65) 113),(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62),(R Z5006 u43 43)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z6953 u116 116),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R Z1950 u46 46),Z3616,(R Z5675 u48 48)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6220,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1209,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1209,Z1209⟩,(R u113 Z2517 113),Z4142⟩,⟨⟨Z334,Z6460,Z334,Z334⟩,⟨Z1451,Z7550,Z1451,Z1451⟩,(R u120 Z2820 120),Z4755⟩,⟨⟨Z556,(R Z6773 u116 116),Z556,Z556⟩,Z1765,Z3352,(R Z5122 u48 48)⟩,⟨⟨(R Z934 u86 86),(R (R Z7079 u16 16) u80 80),(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R (R u103 Z2028 103) u104 104) u111 111),Z3689,Z5956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R Z7444 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2555 113),(R (R Z4230 u15 15) u43 43)⟩,⟨⟨Z366,Z6524,Z366,Z366⟩,⟨(R u93 Z1491 93),(R (R Z7797 u104 104) u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,Z2946,(R Z4853 u43 43)⟩,⟨⟨Z580,(R Z6842 u116 116),Z580,Z580⟩,Z1826,Z3489,(R (R Z5242 u15 15) u48 48)⟩,⟨⟨(R u84 Z1020 84),(R (R Z7192 u16 16) u80 80),(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z2219,Z3795,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1111 22),Z7309,(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u109 Z2314 109),Z3878⟩,⟨⟨Z244,Z6350,Z244,Z244⟩,⟨Z1362,(R (R Z7480 u16 16) u80 80),Z1362,Z1362⟩,(R u113 Z2617 113),Z4518⟩,⟨⟨Z471,(R Z6600 u64 64),Z471,Z471⟩,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R u124 Z3091 124),Z4970⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R (R Z6936 u16 16) u80 80),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,(R (R Z1870 u104 104) u116 116),Z3572,(R (R Z5572 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6180,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1170 u31 31),(R (R Z7401 u16 16) u80 80),(R Z1170 u31 31),(R Z1170 u31 31)⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z4066⟩,⟨⟨(R Z296 u86 86),Z6408,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1413,Z7512,Z1413,Z1413⟩,(R u62 (R u22 Z2752 22) 62),(R (R Z4655 u48 48) u106 106)⟩,⟨⟨Z512,Z6676,Z512,Z512⟩,Z1735,(R u124 Z3309 124),(R Z5023 u43 43)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6957,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1969,Z3620,(R Z5712 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6238,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 Z1236 120),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u120 Z1236 120),(R u120 Z1236 120)⟩,Z2522,Z4155⟩,⟨⟨(R u103 Z341 103),Z6476,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u84 Z1456 84),(R Z7644 u104 104),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u120 Z2870 120),(R Z4774 u15 15)⟩,⟨⟨Z560,(R (R Z6783 u16 16) u80 80),Z560,Z560⟩,(R u103 Z1796 103),Z3393,(R Z5151 u43 43)⟩,⟨⟨(R Z957 u20 20),Z7086,(R Z957 u20 20),(R Z957 u20 20)⟩,(R (R (R Z2054 u39 39) u48 48) u56 56),Z3710,(R (R Z5972 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z6296 u16 16) u80 80),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1321,(R (R Z7448 u16 16) u80 80),Z1321,Z1321⟩,(R Z2574 u116 116),Z4378⟩,⟨⟨(R Z375 u16 16),(R Z6532 u64 64),(R Z375 u16 16),(R Z375 u16 16)⟩,(R u93 Z1497 93),(R u124 Z2976 124),(R Z4870 u43 43)⟩,⟨⟨(R Z591 u16 16),(R Z6850 u116 116),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1830,Z3501,(R (R Z5272 u15 15) u48 48)⟩,⟨⟨(R u84 Z1027 84),(R (R Z7197 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2230,Z3808,(R (R Z6044 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6068,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1039 84) u116 116),Z7204,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,(R Z2240 u111 111),Z3847⟩,⟨⟨(R u84 Z177 84),(R (R Z6316 u16 16) u80 80),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1330 u30 30),(R (R (R Z7455 u16 16) u80 80) u116 116),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u49 Z2579 49),Z4426⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6552,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,(R u93 Z1532 93),(R u124 Z3028 124),Z4910⟩,⟨⟨Z600,(R Z6863 u116 116),Z600,Z600⟩,Z1835,Z3528,(R (R (R Z5293 u15 15) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6136,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 Z1120 22) u30 30),Z7316,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,(R u109 Z2323 109),Z3974⟩,⟨⟨Z262,Z6364,Z262,Z262⟩,⟨Z1380,Z7490,Z1380,Z1380⟩,(R (R Z2652 u20 20) u60 60),Z4554⟩,⟨⟨Z488,(R Z6620 u104 104),Z488,Z488⟩,(R Z1657 u80 80),(R u124 (R Z3103 u116 116) 124),Z4982⟩,⟨⟨(R Z718 u80 80),(R (R Z6943 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1936,Z3589,(R Z5618 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6192,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1196,(R (R Z7406 u16 16) u80 80),Z1196,Z1196⟩,(R u113 Z2506 113),Z4083⟩,⟨⟨Z303,(R Z6428 u116 116),Z303,Z303⟩,⟨(R (R Z1437 u20 20) u60 60),Z7520,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,Z2787,Z4737⟩,⟨⟨Z545,(R (R Z6716 u16 16) u80 80),Z545,Z545⟩,Z1754,Z3323,(R (R Z5066 u15 15) u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7070 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1976 u104 104),Z3641,(R (R Z5738 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6252,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R (R Z7435 u16 16) u80 80),Z1254,Z1254⟩,(R u49 Z2527 49),(R Z4171 u48 48)⟩,⟨⟨Z347,Z6500,Z347,Z347⟩,⟨(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R Z7742 u104 104) u116 116),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1483 u13 13) 29) u30 30) u31 31) u61 61)⟩,(R u120 (R (R Z2891 u104 104) u116 116) 120),Z4816⟩,⟨⟨Z565,(R (R Z6790 u16 16) u80 80),Z565,Z565⟩,Z1819,Z3451,(R (R Z5172 u43 43) u106 106)⟩,⟨⟨(R u84 Z968 84),Z7107,(R u84 Z968 84),(R u84 Z968 84)⟩,Z2150,Z3765,Z5992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6080 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),(R Z7237 u64 64),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u124 Z2274 124),Z3866⟩,⟨⟨(R u84 Z184 84),(R (R Z6330 u16 16) u80 80),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1353,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1353,Z1353⟩,(R u49 Z2590 49),(R Z4442 u106 106)⟩,⟨⟨(R u1 Z414 1),(R Z6572 u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u93 Z1590 93),(R Z3051 u127 127),(R Z4923 u15 15)⟩,⟨⟨(R Z614 u80 80),(R Z6909 u104 104),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1846,Z3540,(R Z5526 u43 43)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6152,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R Z7356 u116 116),Z1154,Z1154⟩,(R u109 Z2359 109),Z3994⟩,⟨⟨Z277,(R Z6380 u116 116),Z277,Z277⟩,⟨Z1394,(R Z7495 u116 116),Z1394,Z1394⟩,(R (R Z2705 u37 37) u61 61),(R Z4572 u48 48)⟩,⟨⟨Z499,Z6640,Z499,Z499⟩,(R u113 (R u65 Z1695 65) 113),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R Z4997 u48 48)⟩,⟨⟨Z722,Z6949,Z722,Z722⟩,(R (R Z1946 u37 37) u46 46),Z3613,(R (R Z5638 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6208,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1201,Z1201⟩,(R u113 Z2512 113),(R Z4103 u48 48)⟩,⟨⟨(R u103 Z330 103),Z6444,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u84 Z1444 84),(R Z7533 u116 116),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u120 (R u103 Z2816 103) 120),(R Z4744 u106 106)⟩,⟨⟨Z551,Z6769,Z551,Z551⟩,Z1761,Z3337,Z5117⟩,⟨⟨(R u84 Z923 84),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u84 Z923 84),(R u84 Z923 84)⟩,(R (R (R u103 Z2024 103) u104 104) u111 111),Z3651,(R (R Z5797 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6268,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R (R Z7440 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2532 49),(R Z4210 u15 15)⟩,⟨⟨Z360,Z6516,Z360,Z360⟩,⟨(R u93 Z1488 93),(R Z7769 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2921 113),(R Z4831 u106 106)⟩,⟨⟨Z574,(R Z6833 u116 116),Z574,Z574⟩,Z1823,Z3456,(R (R Z5229 u15 15) u43 43)⟩,⟨⟨(R u84 Z1016 84),(R (R Z7188 u16 16) u80 80),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R Z2158 u41 41) u46 46),Z3774,(R Z6008 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6096,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1105 22),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u124 Z2287 124),Z3875⟩,⟨⟨Z189,(R (R Z6340 u16 16) u80 80),Z189,Z189⟩,⟨Z1357,(R (R Z7469 u16 16) u80 80),Z1357,Z1357⟩,(R u113 Z2614 113),(R Z4494 u48 48)⟩,⟨⟨Z455,Z6588,Z455,Z455⟩,Z1606,(R u124 Z3085 124),(R (R Z4932 u15 15) u48 48)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R (R Z1865 u104 104) u116 116),Z3566,(R Z5553 u43 43)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6170,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1161,(R (R Z7398 u16 16) u80 80),Z1161,Z1161⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z4031 u48 48)⟩,⟨⟨Z288,Z6396,Z288,Z288⟩,⟨Z1409,(R Z7506 u116 116),Z1409,Z1409⟩,Z2734,(R Z4603 u48 48)⟩,⟨⟨(R Z508 u106 106),(R Z6660 u116 116),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1712,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5007 u48 48)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z6954,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1957,Z3617,(R (R Z5688 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6224,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u22 Z1215 22),(R (R Z7419 u16 16) u80 80),(R u22 Z1215 22),(R u22 Z1215 22)⟩,(R u113 Z2518 113),Z4146⟩,⟨⟨(R u103 Z335 103),(R Z6464 u104 104),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u124 Z1452 124),(R Z7555 u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u120 (R u103 Z2823 103) 120),(R Z4761 u106 106)⟩,⟨⟨Z557,(R (R Z6779 u16 16) u80 80),Z557,Z557⟩,(R (R Z1786 u39 39) u43 43),Z3357,(R Z5133 u48 48)⟩,⟨⟨Z936,Z7082,Z936,Z936⟩,(R (R u103 Z2029 103) u111 111),Z3691,Z5960⟩⟩,⟨⟨⟨Z141,Z6284,Z141,Z141⟩,⟨(R u93 Z1293 93),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2556 113),(R (R Z4234 u15 15) u48 48)⟩,⟨⟨Z369,Z6526,Z369,Z369⟩,⟨(R u93 Z1492 93),(R (R Z7806 u104 104) u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u62 Z2952 62),(R Z4854 u48 48)⟩,⟨⟨Z581,Z6846,Z581,Z581⟩,Z1827,Z3495,(R (R Z5253 u15 15) u48 48)⟩,⟨⟨(R u84 Z1021 84),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z2223,Z3797,Z6024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6120,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1114 22),Z7310,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u109 Z2315 109),Z3879⟩,⟨⟨Z247,Z6352,Z247,Z247⟩,⟨Z1368,(R (R Z7481 u16 16) u80 80),Z1368,Z1368⟩,(R Z2626 u116 116),(R Z4526 u106 106)⟩,⟨⟨Z472,(R Z6604 u104 104),Z472,Z472⟩,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R u124 Z3094 124),(R Z4972 u106 106)⟩,⟨⟨(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R (R Z6937 u16 16) u80 80),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z694 u13 13) u16 16) u30 30) u46 46)⟩,(R u109 (R u103 Z1899 103) 109),Z3574,(R Z5593 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6182,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1172 u31 31),(R (R Z7402 u16 16) u80 80),(R Z1172 u31 31),(R Z1172 u31 31)⟩,(R u49 Z2490 49),Z4070⟩,⟨⟨(R Z297 u86 86),Z6412,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1414,Z7513,Z1414,Z1414⟩,(R u62 (R u22 Z2754 22) 62),(R (R Z4675 u43 43) u48 48)⟩,⟨⟨(R Z536 u43 43),Z6680,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1736,(R u120 Z3310 120),(R Z5024 u48 48)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7039,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1971 u104 104),Z3632,(R Z5719 u43 43)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6240,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u120 Z1237 120),(R (R Z7430 u16 16) u80 80),(R u120 Z1237 120),(R u120 Z1237 120)⟩,(R u49 Z2523 49),(R Z4162 u106 106)⟩,⟨⟨Z343,Z6480,Z343,Z343⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z7689 u104 104),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u120 Z2875 120),(R (R Z4777 u15 15) u106 106)⟩,⟨⟨Z561,(R (R Z6784 u16 16) u80 80),Z561,Z561⟩,(R u103 Z1808 103),Z3395,(R Z5152 u48 48)⟩,⟨⟨(R Z958 u20 20),Z7088,(R Z958 u20 20),(R Z958 u20 20)⟩,(R (R (R Z2055 u39 39) u48 48) u56 56),Z3713,Z5976⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6300 u16 16) u80 80),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1322,(R (R Z7450 u16 16) u80 80),Z1322,Z1322⟩,Z2575,(R Z4402 u48 48)⟩,⟨⟨Z380,Z6536,Z380,Z380⟩,(R u93 Z1498 93),(R u124 Z2987 124),(R Z4871 u48 48)⟩,⟨⟨Z593,(R Z6856 u104 104),Z593,Z593⟩,Z1831,Z3503,(R (R Z5278 u15 15) u106 106)⟩,⟨⟨(R u84 Z1029 84),(R (R Z7199 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2235,Z3821,Z6048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z6072 u104 104),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u84 Z1040 84) u116 116),Z7208,(R (R u84 Z1040 84) u116 116),(R (R u84 Z1040 84) u116 116)⟩,(R Z2241 u111 111),Z3848⟩,⟨⟨(R u84 Z179 84),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1347,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1347,Z1347⟩,(R u49 Z2587 49),Z4430⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6556,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,(R u93 Z1580 93),(R u124 Z3033 124),Z4912⟩,⟨⟨Z606,(R Z6872 u116 116),Z606,Z606⟩,Z1836,Z3531,(R (R (R Z5298 u15 15) u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6140 u104 104),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 Z1121 22) u30 30),Z7318,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,(R u109 Z2325 109),Z3975⟩,⟨⟨(R u22 Z263 22),Z6366,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1381 u31 31),Z7491,(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4562 u106 106)⟩,⟨⟨Z491,(R Z6624 u104 104),Z491,Z491⟩,(R Z1658 u80 80),(R u124 (R Z3104 u116 116) 124),(R Z4985 u43 43)⟩,⟨⟨(R Z719 u80 80),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1937,Z3591,(R Z5620 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6196,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1197,(R (R Z7407 u16 16) u80 80),Z1197,Z1197⟩,(R u113 Z2508 113),Z4086⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z6432,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1440,Z7522,Z1440,Z1440⟩,(R u63 Z2802 63),Z4738⟩,⟨⟨Z547,(R (R Z6733 u16 16) u80 80),Z547,Z547⟩,Z1757,Z3325,(R (R Z5067 u15 15) u43 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7072 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u103 Z2015 103),Z3642,(R Z5755 u43 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6256,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2529 49),(R Z4172 u48 48)⟩,⟨⟨Z353,(R Z6504 u104 104),Z353,Z353⟩,⟨(R u93 Z1484 93),(R Z7746 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u120 (R (R Z2892 u104 104) u116 116) 120),(R Z4820 u43 43)⟩,⟨⟨Z567,Z6809,Z567,Z567⟩,Z1820,Z3452,(R (R Z5173 u48 48) u106 106)⟩,⟨⟨(R u84 Z970 84),Z7124,(R u84 Z970 84),(R u84 Z970 84)⟩,Z2151,Z3767,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1082 93),Z7246,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u124 Z2276 124),Z3868⟩,⟨⟨Z185,(R (R Z6332 u16 16) u80 80),Z185,Z185⟩,⟨Z1354,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1354,Z1354⟩,(R u49 Z2591 49),(R Z4450 u48 48)⟩,⟨⟨(R u65 Z434 65),Z6576,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1591 93),(R u124 Z3079 124),(R Z4926 u15 15)⟩,⟨⟨Z615,(R (R Z6917 u16 16) u80 80),Z615,Z615⟩,Z1848,Z3553,(R Z5527 u48 48)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6156,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R (R Z7371 u104 104) u116 116),Z1155,Z1155⟩,(R u109 Z2364 109),Z3998⟩,⟨⟨Z282,Z6384,Z282,Z282⟩,⟨Z1406,Z7502,Z1406,Z1406⟩,(R u113 Z2708 113),(R Z4594 u106 106)⟩,⟨⟨Z502,Z6644,Z502,Z502⟩,(R u113 (R u65 Z1701 65) 113),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64),Z5003⟩,⟨⟨Z767,Z6950,Z767,Z767⟩,(R (R Z1948 u37 37) u46 46),Z3614,(R Z5658 u48 48)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6212 u116 116),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1203 22),(R (R Z7411 u16 16) u80 80),(R u22 Z1203 22),(R u22 Z1203 22)⟩,(R u113 Z2514 113),(R Z4122 u15 15)⟩,⟨⟨Z331,Z6452,Z331,Z331⟩,⟨(R u124 Z1446 124),(R Z7546 u116 116),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u120 Z2817 120),(R Z4745 u43 43)⟩,⟨⟨Z554,Z6770,Z554,Z554⟩,(R Z1762 u106 106),Z3339,Z5118⟩,⟨⟨(R u84 Z924 84),(R (R Z7077 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,(R (R (R u103 Z2025 103) u104 104) u111 111),Z3675,(R (R Z5802 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6272 u116 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R Z7441 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2553 113),(R Z4218 u15 15)⟩,⟨⟨Z363,Z6520,Z363,Z363⟩,⟨(R u93 Z1489 93),(R (R Z7770 u104 104) u116 116),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2933 113),(R Z4833 u48 48)⟩,⟨⟨Z575,(R Z6840 u104 104),Z575,Z575⟩,Z1824,Z3458,(R (R Z5230 u15 15) u48 48)⟩,⟨⟨(R u84 Z1017 84),(R (R Z7189 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R Z2161 u41 41) u46 46),Z3793,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6108,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1107 22),Z7307,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u124 Z2288 124),Z3876⟩,⟨⟨(R u1 Z195 1),(R (R Z6344 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,(R (R (R Z7476 u16 16) u80 80) u116 116),Z1359,Z1359⟩,(R u113 Z2615 113),(R Z4495 u48 48)⟩,⟨⟨Z459,Z6592,Z459,Z459⟩,(R (R (R Z1627 u16 16) u30 30) u31 31),(R u124 Z3088 124),Z4966⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6934 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R Z1867 u104 104) u116 116),Z3569,(R Z5554 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6174 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z7399 u16 16) u80 80),Z1167,Z1167⟩,(R (R Z2484 u80 80) u111 111),Z4050⟩,⟨⟨Z291,Z6404,Z291,Z291⟩,⟨Z1410,Z7510,Z1410,Z1410⟩,(R u62 Z2742 62),(R Z4604 u48 48)⟩,⟨⟨(R Z509 u106 106),(R Z6664 u116 116),(R Z509 u106 106),(R Z509 u106 106)⟩,Z1723,(R u124 (R u120 Z3307 120) 124),Z5012⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6955,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1967,Z3618,(R (R Z5693 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6228,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1232 84),(R (R Z7420 u16 16) u80 80),(R u84 Z1232 84),(R u84 Z1232 84)⟩,(R u113 Z2519 113),Z4150⟩,⟨⟨(R u103 Z336 103),Z6468,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7556 u64 64) u116 116),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u103 Z2832 103),(R Z4762 u43 43)⟩,⟨⟨Z558,(R (R Z6781 u16 16) u80 80),Z558,Z558⟩,(R Z1788 u39 39),Z3359,(R Z5142 u43 43)⟩,⟨⟨Z953,Z7084,Z953,Z953⟩,Z2043,Z3694,Z5964⟩⟩,⟨⟨⟨Z148,Z6288,Z148,Z148⟩,⟨Z1307,(R (R Z7446 u16 16) u80 80),Z1307,Z1307⟩,(R u113 Z2557 113),(R (R Z4235 u15 15) u48 48)⟩,⟨⟨Z372,Z6528,Z372,Z372⟩,(R u93 Z1493 93),(R u62 Z2965 62),Z4859⟩,⟨⟨Z585,(R Z6848 u104 104),Z585,Z585⟩,Z1828,Z3496,(R (R Z5261 u15 15) u106 106)⟩,⟨⟨(R u84 Z1023 84),(R (R Z7195 u16 16) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z2224,Z3799,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6124,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u22 Z1116 22) u30 30),Z7311,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,(R u109 Z2316 109),Z3880⟩,⟨⟨(R u22 Z255 22),Z6356,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1369,(R (R (R Z7482 u16 16) u64 64) u80 80),Z1369,Z1369⟩,(R (R Z2649 u56 56) u60 60),(R Z4534 u48 48)⟩,⟨⟨Z475,(R (R Z6608 u104 104) u116 116),Z475,Z475⟩,(R Z1653 u80 80),(R u124 Z3097 124),(R Z4974 u48 48)⟩,⟨⟨(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46),(R (R (R (R Z695 u13 13) u16 16) u30 30) u46 46)⟩,(R u109 (R u103 Z1911 103) 109),Z3581,(R Z5603 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6184,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1180,Z1180⟩,(R u49 Z2491 49),Z4074⟩,⟨⟨(R Z298 u86 86),Z6416,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1416,Z7515,Z1416,Z1416⟩,(R u120 Z2763 120),(R (R Z4676 u43 43) u48 48)⟩,⟨⟨Z539,Z6692,Z539,Z539⟩,Z1737,Z3317,(R (R Z5036 u43 43) u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z7054,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1972 u104 104),Z3633,(R Z5720 u48 48)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6244,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1244 84),(R (R Z7431 u16 16) u80 80),(R u84 Z1244 84),(R u84 Z1244 84)⟩,(R u49 Z2524 49),(R Z4166 u43 43)⟩,⟨⟨(R u103 Z344 103),Z6484,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u124 Z1458 124),(R Z7691 u116 116),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u120 Z2881 120),(R (R Z4778 u15 15) u43 43)⟩,⟨⟨Z562,(R (R (R Z6785 u16 16) u80 80) u104 104),Z562,Z562⟩,(R u103 Z1809 103),Z3427,(R Z5158 u106 106)⟩,⟨⟨(R Z959 u20 20),(R Z7089 u116 116),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2121 109),Z3715,Z5980⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z6304 u16 16) u80 80),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1323,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1323,Z1323⟩,(R u49 Z2576 49),(R Z4403 u48 48)⟩,⟨⟨Z382,(R Z6540 u104 104),Z382,Z382⟩,(R u93 Z1499 93),(R (R Z2997 u106 106) u126 126),(R (R Z4884 u48 48) u106 106)⟩,⟨⟨Z594,(R (R Z6857 u104 104) u116 116),Z594,Z594⟩,Z1832,Z3505,(R (R Z5279 u15 15) u43 43)⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u84 Z1032 84),(R u84 Z1032 84)⟩,(R Z2236 u111 111),Z3823,Z6052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18112 ok18112)
