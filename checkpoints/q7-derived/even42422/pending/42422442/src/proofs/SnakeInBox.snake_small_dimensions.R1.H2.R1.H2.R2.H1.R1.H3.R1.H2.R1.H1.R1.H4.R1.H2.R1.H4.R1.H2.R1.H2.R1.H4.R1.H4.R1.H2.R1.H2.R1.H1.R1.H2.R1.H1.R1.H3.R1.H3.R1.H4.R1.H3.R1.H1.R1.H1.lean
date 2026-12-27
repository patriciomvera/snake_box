import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s33516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506545) (lf 8781713129760258621496) (lf 57349)) (node (lf 55528894341157) (lf 1008898685709058072) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 135249057988616) (lf 7584161895) (lf 7584161895))) (node (node (lf 11342520453) (lf 810734798842003486) (lf 8781695132953935151192) (lf 11342520453)) (node (lf 103915460010125) (lf 9298122867041077215256) (lf 103915460010125) (lf 103915460010125)) (node (lf 936861435992506508) (lf 7379562420672666271798) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852564533) (lf 118756785979406) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8265060166213724373022) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568621101206) (lf 112157702864972) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3219847) (lf 8781587010278994346006) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846103) (lf 107215269527616) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564861) (lf 7379481350381815316524) (lf 1564861) (lf 1564861)) (node (lf 12986944728738600452128) (lf 16846258284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3440955) (lf 1153022670682914852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597579) (lf 3359103) (lf 9002947964452679057476) (lf 1597579)) (node (lf 10847144912193109418018) (lf 7084333434206809341976) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745221) (lf 9298059828740921819182) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 882782497342226444) (lf 16040943787) (lf 16040943787))) (node (node (lf 1206988890263601156) (lf 86868935335966) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 105015105872015) (lf 6715389548831227346974) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 918834387058524214) (lf 53331750395977) (lf 53331750395977)) (node (lf 135805928259766) (lf 8707538824106122330132) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 12147957909) (lf 1135002771931029550) (lf 12147957909) (lf 12147957909)) (node (lf 105015777091751) (lf 918828893258481708) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 1130517864806744072) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293453) (lf 1107976775717404704) (lf 3293453) (lf 3293453))) (node (node (lf 101715094462601) (lf 963882476215304259) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107765) (lf 7084369473998944649260) (lf 8389107765) (lf 8389107765)) (node (lf 1990885) (lf 140753461166107) (lf 1990885) (lf 1990885)) (node (lf 3490121) (lf 1153055656032239652) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074084997) (lf 783709902542848024) (lf 127557845188696) (lf 11074084997)) (node (lf 128104447402149) (lf 9297969744653746339864) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035209) (lf 7084369478396991160372) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413527748780) (lf 129751768203276) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 13758472325) (lf 123158389915744) (lf 13758472325) (lf 13758472325)) (node (lf 167133284139052) (lf 8264925058224903012382) (lf 167133284139052) (lf 167133284139052)) (node (lf 1728659) (lf 9298059838636526469184) (lf 1728659) (lf 1728659)) (node (lf 1693418338862694456) (lf 135249863294996) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 87421443301523) (lf 98963563241524) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 98967321706548) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765570287955020955674) (lf 2056224) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3473695) (lf 15570108448) (lf 3473695) (lf 3473695))) (node (node (lf 1540244) (lf 1008923975214694486) (lf 1540244) (lf 1540244)) (node (lf 532543) (lf 900814488709169196) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 8707538817509052563464) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 8781623047872106397734) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208302727) (lf 963853888912908312) (lf 135256305746036) (lf 11208302727)) (node (lf 11611234443) (lf 7527172385566955733016) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 8265042163909842763828) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946281) (lf 9529720846) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 819742001116659742) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154915709076) (lf 918844280381472840) (lf 134154915709076) (lf 134154915709076)) (node (lf 1139548161054703804) (lf 9076545764274534137878) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 6715326495144419672198) (lf 100063074869302) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 109962437984328) (lf 106115288703129) (lf 106115288703129)) (node (lf 6376054863) (lf 1130533259983028262) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 140751984590880) (lf 3309863) (lf 3309863))) (node (node (lf 53328528793625) (lf 6715326495137909162008) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362543137) (lf 9298122878036193493036) (lf 4362543137) (lf 4362543137)) (node (lf 15369543845) (lf 101164197019656) (lf 15369543845) (lf 15369543845)) (node (lf 3162467) (lf 129754720993336) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 1153055657374416952) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 6641602569237720039448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926681079912863791333380) (lf 7379562416274619760686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 1153035862943596552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13490135177) (lf 878307491057238046) (lf 1153052360986968152) (lf 13490135177)) (node (lf 1062952877763674276) (lf 774711505488019486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 61028331806735) (lf 8265006136212335362102) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 17181032462) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 945853788350218387) (lf 900827139535339566) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339772698647) (lf 1008893184392675358) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 9298122895628379537484) (lf 6510288983) (lf 6510288983)) (node (lf 3416479) (lf 9076770944255903072278) (lf 3416479) (lf 3416479))) (node (node (lf 31337759285257) (lf 109962102161480) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 141302345490649) (lf 2097403) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 114360215797796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3473791) (lf 8707908145663846449220) (lf 1089541)) (node (lf 100617059377319) (lf 7895990173451506008088) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 918829989012013102) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930637) (lf 6789140486433576091660) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1207006484530044932) (lf 94569275613228) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1071961176664260774) (lf 774706002561171486) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12396716465226540220488) (lf 100063074959414) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1112522164304265398) (lf 972858889278324756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12147925125) (lf 878307492533633076) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669463) (lf 1135001675372658732) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272217) (lf 1130493675819008012) (lf 15101272217) (lf 15101272217)) (node (lf 3326223) (lf 972878680487821344) (lf 3326223) (lf 3326223))) (node (node (lf 119307280490633) (lf 112161125695564) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 7896026213243641315372) (lf 1581245) (lf 1581245)) (node (lf 1990887) (lf 5534689829625983565832) (lf 1990887) (lf 1990887)) (node (lf 3457357) (lf 1153022670817132582) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 878300893584719896) (lf 135254426697816) (lf 13221601413)) (node (lf 101716168319113) (lf 819738700300075032) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249731208) (lf 8264961099116549947444) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129856700463) (lf 7969930265536739541004) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43432789794827) (lf 783720904101576748) (lf 43432789794827) (lf 43432789794827)) (node (lf 7717953587) (lf 7084360459103108497438) (lf 7717953587) (lf 7717953587)) (node (lf 14564352149) (lf 918839884616663104) (lf 14564352149) (lf 14564352149)) (node (lf 2056435) (lf 8781623037976501747732) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 900827140072210486) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825655833) (lf 100066833334326) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 138004547862560) (lf 1728715) (lf 1728715)) (node (lf 3211553) (lf 16509747232) (lf 3211553) (lf 3211553))) (node (node (lf 18144022421519) (lf 1135024762163740739) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228243487) (lf 9298059827641410191404) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 9127067656) (lf 7852564549) (lf 7852564549)) (node (lf 3391835) (lf 1153052357631524902) (lf 3391835) (lf 3391835)))) (node (node (node (lf 747680011046158471) (lf 1008913529116033048) (lf 8707836094666878156880) (lf 747680011046158471)) (node (lf 8633859947400709554314) (lf 9298059816646293913624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827885064449117683724) (lf 7896125296833490157620) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211049) (lf 90169483231246) (lf 7584211049) (lf 7584211049))) (node (node (lf 14026924169) (lf 963864889196724268) (lf 14026924169) (lf 14026924169)) (node (lf 93091568025198314593222676) (lf 864777995108745246) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12617996333166656897046) (lf 963880277192065096) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 210014103650366) (lf 8781478923887937257494) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 7896026205551489900678) (lf 900825483422752832) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 864792845495992488) (lf 112161461239884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6375989279) (lf 1130534360702631992) (lf 6375989279) (lf 6375989279)) (node (lf 3211569) (lf 140753058463776) (lf 3211569) (lf 3211569))) (node (node (lf 1297089471455674392) (lf 711652309242986520) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 106115624304824) (lf 7084360467899201519662) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274535) (lf 1153022668803866632) (lf 7047274535) (lf 7047274535)) (node (lf 3211625) (lf 7969930289725995352120) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 127556503011396) (lf 1335429)) (node (lf 99517413499013) (lf 7527046284777389129752) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490495621) (lf 8265006131814288850990) (lf 13490495621) (lf 13490495621)) (node (lf 128108541313192) (lf 9002983960264349253640) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1138699) (lf 918821190502998046) (lf 1153051262549065832) (lf 1138699)) (node (lf 1433647) (lf 900812295054622750) (lf 1433647) (lf 1433647)) (node (lf 12322920488879339945998) (lf 900819986267308086) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974963) (lf 1153040261392826382) (lf 974963) (lf 974963))) (node (node (lf 1243022085866012676) (lf 963865983540813870) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 65424633159703) (lf 963857189192777758) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 117655261069390) (lf 5973401625) (lf 5973401625)) (node (lf 3383707) (lf 11006148640) (lf 3383707) (lf 3383707))) (node (node (lf 48930482233353) (lf 1008916274136809539) (lf 48930482233353) (lf 48930482233353)) (node (lf 2056371) (lf 7084360466799689891884) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 1130537660848177232) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522881) (lf 130852890460196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 711652308504789016) (lf 1153055658179723332) (lf 1409392645)) (node (lf 127005875364007) (lf 6715425574329711493144) (lf 127005875364007) (lf 127005875364007)) (node (lf 119311039013061) (lf 95665028448302) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016382146554406048989228) (lf 8707691942095406694412) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758472331) (lf 98967322124340) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959233624260750) (lf 9297933719155262193694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556937) (lf 1008906379606097974) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986815065) (lf 101165002326036) (lf 7986815065) (lf 7986815065))) (node (node (lf 17044108140563) (lf 918833285130903604) (lf 17044108140563) (lf 17044108140563)) (node (lf 7010591510958326464662) (lf 95668786544686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 16845488142) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 13153894432) (lf 3211543) (lf 3211543))) (node (node (lf 972861642219094152) (lf 1135019264605519939) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091061) (lf 7379562415175108132908) (lf 16980091061) (lf 16980091061)) (node (lf 1925315) (lf 7969660047360073564168) (lf 1925315) (lf 1925315)) (node (lf 3457359) (lf 118758396592166) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 135255500439656) (lf 1105927)) (node (lf 828755251310133384) (lf 9297978751853001097240) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302231115) (lf 7527136372163099492404) (lf 5302231115) (lf 5302231115)) (node (lf 7449927727) (lf 1153040261258608652) (lf 7449927727) (lf 7449927727))) (node (node (lf 9961593105863866925062) (lf 819749701120606252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 16308953267) (lf 8264952079822667284510) (lf 16308953267) (lf 16308953267)) (node (lf 16443449541) (lf 105560633098304) (lf 16443449541) (lf 16443449541)) (node (lf 1711436585663037500) (lf 10066591766) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 118209782161559) (lf 963870386754863158) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 963875884648546368) (lf 4362543129) (lf 4362543129)) (node (lf 6510321741) (lf 1130511269615927332) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 1062963868517138464) (lf 3195173) (lf 3195173))) (node (node (lf 86441664369572614550798350) (lf 1135030264486920288) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12953575599) (lf 918828889500385324) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1071931485487104008) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 107764488110136) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188989884648439812) (lf 1135014318682636312) (lf 8781695128555888640080) (lf 1188989884648439812)) (node (lf 59926403964965) (lf 918817894384107544) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 963869282075787316) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194641) (lf 7231871352502177021966) (lf 7584194641) (lf 7584194641))) (node (node (lf 114358739894408) (lf 1008913530458210348) (lf 114358739894408) (lf 114358739894408)) (node (lf 101716973625493) (lf 9298023791147809767454) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 8265105225299742343240) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249042624) (lf 114359276273686) (lf 17249042624) (lf 17249042624))) (node (node (lf 13745439023113) (lf 107215269249088) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845361676440) (lf 1008923975550238806) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14967038111) (lf 16845930564) (lf 14967038111) (lf 14967038111)) (node (lf 3391797) (lf 1108016358136594464) (lf 3391797) (lf 3391797))) (node (node (lf 352291) (lf 9297870665461944008728) (lf 352291) (lf 352291)) (node (lf 140750441922744) (lf 7896017207143898185774) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 8707745983091911983112) (lf 16040927463) (lf 16040927463)) (node (lf 3244397) (lf 9076734934150581715000) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 135253084520516) (lf 1335431)) (node (lf 8412526037914533249156) (lf 774702706307989528) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 900815588220796974) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1153051256106614792) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 963857187447791646) (lf 1153052362329145452) (lf 13624254603)) (node (lf 61026049810471) (lf 1008898686111711262) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434573) (lf 9298059833138968330294) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 1153052356020912142) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147925139) (lf 95668451278894) (lf 12147925139) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 1134993975838375966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973286937) (lf 1008923971792142422) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 882796790993436704) (lf 3293449) (lf 3293449))) (node (node (lf 84628054252200188107210760) (lf 1135017070347386952) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 1130533264412213352) (lf 876647) (lf 876647)) (node (lf 3227973) (lf 8560262117887677497380) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 774708756306296856) (lf 130855843250256) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 810731501045317656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119310502109321) (lf 9298122879135705120814) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598572) (lf 8707745985290935238668) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1417357) (lf 109964250382408) (lf 1417357) (lf 1417357)) (node (lf 7583834157) (lf 7379481342685233922078) (lf 7583834157) (lf 7583834157)) (node (lf 123159329734856) (lf 900825483825446976) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852597305) (lf 114359142055956) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447000599) (lf 1008905283517022260) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 819754099502661684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 16845537300) (lf 778323) (lf 778323)) (node (lf 3522841) (lf 1062957271447273504) (lf 3522841) (lf 3522841))) (node (node (lf 253979) (lf 7516831811) (lf 253979) (lf 253979)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 675614713043927048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277139) (lf 17181229094) (lf 3277139) (lf 3277139)))) (node (node (node (lf 2617368583) (lf 918841536568459288) (lf 135255768875116) (lf 2617368583)) (node (lf 1044936279962452104) (lf 7896071238244798824472) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 864790092018352180) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 6124994650483552600078) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480967) (lf 900814488306475052) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 7527091324072197799966) (lf 29140480991253) (lf 29140480991253)) (node (lf 134154915823812) (lf 9298122889031309770816) (lf 134154915823812) (lf 134154915823812)) (node (lf 141304224719085) (lf 1107967979624333334) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488007) (lf 1008906378532118582) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719529) (lf 918844286421270600) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510338135) (lf 1130534359360454692) (lf 6510338135) (lf 6510338135)) (node (lf 3162407) (lf 1044953867785797664) (lf 3162407) (lf 3162407))) (node (node (lf 122058542669974) (lf 756691609017630744) (lf 122058542669974) (lf 122058542669974)) (node (lf 12819226783) (lf 94565516820524) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 7969732104954111623176) (lf 15906676933) (lf 15906676933)) (node (lf 3473761) (lf 1153029269094957112) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10268778631) (lf 774706001822973982) (lf 1153051260938453072) (lf 10268778631)) (node (lf 90673421238057828838834188) (lf 83570400542744) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 9298122882434240004148) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 101164599672846) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 1135001675037114412) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 900806794409476126) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621101266) (lf 9298167929425630068808) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141304157438144) (lf 134150485868566) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31338296188951) (lf 1008911876090257472) (lf 31338296188951) (lf 31338296188951)) (node (lf 516123) (lf 1135030262674980960) (lf 516123) (lf 516123)) (node (lf 53332555735073) (lf 1130533261996294212) (lf 53332555735073) (lf 53332555735073)) (node (lf 3424567) (lf 7231952429390097743908) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 900812294651969560) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 127552476479496) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 9076770962947600744504) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 9003074058645175894072) (lf 90117)) (node (lf 55528894275589) (lf 92369178198040) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336097181701) (lf 8264961095818015064110) (lf 42336097181701) (lf 42336097181701)) (node (lf 7584161865) (lf 17180983304) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490004101) (lf 819744752982736926) (lf 8781713147352444665944) (lf 13490004101)) (node (lf 130304812884133) (lf 1008889886931681304) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697804) (lf 7527136373262611120182) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980549875) (lf 127552879132686) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161191059) (lf 864786790262095907) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 918821192918990878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1135019264605536332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260675) (lf 9076734915458884042774) (lf 3260675) (lf 3260675))) (node (node (lf 18143619751945) (lf 1135012667535679552) (lf 18143619751945) (lf 18143619751945)) (node (lf 1548467) (lf 7527055302971760164908) (lf 1548467) (lf 1548467)) (node (lf 12986944728738332016672) (lf 16846274670) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3506491) (lf 107763145932836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1335443) (lf 3383707) (lf 8707836088069808390212) (lf 1335443)) (node (lf 10847144907794593103878) (lf 7379481339386699038744) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 918829986730311726) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 9395503116) (lf 15772246187) (lf 15772246187))) (node (node (lf 1207006482449645572) (lf 1134996726899245086) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 131404458746023) (lf 7084324430306089467934) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418185) (lf 9298077847537477845046) (lf 62127843418185) (lf 62127843418185)) (node (lf 135805928128694) (lf 738671705165398036) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1253525) (lf 819754091852234787) (lf 1253525) (lf 1253525)) (node (lf 105015777091735) (lf 963864889532268588) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622509721) (lf 1130522262853320712) (lf 123709622509721) (lf 123709622509721)) (node (lf 3162383) (lf 882806686598234144) (lf 3162383) (lf 3162383))) (node (node (lf 119307280507017) (lf 1008918477656555596) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107757) (lf 7379517379178834346028) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 1130538762775740532) (lf 1876163) (lf 1876163)) (node (lf 3375437) (lf 1153056755543883812) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 878297595049787416) (lf 129756868477016) (lf 13221568645)) (node (lf 101716168335497) (lf 7084369463003828371480) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906121) (lf 7379517383576880857140) (lf 128107668906121) (lf 128107668906121)) (node (lf 1957999) (lf 134149814779916) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 11275624560) (lf 13758734477) (lf 13758734477)) (node (lf 1466419) (lf 783713204097630238) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 918839882334961728) (lf 14430134419) (lf 14430134419)) (node (lf 1693418338057388088) (lf 8781587009179482718228) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 100615582834835) (lf 1135006073083625524) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655861) (lf 900819992307105846) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 138002668584992) (lf 1827027) (lf 1827027)) (node (lf 3490079) (lf 15838576672) (lf 3490079) (lf 3490079))) (node (node (lf 1540236) (lf 1008923970718318659) (lf 1540236) (lf 1540236)) (node (lf 4228309039) (lf 7896107278036934131756) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 8781325793804024987656) (lf 7047258149) (lf 7047258149)) (node (lf 3490135) (lf 9002983976757023670310) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10134610055) (lf 963877532842246168) (lf 17181868148) (lf 10134610055)) (node (lf 15772000427) (lf 900803493592891416) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 900818889037381684) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 1071934784021987342) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783713206178758790) (lf 94568939372588) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 9297978755151535980574) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 8265060189303468556360) (lf 1761367) (lf 1761367)) (node (lf 210014640652382) (lf 101165136543766) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 7895918115861830975622) (lf 1135007172595253302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973658265) (lf 1135017068535447624) (lf 101716973658265) (lf 101716973658265)) (node (lf 778327) (lf 1130534359494672422) (lf 778327) (lf 778327)) (node (lf 3391789) (lf 1062977062656868384) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293663) (lf 7084261376612771282968) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238779568160) (lf 1008900882047959084) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892455) (lf 7969822176946659196936) (lf 1892455) (lf 1892455)) (node (lf 3260771) (lf 134152767569976) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1153056756886061112) (lf 1106053)) (node (lf 99517413531813) (lf 6715389545532692463640) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940559313576148996) (lf 7527136368864564609070) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108541542568) (lf 8560262102494514708488) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13490266249) (lf 900806791725080606) (lf 1153056759033544792) (lf 13490266249)) (node (lf 1062944631225090188) (lf 783718704742776862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12322920488879407095882) (lf 864791191529979958) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16980549813) (lf 8781587005880947834894) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 918829986596020270) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 86868935426078) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1008918474234003532) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 8781713111068560949270) (lf 3449251) (lf 3449251))) (node (node (lf 48929945329673) (lf 109956397858883) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564843) (lf 783720900679024684) (lf 1564843) (lf 1564843)) (node (lf 141302345490641) (lf 1130531063778312272) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408193) (lf 118758262374436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3506559) (lf 1153049061109858372) (lf 872488965)) (node (lf 96218610196615) (lf 8264925054926368129048) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 9298077843139431333934) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930605) (lf 7231862344203410636812) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155211) (lf 107213927809068) (lf 1155211) (lf 1155211)) (node (lf 1071952929991475342) (lf 7895981169550786134046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716473473078771788) (lf 8265105215404137693238) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986913385) (lf 1044916484389994516) (lf 7986913385) (lf 7986913385))) (node (node (lf 1220741) (lf 900818886352986164) (lf 1220741) (lf 1220741)) (node (lf 135801968418983) (lf 810743601713020974) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 16845471756) (lf 14564270233) (lf 14564270233)) (node (lf 3195157) (lf 1062950674377408544) (lf 3195157) (lf 3195157))) (node (node (lf 119309428007061) (lf 112157702848579) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980123837) (lf 8264961094718503436332) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 666607513789169672) (lf 1892547) (lf 1892547)) (node (lf 3490125) (lf 107763280150566) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 819744752580083736) (lf 17181638744) (lf 11074183301)) (node (lf 128105521160357) (lf 7896026202248525037592) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 819754095744565300) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 8707800028486463782924) (lf 7449960527) (lf 7449960527))) (node (node (lf 43432789794823) (lf 783720897659125804) (lf 43432789794823) (lf 43432789794823)) (node (lf 12282405043) (lf 7379508364282998194206) (lf 12282405043) (lf 12282405043)) (node (lf 16443400389) (lf 9298077853035035983936) (lf 16443400389) (lf 16443400389)) (node (lf 2056427) (lf 8781695095570539806740) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 918834384642531382) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 1135007172930797622) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056403) (lf 138004682096672) (lf 2056403) (lf 2056403)) (node (lf 3244321) (lf 2097184) (lf 3244321) (lf 3244321))) (node (node (lf 86440483642843358226989070) (lf 123152819290179) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 516143) (lf 918828887218683948) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 972852292208558088) (lf 7852564517) (lf 7852564517)) (node (lf 3473755) (lf 9076897053841562697766) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 83570400452632) (lf 8781623070961850581072) (lf 1122313)) (node (lf 1417261) (lf 918817892102406168) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8265060178308352278580) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211025) (lf 8560027918612425900046) (lf 7584211025) (lf 7584211025))) (node (node (lf 14026907785) (lf 963864884029186092) (lf 14026907785) (lf 14026907785)) (node (lf 134702322573477) (lf 7896071241543333707806) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 1008916274136858696) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1720439936224313406) (lf 9076626829067826954262) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7896026205551422750854) (lf 900827140743299136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864792845495992472) (lf 1135019267558703180) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778271) (lf 1130537659237564472) (lf 778271) (lf 778271)) (node (lf 3244337) (lf 1071986461069115424) (lf 3244337) (lf 3244337))) (node (node (lf 10625756967207516225560) (lf 7895918115857467949080) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1153027620231151800) (lf 7379508373079091216430) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986864231) (lf 107761266884616) (lf 7986864231) (lf 7986864231)) (node (lf 3309929) (lf 8560226100085774745656) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 129755526299716) (lf 1597573)) (node (lf 6641602578041397330052) (lf 774702704026288152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369609413) (lf 864786793483468846) (lf 15369609413) (lf 15369609413)) (node (lf 128108407095464) (lf 8707908112678497615880) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1006739467) (lf 918841536971112478) (lf 1153052362060709992) (lf 1006739467)) (node (lf 3154436111) (lf 918826693564137502) (lf 3154436111) (lf 3154436111)) (node (lf 1712209) (lf 7896107283534492270646) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 1153049057485979662) (lf 974951) (lf 974951))) (node (node (lf 10268876947) (lf 1008901984982138926) (lf 10268876947) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 9298122870339612098590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 123152819290190) (lf 6510288969) (lf 6510288969)) (node (lf 3178761) (lf 1062939679260966944) (lf 3178761) (lf 3178761))) (node (node (lf 48932092911641) (lf 109958679560259) (lf 48932092911641) (lf 48932092911641)) (node (lf 2056363) (lf 7379508371979579588652) (lf 2056363) (lf 2056363)) (node (lf 140752589668560) (lf 1130538760359821392) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 134151425392676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 878288798956634136) (lf 118761215164496) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 7084360455804573614104) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035269) (lf 1135002771931119662) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 1153022669072302092) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1155205) (lf 100066833752118) (lf 1155205) (lf 1155205)) (node (lf 4362461229) (lf 6641611579735509680158) (lf 4362461229) (lf 4362461229)) (node (lf 14027432137) (lf 9298167919530025418806) (lf 14027432137) (lf 14027432137)) (node (lf 7986815033) (lf 7969822183543728963604) (lf 7986815033) (lf 7986815033))) (node (node (lf 17044108140551) (lf 98966985883700) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651925158) (lf 963865989043896366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130517865209397262) (lf 761939) (lf 761939)) (node (lf 3277079) (lf 936856480001851424) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667668) (lf 1135019269370642508) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548461) (lf 7527136367765052981292) (lf 1548461) (lf 1548461)) (node (lf 1925283) (lf 8559955857719852957704) (lf 1925283) (lf 1925283)) (node (lf 3178833) (lf 127554489745446) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006706695) (lf 900803493190197272) (lf 17181769832) (lf 1006706695)) (node (lf 1044936279962468516) (lf 7379562404179991855128) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5167996939) (lf 864790089736650804) (lf 5167996939) (lf 5167996939)) (node (lf 7449731119) (lf 1153049057351761932) (lf 7449731119) (lf 7449731119))) (node (node (lf 9961593105864873598982) (lf 864785697394393132) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 8929043885775664726162) (lf 810734801861902366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564237461) (lf 1135012667535769664) (lf 14564237461) (lf 14564237461)) (node (lf 1711436585662906428) (lf 972859988789952534) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 100615985488019) (lf 963870381587324982) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 1008911880922333248) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389402717) (lf 16845668388) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 1071971067906097184) (lf 3227941) (lf 3227941))) (node (node (lf 86441664369572064459407374) (lf 138549404860528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 9298077842039919706156) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 140746615422984) (lf 15638241477) (lf 15638241477)) (node (lf 3375457) (lf 7674728341350577111096) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740205143286557491204) (lf 92369916772382) (lf 9076843033735778336848) (lf 9740205143286557491204)) (node (lf 3020201997) (lf 9298077831044803428376) (lf 3020201997) (lf 3020201997)) (node (lf 112713566560397) (lf 98963563331636) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584161873) (lf 7674593210272011567118) (lf 7584161873) (lf 7584161873))) (node (node (lf 13959807116) (lf 94568939651116) (lf 13959807116) (lf 13959807116)) (node (lf 134702591025317) (lf 7527172388865490616350) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441748119) (lf 963880278936961096) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304157438144) (lf 118757322850326) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 31337759301653) (lf 963875879145463872) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 117659019378774) (lf 516157) (lf 516157)) (node (lf 123160269340830) (lf 1130517868833275972) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424565) (lf 140753461166112) (lf 3424565) (lf 3424565))) (node (node (lf 417827) (lf 774711505085366296) (lf 417827) (lf 417827)) (node (lf 140750441906360) (lf 8264952088618760306734) (lf 140750441906360) (lf 140750441906360)) (node (lf 16577798375) (lf 9076680864566774104072) (lf 16577798375) (lf 16577798375)) (node (lf 3309933) (lf 1153035866164822072) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 17181474884) (lf 1597575)) (node (lf 8412526040113556504708) (lf 9297933715856727310360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 7896107279136445759534) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 1153052355618258952) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 963877533244899358) (lf 9076897093423981297774) (lf 13624270987)) (node (lf 61026049777679) (lf 92369580851230) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750412361) (lf 918834384776822838) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986667575) (lf 675621310113693716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220755) (lf 95665028358190) (lf 1220755) (lf 1220755)) (node (lf 93696104730989123407757334) (lf 783720904437121068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272279) (lf 1135024762163953750) (lf 15101272279) (lf 15101272279)) (node (lf 3178765) (lf 11140382752) (lf 3178765) (lf 3178765))) (node (node (lf 84628054252200188107194376) (lf 112155421147171) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1130534364192292972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 8707836070477622345764) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630814725) (lf 774702703288090648) (lf 134154378182736) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 7896017195049270280216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 1008901981559586862) (lf 128106595131529) (lf 128106595131529)) (node (lf 1067481769849749676) (lf 114358605185036) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1679501) (lf 117659019165763) (lf 1679501) (lf 1679501)) (node (lf 167130062766124) (lf 7527055295275178770462) (lf 167130062766124) (lf 167130062766124)) (node (lf 1728595) (lf 7896107289032050409536) (lf 1728595) (lf 1728595)) (node (lf 7852466233) (lf 118757188632596) (lf 7852466233) (lf 7852466233))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 864790095776448564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 16845553686) (lf 778315) (lf 778315)) (node (lf 3359007) (lf 140750642249760) (lf 3359007) (lf 3359007))) (node (node (lf 12684796045) (lf 13087146062) (lf 12684796045) (lf 12684796045)) (node (lf 4362592311) (lf 864785693971841068) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 6789077433839769534472) (lf 1876069) (lf 1876069)) (node (lf 3342675) (lf 8781587019075087368230) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617434119) (lf 89620398850072) (lf 17181802604) (lf 2617434119)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 16040935598) (lf 8781325797102559870990) (lf 16040935598) (lf 16040935598))) (node (node (lf 11745222791) (lf 900827139401121836) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 819741998834958366) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761350267028) (lf 1008911877164236864) (lf 118761350267028) (lf 118761350267028)) (node (lf 1153060609606975724) (lf 90170020102166) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 118208171532423) (lf 1008913531129298998) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719513) (lf 109962437705800) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510338127) (lf 1130538757407031332) (lf 6510338127) (lf 6510338127)) (node (lf 3211559) (lf 1062968266563715104) (lf 3211559) (lf 3211559))) (node (node (lf 122058542669966) (lf 6346391613663047041048) (lf 122058542669966) (lf 122058542669966)) (node (lf 1581121) (lf 1135001672419491884) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 9076536749378697986056) (lf 15906676901) (lf 15906676901)) (node (lf 3490145) (lf 114361557975096) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11342520455) (lf 878296495940796446) (lf 9076870055333542608976) (lf 11342520455)) (node (lf 95119232770189) (lf 1134990677303214104) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 1008905280094470196) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662515) (lf 107761669537806) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675923) (lf 1135001672419401772) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9298059819944828796958) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917878962176150) (lf 1135017065582559304) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3162371) (lf 135249997512726) (lf 3162371) (lf 3162371))) (node (node (lf 48930482233367) (lf 1008913531800387648) (lf 48930482233367) (lf 48930482233367)) (node (lf 417835) (lf 138549740404848) (lf 417835) (lf 417835)) (node (lf 53332287299617) (lf 16846028880) (lf 53332287299617) (lf 53332287299617)) (node (lf 3506487) (lf 101166076067876) (lf 3506487) (lf 3506487))) (node (node (lf 1466531) (lf 918826693161484312) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 7379517380278345973806) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927)) (node (lf 3441009) (lf 1153040264211398712) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 1153051259327840312) (lf 90119)) (node (lf 10773348927599370608674) (lf 1134999475275661336) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 55530505150469) (lf 819750797209681966) (lf 55530505150469) (lf 55530505150469)) (node (lf 13282160193960349040712) (lf 8707800026287440527368) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 92919001325701) (lf 864780749256523806) (lf 1153051261475323992) (lf 92919001325701)) (node (lf 130303739076749) (lf 9298167903037351002136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 864791189248278582) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104664576181) (lf 129751902421006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 864786796906020910) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9298077834343338311710) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 8265105227498765598796) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 8707836062781040951318) (lf 3293443) (lf 3293443))) (node (node (lf 31338296188949) (lf 918844280247222339) (lf 31338296188949) (lf 31338296188949)) (node (lf 1548459) (lf 783720898397323308) (lf 1548459) (lf 1548459)) (node (lf 12986944727638820388896) (lf 16846323828) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522875) (lf 8707745998485074772004) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597587) (lf 3408255) (lf 9002983993249698086980) (lf 1597587)) (node (lf 10847144912192639614982) (lf 7527055291976643887128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259970569) (lf 7896125293534955274286) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 936825693675978764) (lf 1941613) (lf 1941613))) (node (node (lf 9887797121270128132100) (lf 1134993975838007326) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384938639) (lf 7379472335485979164702) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 963870381587415094) (lf 62128917192781) (lf 62128917192781)) (node (lf 1112522164304265398) (lf 747678904554356756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516071190661) (lf 819754099167117364) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 1008900885806055468) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 1130531058946473992) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211535) (lf 12348489760) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007063) (lf 1008918473160097859) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 7527091331768779194412) (lf 12953559221) (lf 12953559221)) (node (lf 1876131) (lf 76974940848136) (lf 1876131) (lf 1876131)) (node (lf 3391821) (lf 7674674288259443916838) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 810737553325326360) (lf 130856380121176) (lf 10000375941)) (node (lf 128105521160359) (lf 7379517368183718068248) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874766045380) (lf 7527091336166825705524) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7584211023) (lf 135249326424076) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 13087604848) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 9297942726354516951070) (lf 3691421747) (lf 3691421747)) (node (lf 14564352197) (lf 7896125303430559924288) (lf 14564352197) (lf 14564352197)) (node (lf 1693417238545760312) (lf 8560262109091584475156) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 118207768879251) (lf 1135006070465912884) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558553) (lf 963870387090407478) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 138003205521440) (lf 1827019) (lf 1827019)) (node (lf 3522847) (lf 15972810784) (lf 3522847) (lf 3522847))) (node (node (lf 12617678988) (lf 1008923977362178134) (lf 12617678988) (lf 12617678988)) (node (lf 4228309023) (lf 8265042159511796252716) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 738665108095631368) (lf 7315693637) (lf 7315693637)) (node (lf 3539287) (lf 1153040263003439142) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208351879) (lf 1008895936929988632) (lf 17181884534) (lf 11208351879)) (node (lf 11745452171) (lf 8265042148516679974936) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 9298059832039456702516) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211053) (lf 6125057700878335901710) (lf 7584211053) (lf 7584211053))) (node (node (lf 9597722761) (lf 94563235029036) (lf 9597722761) (lf 9597722761)) (node (lf 93091568025198314593337380) (lf 7379562407478526738462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 918844282663174216) (lf 65426915254295) (lf 65426915254295)) (node (lf 210014640652350) (lf 7969822184643240591382) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 7896026205551489900690) (lf 1135007169977540662) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288604825) (lf 963882481718313036) (lf 106115288604825) (lf 106115288604825)) (node (lf 6376054815) (lf 16845832248) (lf 6376054815) (lf 6376054815)) (node (lf 3457325) (lf 1071984262045827104) (lf 3457325) (lf 3457325))) (node (node (lf 53330676293657) (lf 7379409281792660979736) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 9298167914032467279916) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449944167) (lf 8707691939896383438856) (lf 7449944167) (lf 7449944167)) (node (lf 3309923) (lf 135252279214136) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 114362363281476) (lf 1138821)) (node (lf 95119098552453) (lf 7084324427007554584600) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512599404548) (lf 864786791201767470) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1049465172316979368) (lf 8707836055084459556872) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261243017) (lf 900827138461597726) (lf 8781713156148537688168) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 810740302507048990) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929465358) (lf 9298023804341949300790) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135041812513980596) (lf 8707836058382994440206) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29138736029701) (lf 95668451000366) (lf 29138736029701) (lf 29138736029701)) (node (lf 65424767508503) (lf 1134993975838097438) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973401673) (lf 9298167931624653324364) (lf 5973401673) (lf 5973401673)) (node (lf 3482023) (lf 1153051257046138902) (lf 3482023) (lf 3482023))) (node (node (lf 48932092846101) (lf 109964249645128) (lf 48932092846101) (lf 48932092846101)) (node (lf 2056383) (lf 9297942734051098345516) (lf 2056383) (lf 2056383)) (node (lf 141302345441489) (lf 1130533262801600592) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440961) (lf 127554355527716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 8781713136357328388164) (lf 2483101701)) (node (lf 127004935774343) (lf 783709905562746904) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745161) (lf 963865983540903982) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722466349) (lf 90169349013516) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11610988683) (lf 95668787241006) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260750) (lf 8264916051025648255006) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771784) (lf 963870383332311094) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986913369) (lf 1062930883167911956) (lf 7986913369) (lf 7986913369))) (node (node (lf 1482901) (lf 900827139937992756) (lf 1482901) (lf 1482901)) (node (lf 135802505322663) (lf 864786797241565230) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622395033) (lf 1130533258238197772) (lf 123709622395033) (lf 123709622395033)) (node (lf 3277077) (lf 1071957873766367264) (lf 3277077) (lf 3277077))) (node (node (lf 119309428007049) (lf 112163273179212) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058221) (lf 819749697698054188) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 6789068426640514777096) (lf 1892515) (lf 1892515)) (node (lf 3359055) (lf 7969876236634862157862) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 129757942218856) (lf 13221666949)) (node (lf 128104447385737) (lf 8264961083723387158552) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045320) (lf 9297978767246163886132) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449960495) (lf 8781587004781436207116) (lf 7449960495) (lf 7449960495))) (node (node (lf 43433863667727) (lf 810742501865848876) (lf 43433863667727) (lf 43433863667727)) (node (lf 12148170899) (lf 7527082316872943042590) (lf 12148170899) (lf 12148170899)) (node (lf 14161584277) (lf 963875879145553984) (lf 14161584277) (lf 14161584277)) (node (lf 2072701) (lf 1153051256911921172) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834823) (lf 100066497511478) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362543157) (lf 900825489865244736) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 138005219033120) (lf 2056395) (lf 2056395)) (node (lf 3277089) (lf 972891874627551264) (lf 3277089) (lf 3277089))) (node (node (lf 86441664234464075638292494) (lf 123158389456992) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 516127) (lf 7896125292435443646508) (lf 516127) (lf 516127)) (node (lf 6778560549) (lf 1044909887320227848) (lf 6778560549) (lf 6778560549)) (node (lf 3490139) (lf 1153055656166457382) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209159) (lf 107212585173016) (lf 9076770976141740277840) (lf 40133852209159)) (node (lf 3020251173) (lf 7896125281440327368728) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939107644646129676) (lf 918833287546896436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722695761) (lf 9002749776382260445198) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9530605704) (lf 1008900885470511148) (lf 9530605704) (lf 9530605704)) (node (lf 134702322573461) (lf 8265006123018195828766) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104419557713788950) (lf 109958679609416) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224555201) (lf 107762206408726) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1253401) (lf 918839882200670272) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 123156577386574) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101321431) (lf 1107986671322202139) (lf 15101321431) (lf 15101321431)) (node (lf 3260721) (lf 1099008059235991584) (lf 3260721) (lf 3260721))) (node (node (lf 303139) (lf 8264852997332330070040) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 7527082325669036064814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 7674728314962298044424) (lf 7449927719) (lf 7449927719)) (node (lf 3391851) (lf 8707800052675719594040) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 130855037943876) (lf 1138823)) (node (lf 8412526040113757855906) (lf 7895981166252251250712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758931077) (lf 9298023799943902789678) (lf 13758931077) (lf 13758931077)) (node (lf 7449976939) (lf 8781713103371979554824) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722763) (lf 86866653634590) (lf 1153055660595642472) (lf 9597722763)) (node (lf 7449468967) (lf 92369580572702) (lf 7449468967) (lf 7449468967)) (node (lf 44535523156041) (lf 8265042165009354391606) (lf 44535523156041) (lf 44535523156041)) (node (lf 974935) (lf 1153051256509267982) (lf 974935) (lf 974935))) (node (node (lf 99516071190675) (lf 1008901980485607470) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 1008893185466564638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 1135030259721961550) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 140748494503968) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846089) (lf 109964249923656) (lf 48932092846089) (lf 48932092846089)) (node (lf 1126004373065187498) (lf 7527082324569524437036) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 140752589619408) (lf 1130533263338471512) (lf 140752589619408) (lf 140752589619408)) (node (lf 3178821) (lf 135250937036836) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 92369916723224) (lf 127557308317776) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 7379508360984463310872) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 114912455598217) (lf 8265105211006091182126) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127393965) (lf 107761535320076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988677) (lf 105564391891008) (lf 11610988677) (lf 11610988677)) (node (lf 7583686701) (lf 6715398556030482104350) (lf 7583686701) (lf 7583686701)) (node (lf 15101206733) (lf 1135007169977909302) (lf 15101206733) (lf 15101206733)) (node (lf 7986683961) (lf 8707691946493453205524) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238650343447) (lf 963869287243235380) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 1008901985317683246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 1130533258372415502) (lf 761931) (lf 761931)) (node (lf 3424537) (lf 972885277557686304) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850667656) (lf 117653516173379) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 864785691690139692) (lf 16980091053) (lf 16980091053)) (node (lf 1990851) (lf 8707529810309797806088) (lf 1990851) (lf 1990851)) (node (lf 3211601) (lf 129753513033766) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 130857722298476) (lf 2617319431)) (node (lf 1044928033423917192) (lf 7527136356769936703512) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 7896071253637961613364) (lf 15772262603) (lf 15772262603)) (node (lf 16040935654) (lf 6051198666989325418510) (lf 16040935654) (lf 16040935654))) (node (node (lf 10671480971) (lf 864785690951942188) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 7084369466302363254814) (lf 1482805) (lf 1482805)) (node (lf 16443449493) (lf 8265105220901695832128) (lf 16443449493) (lf 16443449493)) (node (lf 1711436585126035516) (lf 1062931982679539734) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 118208171532435) (lf 963877534855512118) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974313) (lf 105564391473216) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 1130531060825522212) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 1107999865461932064) (lf 3260709) (lf 3260709))) (node (node (lf 104464276177038) (lf 138546787516483) (lf 104464276177038) (lf 104464276177038)) (node (lf 12819292335) (lf 963864884029276204) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 7231862342004387381256) (lf 15638241445) (lf 15638241445)) (node (lf 3408225) (lf 7969876246530466807864) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1188989885655097350) (lf 92369580482590) (lf 8781713142954398154832) (lf 1188989885655097350)) (node (lf 7315234853) (lf 963853888912998424) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871693) (lf 1135006070466002996) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577312605488510992464) (lf 7969741115451901263886) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13959807112) (lf 94565516730412) (lf 13959807112) (lf 13959807112)) (node (lf 134702591025301) (lf 900806792127774750) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610110881943) (lf 9298122893429356281928) (lf 122610110881943) (lf 122610110881943)) (node (lf 141304157438144) (lf 127553416003606) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945346069) (lf 963877535526600768) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 1135024765116842070) (lf 499739) (lf 499739)) (node (lf 1843297) (lf 972885277557686299) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 7231871364596804927524) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 810740302104395800) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 810743597954924590) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 8707836081472738623544) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3506557) (lf 7969930296323065118788) (lf 1204363)) (node (lf 1368103) (lf 6641611576436974796824) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 8265042160611307880494) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 7969669056758351577100) (lf 15906726059) (lf 15906726059))) (node (node (lf 909820592747806859) (lf 1008895937332641822) (lf 1153056760509939822) (lf 909820592747806859)) (node (lf 96218744414351) (lf 6420241643651337650206) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 7896125297933001785398) (lf 62127843434569) (lf 62127843434569)) (node (lf 135805189939383) (lf 6789077440436839301140) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925139) (lf 107214061568046) (lf 12147925139) (lf 12147925139)) (node (lf 101717107957927) (lf 864785697729937452) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564384969) (lf 1135030259722092640) (lf 14564384969) (lf 14564384969)) (node (lf 3195149) (lf 936839987327189024) (lf 3195149) (lf 3195149))) (node (node (lf 84122774184073) (lf 112155421147203) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 810742498443296812) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1108016358136594459) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 1153040262869221412) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9463472261) (lf 878296495538143256) (lf 135253889826896) (lf 9463472261)) (node (lf 101716168335525) (lf 8264952076524132401176) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668971721) (lf 9298167915131978907694) (lf 128107668971721) (lf 128107668971721)) (node (lf 1135037413930401964) (lf 118756651761676) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13758734477) (lf 123156577386531) (lf 13758734477) (lf 13758734477)) (node (lf 167133283991596) (lf 783713201815928862) (lf 167133283991596) (lf 167133283991596)) (node (lf 12470512451469747699730) (lf 8265042170506912530496) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7047159865) (lf 127553281785876) (lf 7047159865) (lf 7047159865))) (node (node (lf 84022336846697872777953286) (lf 1008913530995081268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515577) (lf 963869287578779700) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1130533258909286422) (lf 778267) (lf 778267)) (node (lf 3408159) (lf 13959299104) (lf 3408159) (lf 3408159))) (node (node (lf 12617678988) (lf 138546787237955) (lf 12617678988) (lf 12617678988)) (node (lf 4362592303) (lf 9298023798844391161900) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 82472499068936) (lf 7315726437) (lf 7315726437)) (node (lf 3359063) (lf 1153035864956862502) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9597689991) (lf 83568118751256) (lf 135255903092846) (lf 9597689991)) (node (lf 3154485291) (lf 864774698855563288) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 7527172400960118521908) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040902830) (lf 738668406630514702) (lf 16040902830) (lf 16040902830))) (node (node (lf 11745353871) (lf 918828892922937388) (lf 11745353871) (lf 11745353871)) (node (lf 64325255864357) (lf 7896026205547059920926) (lf 64325255864357) (lf 64325255864357)) (node (lf 134154915823764) (lf 9298167925027583557696) (lf 134154915823764) (lf 134154915823764)) (node (lf 1153060609606975676) (lf 7969741119849947774998) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782210711) (lf 100063074762787) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107875993) (lf 963880282695057480) (lf 101717107875993) (lf 101717107875993)) (node (lf 794719) (lf 16845684774) (lf 794719) (lf 794719)) (node (lf 3227943) (lf 1071975465952673824) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552427150) (lf 6420178589958019465240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738222010401) (lf 8265105209906579554348) (lf 35738222010401) (lf 35738222010401)) (node (lf 16443547845) (lf 1153011673687425032) (lf 16443547845) (lf 16443547845)) (node (lf 3514795) (lf 118759604551736) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004103) (lf 783715955963707422) (lf 1153052360450097232) (lf 13490004103)) (node (lf 130303739125925) (lf 8265105198911463276568) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9298167918430513791028) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 8781532962685419290638) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 1135014320024813612) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 918821190637289502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571222) (lf 963882476215320652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3187075) (lf 7969930271034297679894) (lf 3187075) (lf 3187075))) (node (node (lf 31337759301641) (lf 105564055928896) (lf 31337759301641) (lf 31337759301641)) (node (lf 417819) (lf 6641611587432091074604) (lf 417819) (lf 417819)) (node (lf 12986944728738600517712) (lf 16846094424) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359035) (lf 8707691955289546227748) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 92369177919512) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 7527091332868290822190) (lf 1663171) (lf 1663171)) (node (lf 1108016365787996326) (lf 130851011411976) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3457393) (lf 8707908139066776682552) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 1153052358839484472) (lf 155659)) (node (lf 10773348923200854310916) (lf 6420241640352802766872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940561512800755778) (lf 9297978763947629002798) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 128108474212521) (lf 8781587002582412951560) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342651529) (lf 864777994370547742) (lf 9076870059731589120088) (lf 11342651529)) (node (lf 846771849111306380) (lf 1134990677303492632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062963875027648652) (lf 7896071254737473241142) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980549861) (lf 134149948997646) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 878307492130979886) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 963857187447881758) (lf 1499191) (lf 1499191)) (node (lf 53332287348809) (lf 963882477960216652) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 8781623039076013375510) (lf 3326211) (lf 3326211))) (node (node (lf 48930482233365) (lf 918844288233209928) (lf 48930482233365) (lf 48930482233365)) (node (lf 2056381) (lf 7895990184446622285868) (lf 2056381) (lf 2056381)) (node (lf 123710025179345) (lf 16846340214) (lf 123710025179345) (lf 123710025179345)) (node (lf 3350935) (lf 1153029267752779812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 1153040265016705092) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 783709903281045528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333810761) (lf 8265060175009817395246) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722712141) (lf 1062926485121400844) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1207006484530044938) (lf 1135014319085289502) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 855780147877691534) (lf 7527046288075924013086) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192777) (lf 1008906378532208694) (lf 62128917192777) (lf 62128917192777)) (node (lf 135805122822326) (lf 828743699054985236) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 12147957909) (lf 864790088998453300) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669479) (lf 94569275195436) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 137998104789004) (lf 15101272265) (lf 15101272265)) (node (lf 3244303) (lf 936849882931986464) (lf 3244303) (lf 3244303))) (node (node (lf 101715094446217) (lf 1008918479804039244) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 819749695416352812) (lf 12953559213) (lf 12953559213)) (node (lf 1925351) (lf 78074452492296) (lf 1925351) (lf 1925351)) (node (lf 3440973) (lf 7969822193439333613606) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 810731500307120152) (lf 134154915053656) (lf 11074117765)) (node (lf 128104447402121) (lf 7527091320773662916632) (lf 128104447402121) (lf 128104447402121)) (node (lf 972891882211803272) (lf 819754093462863924) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7584210991) (lf 17181016076) (lf 7584210991) (lf 7584210991))) (node (node (lf 25840603750411) (lf 138549740404803) (lf 25840603750411) (lf 25840603750411)) (node (lf 3557187603) (lf 6715425577628246376478) (lf 3557187603) (lf 3557187603)) (node (lf 16443449555) (lf 8265060184905422045248) (lf 16443449555) (lf 16443449555)) (node (lf 2072827) (lf 8707836061681529323540) (lf 2072827) (lf 2072827))) (node (node (lf 87421443301511) (lf 864791188510081078) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362543159) (lf 1008906383364194358) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 138004279394336) (lf 2056415) (lf 2056415)) (node (lf 3178785) (lf 16375513120) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 117655261069379) (lf 1302559) (lf 1302559)) (node (lf 516151) (lf 900814490990870572) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 828737101985218568) (lf 7315693605) (lf 7315693605)) (node (lf 3359067) (lf 1153051258119880742) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 1008889885857701912) (lf 8560262142076933308496) (lf 11208417415)) (node (lf 15772016811) (lf 900803495874592792) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 918833285265195060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856913489) (lf 6789140487533087719438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026924173) (lf 107213927071788) (lf 14026924173) (lf 14026924173)) (node (lf 93091568025198314593337364) (lf 7527136360068471586846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856315822162) (lf 9298077857433082495048) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 210014640521278) (lf 8707691947592964833302) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 7896026202252887867526) (lf 900825489529700416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084382990303170461848) (lf 1008918477992099916) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778319) (lf 1130522266074546232) (lf 778319) (lf 778319)) (node (lf 3178801) (lf 1099005860212703264) (lf 3178801) (lf 3178801))) (node (node (lf 1297071879269629976) (lf 7526983234382605828120) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 141300197728441) (lf 1135001672419770412) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986815079) (lf 8781478916191355863048) (lf 7986815079) (lf 7986815079)) (node (lf 3178857) (lf 17181376568) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 118760409858116) (lf 1204357)) (node (lf 99517145063557) (lf 7379472332187444281368) (lf 99517145063557) (lf 99517145063557)) (node (lf 13758963909) (lf 7896071250339426730030) (lf 13758963909) (lf 13758963909)) (node (lf 1049465172316979368) (lf 8781623031379431981064) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454317793297612932) (lf 918823944785068062) (lf 9003074085033454960744) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 819747501761806366) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879407095822) (lf 7527172402059630149686) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 2023543) (lf 8781623034677966864398) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 95662746656814) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424633258007) (lf 8265105202209998159902) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106505241) (lf 1135019264605814860) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 1153052356557783062) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188937) (lf 963880277192015939) (lf 31338296188937) (lf 31338296188937)) (node (lf 1466539) (lf 6715425585324827770924) (lf 1466539) (lf 1466539)) (node (lf 123709958062288) (lf 1130534362313244752) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506497) (lf 129753378816036) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 734173610880778264) (lf 1153052359644790852) (lf 4630585349)) (node (lf 100617059360903) (lf 9297942723055982067736) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532535098593321028) (lf 1008901980485697582) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 68726792233005) (lf 7969732107153134878732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 107214062026798) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176664227982) (lf 774706004842872862) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716473473078755400) (lf 9298122883533751631926) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986913337) (lf 90169885884436) (lf 7986913337) (lf 7986913337))) (node (node (lf 1237015) (lf 918833290969448500) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 900815594260594734) (lf 135801968320663) (lf 135801968320663)) (node (lf 1008925627905540248) (lf 1130534357749841932) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 140749836845088) (lf 3162391) (lf 3162391))) (node (node (lf 828746454143238280) (lf 1135019267223158860) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 9297978762848117375020) (lf 1548469) (lf 1548469)) (node (lf 1990891) (lf 81372987424776) (lf 1990891) (lf 1990891)) (node (lf 3408207) (lf 114360350015526) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221798021) (lf 864774695835664408) (lf 130857453863016) (lf 13221798021)) (node (lf 128105521160329) (lf 819738702581776408) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 7379562419573154644020) (lf 1663051) (lf 1663051)) (node (lf 7449927759) (lf 8707836057283482812428) (lf 7449927759) (lf 7449927759))) (node (node (lf 9961448981879698046982) (lf 819749693805658147) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388627) (lf 810734799580200990) (lf 12282388627) (lf 12282388627)) (node (lf 16443400341) (lf 1008911876090347584) (lf 16443400341) (lf 16443400341)) (node (lf 1711436585663037532) (lf 828744798566613014) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 118207768879239) (lf 963870381587218467) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 918839888374759488) (lf 3825639449) (lf 3825639449)) (node (lf 137453853360330) (lf 1130494776941264932) (lf 137453853360330) (lf 137453853360330)) (node (lf 3178789) (lf 1044949469739221024) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614550798358) (lf 1135030259721961539) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575607) (lf 8265060173910305767468) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1062924286098145288) (lf 15906709733) (lf 15906709733)) (node (lf 3539291) (lf 1153056755678101542) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1188963496369373188) (lf 1134990677303123992) (lf 8707908152260916215888) (lf 1188963496369373188)) (node (lf 7315234859) (lf 8265060162915189489688) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114897932) (lf 9298077846437966217268) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194665) (lf 9076536752677232869390) (lf 7584194665) (lf 7584194665))) (node (node (lf 114358739894408) (lf 1008900880973979692) (lf 114358739894408) (lf 114358739894408)) (node (lf 134702859493557) (lf 864777997390446622) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104422856315822102) (lf 1135017065582280776) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 17249042656) (lf 9076680872263355498518) (lf 17249042656) (lf 17249042656))) (node (node (lf 18143619768341) (lf 105558351306816) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495894168) (lf 11275206734) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101321375) (lf 1130538758749208632) (lf 15101321375) (lf 15101321375)) (node (lf 3375413) (lf 140753326932000) (lf 3375413) (lf 3375413))) (node (node (lf 319523) (lf 711652311524687896) (lf 319523) (lf 319523)) (node (lf 140750441922748) (lf 810743595673223214) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 7969876220142187741192) (lf 7986798631) (lf 7986798631)) (node (lf 3195245) (lf 8781587028970692018232) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 134153572876356) (lf 1204359)) (node (lf 8412490009117514285188) (lf 8264916047727113371672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 7527172397661583638574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13355938164705535279146) (lf 9003074032256896827400) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 11476770955) (lf 107212987547678) (lf 1153056760107286632) (lf 11476770955)) (node (lf 7449468943) (lf 963862689837924382) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412365) (lf 900819988549009462) (lf 53331750412365) (lf 53331750412365)) (node (lf 974903) (lf 9076870019049658892302) (lf 974903) (lf 974903))) (node (node (lf 10268876947) (lf 95665028186147) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 9298167906335885885470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 138546787516494) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 828753594659684384) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210772) (lf 1135017065582231619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548349) (lf 810742496161595436) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1130538760896692312) (lf 827459) (lf 827459)) (node (lf 3195205) (lf 17181212708) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 107213659242520) (lf 129756331606096) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 7527082313574408159256) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668906181) (lf 963865985285799982) (lf 128107668906181) (lf 128107668906181)) (node (lf 1135037413930598604) (lf 7969876222341210996748) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13758472325) (lf 107215269986368) (lf 13758472325) (lf 13758472325)) (node (lf 7583834159) (lf 7084333437505344225310) (lf 7583834159) (lf 7583834159)) (node (lf 15101206729) (lf 7527172407557188288576) (lf 15101206729) (lf 15101206729)) (node (lf 7852597337) (lf 107762072190996) (lf 7852597337) (lf 7852597337))) (node (node (lf 47830836387863) (lf 963869282075697204) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 95668786823214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761883) (lf 1130534357884059662) (lf 761883) (lf 761883)) (node (lf 3490073) (lf 1044942872669356064) (lf 3490073) (lf 3490073))) (node (node (lf 972878684850651272) (lf 123151745400899) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2072765) (lf 7896071249239915102252) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 8781316786604770230280) (lf 1990819) (lf 1990819)) (node (lf 3342673) (lf 130853024677926) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1543626759) (lf 918817891968114712) (lf 134156257230956) (lf 1543626759)) (node (lf 1044936279962468488) (lf 864774696573861912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 8265006135112823734324) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 6051207674188580175886) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222795) (lf 900814494413422636) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 7379517371482252951582) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443285653) (lf 963875880890449984) (lf 16443285653) (lf 16443285653)) (node (lf 14020088509751603462204) (lf 1071939182068498454) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118209782145171) (lf 1008906383028650038) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107974297) (lf 1135012670488936512) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826911) (lf 1130533259848810532) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 140751447654432) (lf 3309861) (lf 3309861))) (node (node (lf 122056462221454) (lf 138551552344176) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819292319) (lf 1008900880974069804) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413)) (node (lf 3440993) (lf 8781532985775163473976) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188989885655097348) (lf 774708756708950046) (lf 9003074071839315427408) (lf 1188989885655097348)) (node (lf 7315234829) (lf 1008889885857792024) (lf 7315234829) (lf 7315234829)) (node (lf 130306155323589) (lf 963869283820683316) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986913395) (lf 1153012773601722382) (lf 7986913395) (lf 7986913395))) (node (node (lf 13959790728) (lf 107213927350316) (lf 13959790728) (lf 13959790728)) (node (lf 134702859460773) (lf 8265042151815214858270) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415255) (lf 1008916275210747976) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248813248) (lf 129752439291926) (lf 17248813248) (lf 17248813248))) (node (node (lf 18143619768329) (lf 1008911880586788928) (lf 18143619768329) (lf 18143619768329)) (node (lf 516147) (lf 123156577517664) (lf 516147) (lf 516147)) (node (lf 53332555800657) (lf 1130531062973005892) (lf 53332555800657) (lf 53332555800657)) (node (lf 3408183) (lf 91270471270436) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 864783497632940056) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9297969756748374245422) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527)) (node (lf 3375473) (lf 8781623057767711047736) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335435) (lf 3539325) (lf 8781587035567761784900) (lf 1335435)) (node (lf 10846928735012479320070) (lf 6715398552731947221016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120437257) (lf 900815590502498350) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 738667307118886924) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 1008893184392585246) (lf 1153056760912593012) (lf 1155085)) (node (lf 131403384971431) (lf 6641602572536254922782) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192783) (lf 8265060179407863906358) (lf 62128917192783) (lf 62128917192783)) (node (lf 135805928259798) (lf 7969669061156398088212) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10268876933) (lf 1135002774548742190) (lf 10268876933) (lf 10268876933)) (node (lf 135802102669491) (lf 900814494748966956) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564384921) (lf 16845438984) (lf 14564384921) (lf 14564384921)) (node (lf 3244301) (lf 1071947978161569824) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462613) (lf 112163272900684) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 9297969755648862617644) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1130538762373087342) (lf 1925349) (lf 1925349)) (node (lf 3424585) (lf 1153051257985663012) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 783715955561054232) (lf 17181573200) (lf 10000343173)) (node (lf 92919941079177) (lf 810731503327019032) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311039013001) (lf 1135002771931398190) (lf 119311039013001) (lf 119311039013001)) (node (lf 9298226494919463764140) (lf 127552744914956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11610988677) (lf 123156577386563) (lf 11610988677) (lf 11610988677)) (node (lf 167133284139054) (lf 7895990176750040891422) (lf 167133284139054) (lf 167133284139054)) (node (lf 1761491) (lf 900825486107148352) (lf 1761491) (lf 1761491)) (node (lf 1693418338862825528) (lf 134150351650836) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 84023517546404981246148614) (lf 98966986162228) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 1008905283852566580) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 137999715434528) (lf 680011) (lf 680011)) (node (lf 3440927) (lf 14496235552) (lf 3440927) (lf 3440927))) (node (node (lf 1212556) (lf 138551552344142) (lf 1212556) (lf 1212556)) (node (lf 4362592287) (lf 7527172396562072010796) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 7969669054559328321544) (lf 7852597349) (lf 7852597349)) (node (lf 3408215) (lf 8707836071577133973542) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10134560903) (lf 107212584894488) (lf 17181818990) (lf 10134560903)) (node (lf 11745468587) (lf 9298023787849274884120) (lf 11745468587) (lf 11745468587)) (node (lf 44535388872717) (lf 900818886755680308) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407344877742) (lf 747675606019473422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96217938911371) (lf 918828887084392492) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 8264961087021922041886) (lf 64325255864341) (lf 64325255864341)) (node (lf 134154513055892) (lf 1135012667536048192) (lf 134154513055892) (lf 134154513055892)) (node (lf 1153060609606910140) (lf 8781397859094644441110) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118209782145159) (lf 100066497790006) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288703145) (lf 1008916278968844360) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510338079) (lf 1130517866820010022) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 1098997064119549984) (lf 3260711) (lf 3260711))) (node (node (lf 35736342749209) (lf 6641539518842936737816) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362575905) (lf 963864885774172204) (lf 4362575905) (lf 4362575905)) (node (lf 16443547813) (lf 7231952413996934955016) (lf 16443547813) (lf 16443547813)) (node (lf 3539297) (lf 127555697705016) (lf 3539297) (lf 3539297)))) (node (node (node (lf 10268778629) (lf 810737553727979550) (lf 8707908156658962727000) (lf 10268778629)) (node (lf 130303739125901) (lf 963853890657894424) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027697860) (lf 1135006070466281524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389566517) (lf 114358739402766) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 810743601377476654) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 7896125284738862252062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068054) (lf 1008918473160114252) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3195139) (lf 8707800033984021921814) (lf 3195139) (lf 3195139))) (node (node (lf 48929945346057) (lf 105560633008192) (lf 48929945346057) (lf 48929945346057)) (node (lf 11584834534455200006170) (lf 7084333445201925619756) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 12986944728738600517664) (lf 16846225512) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391803) (lf 9076626836764408348708) (lf 3391803) (lf 3391803))) (node (node (lf 29140078338053) (lf 963862689435271192) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 819750794927980590) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 1153049060304551992) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p33516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489e1ec81d4a44b173c03b522387a60752910c6790d41487e2b883d303b5487601f803d037d486e8e1816724330f5c8e352178ba248562f9860aa4270ea40de52119686482c5a6520f871e0a9a8c6c223057e1d668c68758a41b0e14153520b879e0cc41c183e8a3ff10ec8ff472f901e1cba901c3fb0092480a904c4f7065205928d0c1ef2341481e30a8630a40b13042a7520388fa105a239c4730a9d0cae195832d072948060fb8238a3ff174c30751fd812e009a8fdc1ef00aa46862f791a080ef186431d407580ea000403b5153864e08e20cfc19f22a547e62f88658a3ef0914305479784ce0e5238ac7150f2d47d633c869ea0e717d483951f38526088a27ac54508fd13ce27a84f30a9d47c614a82228a030fd42e4840a89ff13fc2a18500a3df12fc27e473386221cca38cc7d10e3147b60d1833980be023a19bc33707120ce28f5c5d10c1d45de0f691768e6707bc39951e983de0a4c11180cf0e4f1d744018726a3cf003c00581608ebf002c0b147338bd2016c112413f83de03ec0b98309044a04fc182c75f0fea1cca180c30507060c028f2c56d0b1d478e0a5857109f9478609184dca3bf0e741cc839b173d47760b48ea703163ca20b4c189032a3aa20b2c169002e05928edc1f5008e084a320c5270b1d18f6320859f0c791d963ff8764a3b31bc42ca51d78bc2086a8eac32f0652094a8e9c109004d4746266854ea39f186432b51cd8cf21a328e5c6790bba1a328e4c381238f15bc0ed423b87ae0f6411d51c587aa0cc28e1c0ff02c547062ce859f0cad1ebe3d288170f5d46fe2f48fae8d4f04b417f46a38d4616a435351bd8c6a1bba86ed0dd0a9d46ee08d81c0a37307dc2fd823aa36f0f4489951b587160a228d9c82d0f0b0dfc3c98784a3630c5c8d7c8270ef3202c3bc51ad89ae07028d5c59d0cad46a619484faa34f0f4432b51a58ade163a130c1f904c2009a8d1c5f10ca946861858224a33f0f441f4519d8bf219628cdc2cb072946660fb85f90b71465e32e8712a32b090c2fc8061046d464e2fc8654a323023c02e80f2a31f01c43a8c7510e2b204438a476b90061daa8c6c80f0ecd462e2158d1ea313097c15351878be2182a40ac0090e9e203c37d4709902a1c243ea857e90132064360870b8e1620228c2c39d0da110261fa8408a30732fc57c81df14cd081e0f68206a303060c0bb818f1d3945fe1d086d0a2fb17c4304517b87ea170420e8408a2f31c7c3a9517785b6170c01b8208a2eb1a2c36e517388a2154423350c987ae43228b8c40f090145be0dc83c5026a073a8b6c1b9079203340e8516b8d0e1a0c2dc51698d2a1b8a8b3c3a30c5e1b52237c7db0fba1e3a234c4690a6a11ba8b2c4eb22c71f0439f5161893e191483e43f383ea01042ef82f3049208621f8c3f307020fc2380c7150dff002438086fea2bf187c22c515d8b02456e3749159a1561f4a39ac80b0e69455e2ea82410c1941ce0fb8325048a08e2836c5c3040d419e2e8860a9fe30b441ca4feb85960cca7f4d0671fd23fac3588ff0a0cf41b483386b520e541b635e86b320d9455600e8162a2a703fc0b35151897e153a395c8110e5534de69b854ea29f452c3f4514d8bc2013c20b479b8fa21e6a8a5c8110ea1452633c86a4a273157c2b48bd68e7744e439d51478c860ab23a0c70d0e81430e3e985808f63430c3d851458c3219528a1c5fb047145060fb823aa27f03fc0b0513d8962163a89dc3b3214144e641187d2a26f04ac08d8026a26b16bc346513384be0ab2898d1290b0144be1d483eea25b1e6438fc8030e3d1eb641187ac8e5b1fd439647f190061fc236fc6c70dbd44ae40887968f7b208c3de470d8e1a1ec23b1c8170ec544a685a87d48f871f743e147c18e161f02893c3a9038544963cd87d10ead448e3cb88110fd144861db81c2a23f19fc1d086d2a23b0e94309511b87520fa288cc6190c71445e3858779062d44562fb8654a227097c15451118be61822887c5d10d1a16a4304510d8b3a1a82309c12d03811846308859d0c25442e2d485af0ca944262ce859f0ca9441e2b390bca20b17dc35048219042208c3fb47fd8e1a1ff2881c6e7220342ac40950ff8ace191437150fd874e0fa287dc361214d43e62608026a1ef0cec1c782b0a1eb07e40fd8394a1e70d34878c56707821914877ce4d07c543b612f828c82a305440d84e4d9c9a1ba2875c759101e1e52874c3850551439e35686ab1eb143961dd90caa1c743441f150e184160eb414350df873a0e6c5e450dd820e07623b8c8170ee1436e1fe83ff0a9d436616282e6a1af0b2c86ac25f075a0e52869c10b032d434685a878aa19f0d441a68a34a19b0ebc09081c0a1970b1418b50c982920762863c5d10c111e463a7865d901e1d6232dc65b0b4e1972387c70f0f21431632386970dc91f8632285670d2e1b8a37ec6fd0fc2166a861c7ff1051430632390bf8ad61ba285ec6450dd142ee1e886f0a17303fc01350b7897e137285ac817102942ce3c490b190461cea857c569037219141e686e903a242b641587438fba1d0a855c82310411c4641088290e221c3440987b10daa14d424650a986be429e1d283e89c9b208441187888187030c1d981c29c97392c3328e4ca14b127c2ad8580a1470edc850c123038116160dc855f077e073a22ac45508fd160e2c285310b05) (ReplayFast.packedGroup 6 0x1cc472a8e5d1cce021c03c83e11cca0cb473585f523d608dc90083011cda0f5416f911b189d0cb67328e5d1cce0f8472b8b5d0e562d34359813b1cde2d0c196911a9ccb397473383e11cae399418492108e6316f409e874d035a1cc293cc1d507ae0f6411947e587520702398cedb1e223dec0e4808707c21cae5489223169916f62de8e688a0300e428045bd8e9a04f40438f891db63c4493181c916be499c54843058b7a03ca09ec16d0e9a3e243f28803035206b48ea8e691db6015c78881c91ef60c1412380610bea48048f583071f063abc7c980fb00720b7c09e810f0e561cc2182c803035a06a47bd8edb1cd23c440e4805702da0c14757524187020702182cf7701f60c2409e8293060a087a8fac5f323e91f96079920307f600f47c492410352069c788880f1ef6174c20b8117010e01e405787e503ee009a920c0f32482174c01e92738176105a920d27309a206b47bd92411f1949de0fb85f92402009c1678108a4e71d347c49273036549d61c090a0a4e7203c938c24f0c2149be240926d8a8a163a935c4e51f2949a620b85dd09b9499e2b781d6a4cb1af47bd52639f1615ec7885261835206fa92fc457013949766a9854ea4b72a5424d8a98a1ef0f5487b5259871e0cea920c6b91f251d3690e874ca473024c22f91730f321c7c0515233a24645ea8eacf8d083a3e0a3a6c05f0e9a4754919824f1ef5475602f874d23aa48ce04781a11ef547563a691d501e648cc2decf891f1a39a47bb87ff0bd247fc32e87e70c0a45ec2de8f8324063e3a919c2431ef512b67c68e691eee1ffc2f48059052612b439381e3231947567c4880f1f1a10747c184d11f261aac7ca91d50d45486e1c281c0895b39a43ff84ad0f6619747c68f7723ff016492051e98bd2088a8bdc5c10c091c9e02c829304461c9c0694759857e1d6410f474d8e9a3c428bac727043d45ce22f917a9023176420b474d8e9a47b43088810a2d30f4488d47f589123e423f2c803101e3ddc7348f8f07c20a4c02c8671231a178c8ff474d80be3e243a682470fca021c3fa87ff0a5e208c757818514cd298e05580268feb1ffc7c5819314cd1f963a682471f12017c40781a30fca3e3420e8f8309a2298c4118eaf030a1fd2531cf93067a134c7578301030a0b7c51c849b14791d3619e805f04a61d340438f891cd245a429788231d5e061453151699f123e2c0c98a6394c612247c890e5a21245f2836d10b24911d367c4805f010e1d3407947ed8b12153a3a6c33d04a63ddc73483e1052601643a6852f10463abc0c287ec904703fc90d47ed80b20a4c3f6849d091246347c885e3221218223f6ca790cd619c47c88f8f0edb17c48a2474d87c2200c7c592030af6064c7c78671057e1d9c3b6865d0e9a087c3f681ea902f0ebc0e148119f161af47c6480f8fca3e2a405c5f9046d200e7c5841b1f051ffe3398f8c8feb0cf47c58f8d1d5e19cc20e8f8309a20c047c982df147d1fb60e3830702c9002639680088fcb109c7c647e380b247a23eec5bd247111e61fd84788fb7199491947d183da41b20b4c18f02d11f3e36391748f9b158c8b447cb892e45ca0e5c1b9039507460dc81d0840b07b4102420983da0822203c3f5080d10361fa840c8f270cfc87241d38372074a0e7c1b9039d07360dc81cc844f07bc113421f83de087a111c1ef044508860f782208e8b1e4c3a247398f261ce23dcc7dd0f711eae3ee87da8f431f743d547878fba1e8239bc7dd0e6d1c1e3c387068e531e1c39447058fa21c12390c7d10e411ea63ff87a88f3f202c3cf477390161dca30bc8170c2d1e0640b87808e07205c38147a5902e1e923ddc8230f751dd641187748eff1fd43bf474d8fea1d323a5c8030e951c76408871c8df7203c37d46178fda185a2cdc7e50b351f263f1859a8a831f3c2a047c78f9615023ddc7c70a811ee63e685408f031f242a044bd8f7612f23bfc7b909790dfe3c0837e8e071dfc1bf40098e06002237dc6fb00111c1638280088e0f1c1c00452578a36479211dc1f70475475e0fa91d6a32b07dc8ca515f87fa457a8b6c56922d949561e890fca2af17d48ab426983f209a211bc1f7046d08d60fb823488b30ff422c458583c6161210dc1f5043508660fa8218842b07d410a421783ea085a119c1f704651b7636386dc8db71b1c36d42d383f60b4a109c1f504251b8636386e0882f0fec20b432f80ce0cba839c06720e545361fd914c88f311e420b5253871e0e2c199436f86da0e941b75251897e13e2147c141004d0a2e1458385051d0a8e2a0837f05461f32927c6190c6d480e2ec9202a1af0f5486b47838ed60afa151c7dd0f0508e6121806103ee46542fc829f054608e2926c0610486454a11cc23924970c741ca52498bee1a7a8aec043087247b28a1c55d22b90cbe0fb832f2285491e0fb823b03a949160fb83270bf608d28a9c1f722a5102e1fa85c10815490e1fa840a844b07bc11251f183de47c2920c5e923e548fe2e085e50cd218128a9c5fb22a548f633c85fb0d3d48ee30d854ea47319bc302522d834e48b291bd19700dd48d6264854e827f016c09f47ef90221fba391c80f0e4548ce13b85c508c6481a918c759057948260d29208a31b07bc8c6522f835248b601f808e800f001c09e477d90461df41bf522b89820422914c9e5244e288a8f9c1ef23e5)) (q (ReplayFast.packedGroup 6 0x18bc2aa845109260ea495781c2a58b0f1c961c6970dcd4b062a184d8a57f3e646548be71a2e31cc16283a9038242840858a79068215541cf9167103219fc3b982e6a56f15b495b52bd81ba471a95dc5290b214ae61b283f0a56f146c2c84be79f3212d45e88bad17b22f9c5ce85550ace0f1c34b9103223d4ad62fa82349f330f3c7cc858d225d3e661e78f9922354ace04380eca5631f0c4154f99896e12d495586ed09260d6c1ac83e71f324a94501851919ca33b45e38cfb038615543178451255f027c9539166a55b1e8440e4f99a5560f9c9528f98a533206438586c49f3312dc25a929925560f9c1ac86ed214e124c31e81c3013e03ac8ed8f99164e2da45bd85550c5e459c706881b0f522d8421284689f3341fc7cc8275164d4aae1e7912ea55311642a752a790361ea423552a58172070a951c2872543098c31b529f89ba136494ec04d1021429e1e78353214d4a6e0258212a5330f3c25b929522350cd6097868f06694a5e11482a6a52b0d6430852938baa0852948c0cd166d47562e691d4a51f06748e1528d8baa4a2e0208216a173018c85c42d382020b4a8c7c02d231e49aa944c6730c094a1e02380f6a50b1784218847890170194405528385260aea919c04b24654a062e689c0a4ff19ec16940078392001a93ec067064a480293dca79092e2a0a935c5c323a9457e04c915e84d309a41ca52658b861794334859723a9498e02a91f0a47b0ecc0e052398ba610cc23cc04908f147c62f691f0a467092c2ea922985e20862908c2dd2421489e2e68408a423172c10451fd85960cd2736c4191cd910de2e984370c1d465e8cb8222a3eb10f430851ef80c2023a8eac03304e6081a8bac05b061208928b9c5df043144b61d690eca24705140844f7b80be0684047472f8baa085a391c3d121511c8617881bc8b2f452c3f48604819f024c139803300ae07b407d80a10e361c8437d87570b2e081a003c0570e461cbc00380ce9eef136c76dc5430b1d3abe3a9871f014139be02c82930bd24632736c5cd040e44949214e6ba40208dc10c90d7042d39a62f082189cbb15c48f74e57874e0fa472ac38b051934162f08216938b0ebc0e049c18076490a3a6c5e90e99208e3bb831690170a9440547f5a4663972069c0d31cd11d661ad83e884ff09fc30e87fe8b7b15fc3c087d4895f099c2dc43058b4e18da069c30500c2034c2de8759095e10042ff8d531e22111441181ad048649347ca86ab1f263e5c4e09201064a3b6c92387f504720bbe17783e706e11fd60e48f890fea1a5458349c18b7a034c3ac84af060a3e24411924d1f2a1aac7c98243080217fc22281ad1e2201842fc84d50fea3abc4e08edb24f207240b789e89383090c0d6832506df0dbc0e048239ef61acc35c8f95247a3e4a3ffc09704d116f618287ff1f1a39bc2de88231ef516f62fa8f1100c241cc92685bc90471aec35a8f9323ea3e523ffc3050bfe39b4358924d1f2916f676d9247039205ec93589ea895f3e342218f8a860b0c1473444ad87a60fba203c5170a1229fa191c5c5012600d413b80a5225a1022182cf771cde39540698f89060a110c9318f111f160a4c1918edb0b7a05ec0e487f51cae34149338f8f0ce227ba191c0d31caa39bc1828443095a0a4c7c58f111f12498c21d805f080e14440c38eaf007e0c8c41191c301fe27044e28c3507b21ffa203cf831f12498c20c8e6b0fea34147c7845d0ce2171425787b52256101a735cf8924c639ac7c4926314ee19042a184da9caf27b49138a2a8fff47f415344ad9f163c447c48f7b032627f43fa84aba212461a182c0d308323e2425687591f1a1ffc255830522f512b67c480d308323c447c684ad0d621adc3fa8e571f2939be04480d29a0b17c473343239f123e0c716845f2386208c0cf83230652076c7ca854509021a546824e6da4ca3e323acc7591f1539ae4118a769ccf173c30545bd8a0a3e247888edb039216f2732c3850385395604580d28eb310e47c1474d8b8219cc30283058fce04f632e91fe81a739a41828061027a1d641828061027a3e24069808f0052010c01e8f8d1f0648e471640d38e9a04f406983051db6090c72a411d823a042272ace551ef5397601a91729caf3e4c33c92489cab3c440e4817907c227949118a52860b39a409e874d01a60c14308824f1eee3dec1498edb1e2207240bc92289007448c203430581a60c12196c247011d034e734813d01a60cb43dbc0610eb3091c047803d01e50cb60698061065a04f43a68f8923aa010c04782431f123dec76d8f1102f207243ff852f24ce27ba398c38106751cae02181e98ba6105a069c1e90c2207a4127874d1f123b6c02b80d3093a3dec7bb8f1106120a4c1f0875881a73ddc0f4824f1ef61d3476d8f110612015c0e4829322ea034a394c5450b2507a67c48f77065a1d3476d8f1100ae0a4c25582230eba1d2c8ea81c90e4e126c26981e902de3aba255c5e91f190cb609e8f8909560cb473444ab9006010c030808f048e203a196c32d1f121d34407824f1006010c2e9841708b63b6c78880f32406072402b8f891eee498c7c782930ce212ac3fa85f10c1d12ae06984ab0e521eda2decf8b24c605ec53b926713d10cb67c4874d1ef63b6c78883e1039205e402b92631eee07ac18482930e8e197410f413d8e9a04f42de81a9035a) (ReplayFast.packedGroup 6 0x19cc84686c3252a1a5c69ecc991746323c4c4c3a30473155436a413da6964a9413889e505c6078452283a9224e07048a386ed0c7a02ac022813d032605ec0c8851104724bd432d90011e16385402f808f06b244fa11cc6ed07520704893856b079a0f441f489890dd220ac3a181d3018a3a34885910922fa08e415382670caa17dc82c86ad0d62423c17a868c84734e0469e82391b813a367859381055d262605581c1008a190c3228989131a33a48dd861324ae009c3c28e8c827b46bc6ca83d121ea0fa409e90830cd219ac83f90690c220914746c0e7055d04f66ca80452212457c8be841720fe408c33990690b16039c07590db0a9e3a3470681030392014c01780271e0a01c40338713027a3efa8d7d2f50cb6420a8a3d2cb25ea196c84c863d0dba4d540758e1b09aa06448444a4587522f1452282b5183a0f448548b5e948b15ac1e68c61069e4d6c64a8697026a0b148d74a358d2e0b148d986e68f0b08ac117836c85c7451c53283a90382042c50781b9079a0ad451183d107d20cf44fc835906be291451a9365073e0b14412882d0f0a1dc413682e2a7030c94033913ea28f283c8a3938114d1451e9a58a610aaa15ac8a3538187561bb496582b514454dfe288937d8d2a13aa9bdc6c11f321b9a9bcc13b26ef1bac95fd0ad03a509c695289e5257e0ea40e093770dda1b741389354a6ef4d2c5e392d519ca33ec317855519f60e8c1e6856b0daa204c85586e70d2a4dce92b8cf2a57f4afc67b535b879e0fa41ac8b5ea57f078453351478c5e0e8c1d486d5102642ac9628a45079e0fa41ac89f8a1b303148a34acb8c4a18ac31686df0176339a10ac5db04290dfe3bc837e93cb279457c4ab9879e446a4f2d2a5154a279457d935b15ca2ae486c93731595436619e862b074619fc36888190ee62a441ac8ad7257e43629b9c35f15214bae08581bc9573279457d92a5154a18ac1d1935b15ca4bac1f483d1079e2b5c55c8825216a4dcc36a4ab98d2e2ae2975d35b07522b9255ccab925d6191c372537584520aa29b9c555038602ec579536f8cfe45fa4f2d35b15ca4a9455283ab13ca0e7c3098aca93cb4dbc4f253718bbe176c370536fa6b62b949a5c0bb224d4d2632d909293cb4d6c579934b104a279457b8ae50dda0eac9a48ad7078e1a5c1f783d115721b943298af493cb4d2c3ea935b15ca0eac85089e50aa2157457c8517094a15f29b2c55d25854d2e9528aa526da4d6c57287a526961bb457b8af90aa218b42529364a6974d6c57283ab0dba4d6c57283ab26954db604f9120a69719f43b8935b15ca0fc419e81c102160bd456582e7058a4d2a36bc62f0aaa1b5a9b5c3b70dbd4da62aa9166a6cf08a41ae825085cb0dec13682e4a6cb11ac2288af4a6c70ddc173536188a211aa9add2a526b62a929afc0bb26bb048c0df535b85722be29acc56d0b254d5e2eb8076a6ab13542ca53538572460a881d10322cd4d4611791c48e0b1c142cd53118ac64c429a7c695269b0f043734759879e1d629a5cad726930f3c1f753478cfe4c829a2d2b109d54d0e1ac83e8a6831f4c99fd0ab267b15749624261876602e40de8113023e01e4043826126194cee2b290ab26730f34988533788a232e299ac4b50b1d4cbe05a932ea66742ac85ec569079a42f2998c6470dd14cbe0568026a65b082c128532b8a8a120a3c9c6990f254ca640990ab264f15ac9625325a55a11928d7c317235e1b9a991c45108c94c861629306a63f087418a530787424c1a98ec3c50aca04ec34c81d3062e4c6e3bc873ea633177420b42358bf208d298bc8130f5a123235fc6970dce3e6435f531581b60a9a989d0b50da54c4634a86e6a61b02e4986530f9026447a986c1bd051a0a1c08f9308a61715a406681d2a613176c10c530785ce1dcc40c86d2a60b082c17e5303874e4b2a980c4bf09f54bfe05c91209caf02e472b52fda5aa1652649c6950d2e324a97dc45109194be69368482a5ef049c17f52f58c8e191460c52f3903a4bc63d5857ca59b1a5c96692c4a54b0ecc95252ef8d2e0c5a976c56f21914b3e34d82c5259d4bae1e583cd15714ba61d592caa57b0f6495e52e78a12160a972c3cd0dce4b8e85681d0a5c31ec424552df8ace114488e52dd8ca61ba2881c69522054b6e2d38608a5b3209496bd0b5223d4b5613883a725494b4e5b78653166d447637487b1091909c688e8270a5a3440436952cd8d823e6638588269b3b1e844154be78f7220aa138cf99096a12dc13886ed07561b7436f85d70c7616bc2d3861b1b3a325c36386a1256e32b434a8be69b3b09c437692b71f3209c41d586ed0dba1b7c2eb84b50c76169c2d786a1078e4b2c30c92cd186e2f7c6888c770ca609742b3839f058a1a5c6ce52cd9f3209c41d586ed0dba1b7c2eb84b50c76169c2d786a1078e4b2c30c861b0d8e12dc2b1869b17ce318c5e38c1f259a0e7c162825d1b3b3674967d1b30dd54b366768653183d4b2e1e883ee97cf2f9c2c392c98a1a4122957c3d105592f9e2c884c70a9d09c67cc84b517ce4abc6508d0118da343c2b38270a57f042c3f24271878e0e7c16283430cfe4b144128771216a0b9436986d10a6e09c438152af9f324afc9578cb518fe0b142b383c70752070c07392c5104e0d0c34b8779062e04bc93390a1163204d454352c78d361b9a957cbe7257e))) (q (q (ReplayFast.packedGroup 6 0x4fb61ba87c6a4ff040493f51e980aa47a29f5c05f01fe06740b353e98a32145c2888cf0a7cf1b642c686eea7cb0b8410453e380c6038a9f0c36504a14f762e6803b27b94f7e01d85cd040d4f762049125040d4f6e22d93d98b821022898d1310da94f5e02385db050a085a9eac56b03a14f4e00580e2a7a3019407153cfa2da4f3685983e2a79715ac99390ad22dd4f2693593c7a75a0af2918c295246247c29e0c009021d11de01d85cd2782475221ac5d9008610d423b53c58b62168c259863aa787110430853c1a24a10229dfc61923f14ef62fa860aa6670a1c31e523780aa48dc8f851f78bea47da8fac24b23e944d689a8638a14b429499987d2a5b7173c96d863aa2f345e4052539180964e429ddc2910ed60aea9dcc2410c15466630c9198a76f0fec22553b5864e1a82108c211050d10c62ec843108ef11dc20b53b38b9e10f430453b18ea201ba9d7c09301490c8e23183228fe71fcc3cd8408a75b452c3b453ab864a479a9d4c55f22054e9e2fa82369a6f0a5469b53a5877e0f8a2cbc5970fa1073609b81cc8f9f0ec43e753a3825a048c1b353a184520d7412b539f8bb2175c26c539d8aa6438c36a539b83f207dc1535399813602542a79397870e070a9cad121008a4bd20adc15502b6009a9c9c4bf0a3a136a9c8c2f9270d4e3e13282aca7030fec1fe847e8d1315449b046858d0a1a242dc537f8aba4cf48ac857ea6a70f5c2b8815d03b105261eb814903a94afe2b8814b03ad48262b8814b03b1460e1eb815903a9459e39d8582a207074467bc73b0afd279628f93809067078c41942e58b5616b48dd8026855f09cc174413d855e4a944f282e503be283c09e9352891b08a415542e5827a0abc4f28cf705ca123465b84b501764afc529496789a61202246c967027a279415792a5176233dc17283cd0ad6123499b8cc10aaa4adc8818cba891b279409e856b079a259c1578a53254a2ec48c19167076e4484370809f24064e3c65c84510932482488386450a66209c41487c10e1a136424684bf03924dfc65d538f827a0abc4f28cf705ca4a945d8918322ce44840558967076e1b8497a86c708b6162491a938d8c3611629c5c22906e14e2603d80f4a2cf0f34660855522ce204c855910719714cde1db86dc92cf259c309c3af0c25482622889e5027a0abc8c184990c5a48224b3c13d13ca0abc4b380bb196e460c65c856b08a24c5e85e8499262b19149704b4d8aaa4a9c36b4967827a0abc5298c4f069e4a945d8839f0cfa27944b5896719ee0b9489081c3037e33041c083850216046c09592bf096a460c65b93150aaa2d346049307235e0b140138c8101ae4a5a95fccb90ad203cc92b80c5197604dc99c83cd257d4c5624984b5196e32e436b856908a20334324931699ef07840f18a5285cb32f40ef8a64855f04f44f292a505ca0abc0f18bc5057233da180c121060146be1c2838104564c52157d1af17620abc3179336a70f177c10d42af855e4cde8518cc0855f32f45d89337270e125c65c42ab855e0e2c1555387a70e154440d87a908d6027c9ae53878aa2459a30fc3af0c3d4e162a892f322cd4ce62b29338a707118c7ec53818246136a9bcd25305514d962ea821a85cb04f417290a1024614a41db81b7037e4d6c01e80bb0a86478498c84da8a831c3c2a0535b8de21642172d0cd21460b929aac0bb22414bd61db81c0a41311ac8afd3330f450b96172835d22be04f45a651afa6be32da8afc2e506ba2d8495282e506ba457a8bfc52923b10b9609e89e5254a0b948d7833d0a52476424984b524120ae45d18b93177e2f04162867f0c521554228917f260e206c08587a9037e027c235520985722f228d7d2a513ca04f417291df077e0cf40dc8bc718c633ec64b82c521f6339425a80bb23b206ac0df51a7817606fa8afc2b9163d0b965d88c4f19020b141e28cbf198218ac1d1833d037219fc172917ea28f15b4291858ea1f719fc36b82e5902620643be877305c943061e882a8a17f154c88f508f8226400626181089ffb0eac36f4fbf87561bb41f74f0b8ad60f3434d9378827b310c09e4f0587521d62746c67f0d8134f61e690be98870ea48504acb8dde0fc2522c3c921811c463228711220d187e09081bc85c7176c10b427187a243ea09ec9e5254a09c417181e107522914893813d0c4a4d2c30f8bbf0c522f244c4c6ed0dbd187e1d4862b0c5a2b2c3768ce6827b0ea495289e504e20b8c0f08a450382449c2b583cd2696451c376863d027a14142c6861f07a20fa4621898906b234f434b813520b2482477b4c43867a204c40c90ab0e161ba437386970cd619a4362906f0c224a541af8c990cfe310a30fc13d254a279413882e303c229141d4912703824d2c8a386ed0ad60f3430f86471702308460b83a30aaa1b5440990ab0dce1a5428d8c1a8c3f4a944f2827105c6078452283a9224e07049a59147027a16242c686ed0c7a15ac1e686e9104a42d4746861f1e0a3c2c7f6461f9f7e195c365861f24693efe31e85f720b21a5c69e835913113c2e1f486731ffa17c48be859f234d3c161a483e9079e34f24c4cb6316b2262458f4e8d84e24a944f282e303c20f342b586e9104e1c2c41290b50752291489381c12696451c09e858d0a0a1bb431e90751d1a40040c781791c2a3c2c02f913f079e0fa2746c63d067a) (ReplayFast.packedGroup 6 0x9741cf8702aa271a5ca3055118aaa447aa87c67f0da15186162834128c1543608582e6a92b0e7c98f544f879a525498853ff87aa08a41e6856b27fe513c19954b9a23218648d544ad875212b2a14d4291a1a2f943168d1ca85352e43149428a97352e45f14635876a18d2a85c3b50729542614386192a0f176c31b431786820c5a33dc67b0d1952fe1e694bea8c708a41ea9462aa0b08a4a81c3d5222543be1e090eea38b0f1c8e2869b027246c2a80c5ad0b661952a7fd0b121564362981c6ef260553f61cc94eaa6870f3c9a151c58ac64712a76c2c529d953ee19f8cb2a9f30e8411c54f783ea07dc129546da8da30eca7ac645185d51b6323946ca9e704e4a6e54f187a653be1d383eea9db1a5c14c54eb87825382a74c78929cf42ac988531f8d2e0f1c1a182c5037215aca0092e5146a209c062825b0ef24c7c15354e5a1564cc287bc22921ed538e1ea822906b2538c3a1882b280234f4347864326f1538e1ac83cd0ad64f540e780c5025e0c4ea71929683970f143ba90b10626072c10e80c5054d538e1c793fea9c30d341f154df859e4ffa967c3c30c8e158c96754dd878e1a6c8d892c6a26b175c89a54db859e0e52a6cc6430f99512e85890ab28960e3c86c45a98ba2182c2d4868ca9af175414554d587760f8a86cc3cd21b1534e1628825104e1dc43bc870b05ce0c5c0ba86c0a82b0f14a0a54d18b3a1a32a67d2d9264d39a60278e68a63704ec2b283172636073aa66c3ff07f61362a3ec69728f9532e1e09106a9931a8c80554c78ad60f340e754c587621a2c370430d879a0c329eac3cd27a95306242854909bd50f6a1e94c0a8d3526402082faa87b50f4a3454c388d24ab49b454c1a87a3222a5fc3e32166517aa5ec3a5233d52ee31e8f6ea97318bc68544eb8a6613aa92fc2650162497aa5bc47b0c792c3e09c8135161d52d632180c5055552ce2d785a70d4952c620784daa95f175c31c54ad80ce0aaa971cd3d079a15ac971549985f6526410b54aba7962eaaa54c5db0c71471634d86ea8f2f1b2c3cb429d853a4712a53c4bf0a3a103c26c54a58b9e182ca51c5a70c710c3e855830f0c8634f2187c3c5037242c485593d5061e03143be825b055905660ac8153004d5286a4e8067054d0c3e1e3856b28020c3c0e7549f897e059aa4ec2ad054e17e4900548da91a4cda958d2b109cd1a9e34586a6a9371cfc39a81969347268c4d38026a89715ac1e690b12156512aa4cc2fb0bbe0bfaa4bc10b25e95256415874327f5520ea4182fca927176c88c549180c6058214cc3c321561dd414c877c8e0314fc27540738e0201caa47c567199d523617a92f4a2cb15948b2548b8dee1b7aa44d2f505ea1b8288ec56722394d460a69350a90f0eb417c828503890fae8da83eaa18b0f0c86254858b5616c432a43ed87a60fb2a41c38907d9513e347812f289d06660cc873ea9031914667544d879a15aca268d3ca8ff19147b9547d8d2a32aaa31c3cd28c551ee9e58c8883331cd40cc547983b2018c0ed5477902642ac96354758de63d82a39c5f30d4151c62b283cd258e04eca26546f87964c42a36c6531a2551ae02f8166a8d30d2452d54678ef20c62a31c25f054e444c062864328c64f52a32c0612401518e8568d3ca8c304d418b545f8ad645baa2ec39d0da5516e29e86e68dcb191c32d8f7285330a64372545987aa0ab2a2bc20b0515515637b8f2ea5bb159c96e545380ba018c0d85451a83220b2a27d401289b42b40e7544ba8020cd40e7544983f6509aa22c3c12889436669e90d927a9511e365826307295116409881f28870c34a0c428f828e0a3aa20c1412455478628f84bf23c10a661bd82990629435685a86d481c30b3486a40df81c2037a9c9c40f272550fe08c8129004d50f61a88347149950ee1df8351279a4fea353c3af0d4d50e685981d0a86f056c0ec5435871e0e14257543394fa04ec4f640df81be009aa18c5a50b460e3c1c2826505fe0bf4025942f822a009aa16c1d921ba059aa15ca4d195604dc56f47378e6e1e3aa14c62b179d509e1668026a84b4f5c18154238456038415544afa1ea12bc1ca5421a79a45baa0fc06104655076207847ea8370d4479750e38776438aa0cc70f07c5505e1a883e2a82b04ec2b281ce847318a411c541384ca4a5a9f2c25f05111afe1e386be84c34f04130539d873a4e723fac41d0fe91d3620e874ca6630f2c99845cb8b964f924f2c4bf13c94e2606d93888d13125c34441cd8aca0732972c56b25c94c161d69304a3e701648f9477f87f21dfa25ec3f9097950062b59400a58f0f1c96352278076489a947c05f251d1b5e1d186d6a4ff0f4c8e3431b8bb60c6a176c2ed24fd34160278d0493130eac4c4528d849a4a32395c43b0e55475e02791d6a81f0f3485890ab281d50461e99208a81f15aca0081cf0d1e04bc27e540d8aa212942c0540b8ade4aeaa04c1c10386025489b540782560712a02c56b102642c485581d128070a5c69e5401879a1b9a9ffc22923894b1e2b192c6861b15ac85890ab039e0c3437353fd8aba15fa9e0c0b90c3d45968b281ce8063024c01893c0a7f7159409b81cea7f315fc9fbd1590dcd4a5e1ea9296a7eb14cc29883c10d2a4d1437353f383b604f29f8c38f0706082c14446358c6a1b7a18dc047050a086a18cc31b06ee0c629f7c23b03b1)) (q (ReplayFast.packedGroup 6 0x8846be84271af5088611f82490002023411087dd083217841c38479038535a611087dd09ee134c6b447dd80be0e1c1c683910eba368c0d184f71ade0ccc1f4913f1aca35746c38d391a820c2cadd4221871a0e44110833327d61f740d181651ad235bc6d1cd7b083a35c26b7c547071a03a40ed4d69883201041c983870722178420b84d105fe086c05e828d086a0e1c1c882ff071a0ccc6b28d5d1b0e34e46c28d7b06160b7c3398c4a8fbb0e441c6833308320e4c1c3875d0bc235946ae8d871afa0c2c2138d7b086a11e41f48d411b020a3469583e104ee2e823aecd7d084235c2399c6bd1af908866cb8d651aba56e42fb8d830cd20a54351830704421d743b582bf07c23502205c3e11cdd02361268d7e800309346bf95bd0cba092436580012b8617a469d805b22ea1ccc11191f11ad235bc1488da2800308fc6cb95bd0002570c046865d23e2088c14886cb2b8902361248d652b7a19748d08d8680035704000823f049256f43ee87e92256197436595c30816023414a95c59b46360a046cd65070e0e34110830707d235041f0808d032606146be8d3909ee4faa205c393071a0aa42fb8d67081635c2ae1c23f1ab90236604808d1441570612495bf9ad63592adec7e7049208fc12687dd1afd56ee1f08185148556e6364869ea7cf167434f4da38bee197a6b3c6cb0d9207d41fd85e10b711f76adc8d671b2e359435c87dd1b0235c46c2917b0d7a19cc6be8d8927ce35ea6cbc5e91ab935ae3598d869acf1b2c36481f507f617842dc85f71ace1af43588d6e9acf365c6b38d6f09a21aac6b54d978d72368c3598d969b4713443598da2ab7335946c1923f0d721af46b88d8509a235f29cfc3ab273d56de13a82069c5f09d471755b584ea4f7c9d682c0a16f177485b53ef864a4fbaad9c4a50c5244c2ad8c5f10bf20952ac2c3c10aa65612ad7c647228556b61d1862b226156ae0ec813ca9ab0d1ca6a55a98ade0f4c0ec55a7826a45bc1a0949aa2d755642608023004a137c08485df22d619eaacfd59f1c0556963359230ab471c7c3ae55a1a07e406c20d904aab3f406c211904aab3b02ec243559b805a01c23f9c05500e11f6e23180350fe61f6aaccc2dd04ea0812acbc03b2249565620690eb044d408616e9020ab27378c0bd8dbaaa7b54f49a655918c8a29eaac7c55f0b024564a0053f78aba4fda1f5c3a707d5563605e828aab1700ec9089125a24a1032a41c3a529052ca63168b28ab13145c2c1543787a650daac3c135078a33da9cfc6ed0db942de28d90b6a4774e7c31b86cb247553ce16294f2ab0b0e749fe93f90faa1f7c85a870f28ba1abc1f152f785960d5c97b558390125172ac0c3e308de160aabfc5750ded55f62c1846f29d555ee8ac8582a9c30e64a7055798dee18d28d9c25d23664cc2abbc5590a1215faabac065274d55ce1e681d2aae31a54277556f87964fe2ab2c1df2ac9537e1ae94de87db0ea41f65441822e510296ec3cb25b9172e01b85caaadb00b47c450fb874643ea51ac3c714694c361d9930ca263154c89842f185e22712a24c3af287e5124181556b882255640135537878e2fe2a02c3bd2809456e2ae915b0afd22260f088889f83145ca9b4e8f8a2e276a73acfc11cea0a54747556987461b4aab3c1e5105d21360f1884ca24751149b450d5873a435208ac115224555961df93fa85f34bd417c955eaac70cbc27c5561aaaa37da2a4c54909b9557e1d886e0aa7b54f441553f7a7ee1602aaec55d26990bf61c4838105f938962318e24aab70f048a15559898204722f6c2950bd95556aaa9040aaaf37dcaaac425201d554e2ed863ea247130c8915551879a4ea27fcc5d10baa0bf22f6c5ed23193e9e89486d286233b947fc83111f4d4fe62ae93f8aa8f07d4aa3554f8a2632ea166c0b7004d0476166811caa9b16942d9863ea517176c9455123859a448aaa5c3890211552604580f4aa8f07dc128542f807e50bc0474cf78abe33dc0e755458aa61544582554389424e12aa0c5530aa2332aa9fc3af284f43d4a1383949e3f0a5c1498f1eaa7b1eac2c04fc1852e0a4c7e0553b8176070a426c1e1109954e685a9368914f157c1df873b8b021cec0e84893a79a074243dc89310f64da445355378a122852881c55f077e440aa9ac5170d852d3631783a31699436685590b104be0f5486c5533810e03d2a5fc1df297d13ae275911ea6af4cdc9ab936aaa630a340259308aa5f45ac36e552da662440411c552b897e503aa86d1010da950ae33e950ca5370b14a8a431da3b64a6c0de41cd872a0c741534199839a144409b8198961f2c3ca1551198b9e4462a94c5df0d19452633c868d0b3a4522a19c5db04352c3e5879432a9f72d1c59f833f16a5047ea7d8c7c817f02fc08f81bcaa4f06840ec552583f6008c00c81630675083e1298251011a1822042c363041e0214128531b858a0f1498d55238466507c03381aea9db53b498740c1823e0302a6fc14329bd3e667cc86c2aa4319fc35f52cf84ba4b3aa8fc35b07e1547609d94dca86f15c4a1b41cb826a072aa03c3b3017e501aa25c3d52895543e315950eaa370e6417340c1818206faa4bd49705cd516e5f9833f18050a66855945b053154661ce86d4a9db0e8485594ed0a7a4b12a68d00b2012488433c94d0aa2f517c39f87792a254c7e1d0931eaa2b) (q (ReplayFast.packedGroup 6 0x10740f780ad24f21c642ef84e10a523cc473d8eed0392496a175c27b0246022401e80eb1f120bac8f681a10bc30cbc7f442eb811207bc03081f7007a03ac38c85df09c206b47ed86b9207509ee07590350112039407585bf0bc207bc056c1a1007a02248f680610002048c0fb80eb09c245cc17582f70d165264056827b265e509c0a18233217656822f0c12300c207dc01e87190bc2177c27081ad00c200f40fb87190b3a08dc2f081230cda1c5238cc21704325564997471580c207dc072871504be4cbc15684c12a951c56030803d042e476c2ce943128b25192336c03d000201842fc8e6b0b3e1684a32823707aa048c0d9851f03ee45ac99791db0d3e47f230ac4a1094e126c68045bf81a6147c4074501887e14042138ef503923a0a280cef303923a0221fcef1039239fa218cf3f1e7a109c7a0440987e20fa41d586ee863b18648d5863680532ddc3018b5e80030c746c08001005239a49eb8816864715d4377431d800200a4682862507260e1c1468029000202e468241ef9a0a02f48a640318a2e0794ac24029864601ac0148493063a00c40008d7103de11242048d8127ae34ac22f8b58881335c40f7802909260c8c0358449063a00c4000845d16b107be1918d71005e00a401880010baa16fc6c085c508ba10243cc87f103de09ac21891871b0510c6331920683df35c401485bf1b021174191802f0062171420487950cba17541fa80010d961b240fa92930e5e004c2dc85f30bea07bc6c38d5d1b0a47ec1798d64864700a4249831d07260e1c0fa83230baa35c468f928d086216fc6c0828d08ba14046c18d0101ca10fa280c6cb0d9217c44d685b8886300a4249831d0ce2541c6c043239a3e00a46b88d7f0b7e36040188001064634ac2188d5d0e9a0394698443f891234c2218c001005235c46bf85bf1b021174249831d070e0e342188d65087e3502191c66d0b821f6c19185011b06202c69845bf8052124c18e95068a03365c3fa443f87d20f845a74029887e35ec0148031000235c46bf83f50b8a17542df923328e634e46c285010f2a182c0f7c5e30be217cc2fa8d831b0e357430a867703de1bf22dfcd65231635f42df85f30d6a361a2dfc5d50052000436586c903ea16e446286650caa360a21fcd7b0e2a16fc68f8d65087e1cca2dfd4731a3e36142df843f806200042a3838d251210fcad58d408e2b35ec38a806b0bfe00c4000918b08962d8238ac66f005335c40148d80886349341f9843085c71aac6c24029800200a468f928b04d64f5c695803505c635fc018950708b64f643cc871f275e03a4698402980024f5c695803505c635fc01886cb005248fc6c195072326116c6ae93d90e2a1fca014c00127ae34ac01a80310fd21fac895871d0e3200a4038826b000a0282171c5db006248bc1718d1f27b635742599156a7b71b2c02a87f30e2619748f891a31b050b8e00093c2805300c400082e32aa600a49ed55538d961b1caa955b98d960e4c1c686550cb617e415355078d961b1ca83552996b22d7c24b8b5aaa47018419280e9285f5274a0f53b58d9217ec9da5397801e002c1928166a513010421f91eca453012c91452858ca6191c676522f8d961b1c31b518b9ad63622018c03108320004308517587de35ae2c68d6a9adf347c6c18d811ad301546b44d6b8d8e1bba18ec0010a9a12049eb847e806335fc018895508320c748a6495592aa347a18ec0c300020e1c0e0812d06391d868c58d7a80631d84018838d0726017403082a70cb635ec6988d5d1b061224335829318611d8607593968063010420c8001011e00c42d18221842e4f0410c403188320004020808f072615341c383910062084c3b08d6b044239a23b0c001083215341c9803104261d8491783870381084e07580e9013900c600080410832023c0b68393070e0e341c8854b03ea009c07c87211ad603ac074821305aa50bc08481a1028651a4a4e828d2a4610d46ae8d2b1a6235c469c81ef00b20fd40184d6b883200043088d7d1af61f9e2138d7e8ec335c46be841b1af5084e0008393070e084c10c85db05191c868f6922f021108862688220848319a402c9230844348bc0d682fe809f0a5c5c540018e42088412080011a3e35fc215842d084a35ec6be804f1ae11c863f38221048235fc11e8d650e42359c6c18761247d359e36591928fcf35c4110823d0482359c2fd8d651ad635fa3b0c7eb0e3201d40c78d408e43000468f404f844208f41c3839109a2134c17f804e844308846ae4225863603da110c0011a3e35bc11082250d921b1c8ba8d850b7f1adc6be4225844a19743f38d6f0bd208841c394730ec216fc944804f250a1c82944cd7b08564a223b0c2250ec21c6402a8d6f1ae200bc2128070844b35bc11094730bd2015411283070d9247c46c19105086336143558d86809f475c0278393070e10c22dfc5bf1b0951ce36486c722e946861ed836aa2eb0bcca944e6f81ce34ba6b7c221049635fa218d28508620a326b4c665246134ee3228c1e92ab10946b847dd8d2a3002110c2211b110cc634a895484430e1c1c6813f8d8e0fa4378408d8d9251ca000c23f049202340008221027e0e441c683310a8e152c27d86a2827f365c1c8838d066235946ae8d3b0d46138c09f8d390d7213546c24221849256fc0464001811a0004124823f1ad2) (ReplayFast.packedGroup 6 0x33c45c422187fa0ffc2a786c70de1033e3cc87910fda0884067860f07f640446b884190b56168c00d801301d203ac73d8e350cb2023c4218f83043239ac7d58293116e09c4457484387f616ac00d926b04e622dc3a788ab0cba0e9c8ff875924023eaa32cc3fb01d638d480885b10b56210c7c1926b04e61d4c3b582c1057619a414886592029210e1fd901104921af44ba47918c1e033c11087ed0832168c00d801308421e4404780e901d63d047418e3f123a3ecc14989bb1f1a09247ef819310a2210c92a94bd043526ee13989bb23a9247671f8f41048608fc7ef8f8d032609cc428883d074e0fa41c582868f2308842108d7f0c1e033c3f685ab0b46006c00987911f1a03a40438e83116e086473582711f660a4c457480f87a246223c8c2210842203c30780cf0fda1e447d985ab003603ac0438e3f116e08dc13992551155203e3f681a716851e4611084210c1e033c3f687910ea61dac07580e91c7e3a0c13992828f230884210860f0fda47540758e3e8c1f08843cc891d0842106c81a40cf901e1fb420c85a30036004c1fd860f0f22023c07580e91aca38d473d8fd11ef648b47768eb7019e34e47c1479187f6203c5a790110c1e1fb45ac8fd10492090c7c18fab0bd203a40758e7b0f2238d25acc3fb101e2d626b2c3fb16b12d3e40783fb169e3592307c3fb101e10643f68221123a183c6b2cfd116b30f84798460f8b56168c307480f844210845ac83e1101d2d663cc8f40901f088420d84210fda10642d585a3101e40d47ed860f849e183a407c7ed01d603a4110842108322d645a78e3f1d0600d40498d650492203c7c64d659c7e168c00d8013011e3dec9168ef51d7a033c7c68d398c3e08625a7c7ed049e2d3a5acc421083216ac2d186091fbd2d3e20c87ed003648b42d583fb23d613825a1c3fb07fe136a4bac3fb1fbe10847e8491d87f64044213900c918b09d49ef489b8ade153a43ac3d92411218e97f863a902b218c4ba81df1135088611087ed07f6403c43a8fb1047e091c7c59041007620523c8c79123e521d61fd900f083216ac2d1887520661074304904090eb1fb407488751f1608843f68e81118a3f74127904123fe1d6c8a5926b01d638f2462ce81118a21d47c587ed0526247419e80eb1e7e38f41f082731302495447b49bba75a0aea462c6030f3241023c8c79124d521d61fd900f04421fb42d885ab049209347ee9041083a40cc43a86690caa411243ac0e91e7e102c7404221802621d400d85a30fda1064110808e90eb10642d585a310ea183c82048759f160fec807803b0fda205620e903301d603a471e8e81012609cc757926a901f09cc75791d4901709cc72747ed87f61fb43cc87f3aaaa10b421190108fdb0fec20c85ab0b461fb4aab86091c151fb62d185ab08321fb41fd8dea8fe310846fc47ed884218246fc472f87b2076a218c4310a4e1fb43978431886226542d885ab0caa26343228f448fdb12dc21885b10b5626543f687eb131a1954a3f47ed896e10c44ca898d0b6216ac32a86451a9510c66a08f4b07fa0ffc3f587ed0f3210c23f5c3fd07fe162c2a747db87f63cc420e8f408f3310643a6c5ab0b4618220f9c4251be907c60f881f30e051cce85592dc8e5f16ac2d183fb088a1c8633684468e3b162486d471987820f8a38ac4611e7119b6045860a8c6318c44cf84a5137518c624b849f135917862ad898c8bbf19a491843218642492a2dfc59d0b4e18ea2ccd1f30b3218c2280c061245911de2e18604887f0ea496543898d164bda197c3a30c56154c36a42eb8752502213dc5d70db24732119c45f08ed043e38f87990819025e2808430807b3b442728f488013022403080e50012043c01e81a124f204f479f8009007a49340d0808900c2039493c813d1e821ac47a4403d821e0024091808900c2039401e80eb03660cbc04b813d04f63d347aa86b51e4d025e0fb828f0292025c11983d9293909ee044810f024606cc004806103ee00f4075813d152209ec0578027028605145a1947116b909eea94858f0a8607be93484da821f048c04480e5007a043a07dc4a5093e3382004c1230112039401e80eb001203ec087c1a301560e2207dc06101f649340d092791de210c427f843f206640f42728a9681f717840d940ad8b8e56da004c089007a00248f681a1065e02b42138fdd0d664122056d0411fbe1ad48284009815a048c044816d00c2039401e927903de09ec0d68389012207b475e8f411dea3a0c7ef803705b603ec02b81c9021e21d4004427b83de048c04480e501d606cc92684310a02410413d841b2406404213dc4ff00c2039493c904d20823bd4828867109ca2c420f7c06101ca49e40568123011200f4075841d084e07bc13d900f0862480c2ee85012086105c13a80bd151109ee030927903da06b41c484d101223cc473d8eed1d6e3f440e480fb00ae00dc8bb8875102907be0568123011201840fb80e5007a09ec17581ad071202bc20b841d03dd0e2603081f7004e1304390927707120e3c16782ad04650bae2708417015e43e426e427b884e09ec0d9924d208e1aac824427b80c2167411b829128ca0c1c0b681ad04f63ac47718e791e4a3f8c003874f0b9509ee35c8ef91e8e3afc74380070e9e45da0f7d0170d723f42056c123011201840fb80e5007a03ac13d82eb0b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d2a2d8c013044225ac2f0885503ca145c2d88995002625ac2ba85ab0b461824a4286f913323dcc7b4839d0cce198489845b18b62168c89083b725ea4bfc05d88db0c7627447ad43fb9d0e09c2110c3fb096e09c429082210f32205486d422184e2004c11043fb80261bdc01083fb01163d2c009883703ca22da1fdd48507f6210c010889710a2212480388c103ca21b4322885e9183004c4c0864512e121263098848912f3d2c428c84310f52126424801306a20d3c4944849802621441a688489087149c1384815802616ac2da856f0d3e3d2c832869510291e662a385928c63004c4b8885f03be225a1fdc01307f6184c1b843fb802623041fd887b10861bc21fdc8c1137e00841fd84b30c6202e49e2899e8c6316c42d191210c6e416c952879887f752142d183fb089247dc12580f501ba241c83e86b90c61241e07b8907017618c2483c0131eae38247de956d246e0a540f28906937f230425b88fd8ade164a460c5b10b46230447e8021096e4a9435c863b133f4dac3cc905a91fb004c4198f4a9183230400988fd004208862c4822091fb004cabf48c184e20084a42887b1e9623040f2886d10be191482f48c184e200840099485130221444b885170c8a422243dc6f700274a940094871879a4fec285916680370f3c00d486386a63faa41ec55d266118fe1e595ae87ff426c14a8fca87fb02e414343318e424cf200dc35323f9004e00d83fb07fe004c43184d880270ff486d934b0036004c3cc85a30b6218fc19880211182155c62184930a0a15f441e87d5216a3d0c0f0887b10b31bbc256483d90b220f49c28870804b0f349fd401b80260ff486d934b075216c42d183310c761b844cf8c430b564bd426a912701ce03ac9db860b003615c44c385ab0b6a1a8447e401b8662009400d857307a6488c204835902cd267e19884b8931b1a548434987879e0d6420448fd804a006c0b084ff0ae5239e1e591b291c3447c28492f28e9b4bcc19747098e121b52009d34b002519b628b857e80270cc4010866d131a004c81b85b10b4618ea009c74d0c4a1e6447385a30026267c47048f786b22ae23a6c66d0e99239ea4288e720e1236e46d89870c5a2652473c7990c4a168c009866511ee09d4470cf89298a086a336c5a300260fec470866d0892239c7c4808b042d239e33688e1290a23f44df907104ea23dc32288e6937f23f44cfc2750cde23da47ec5b10b4618ec47090368cdb23f41fd84470b4616ac33648fd9b0a23f419886ee91fb16c42d1863b11c223f42d885a30c763ff2470c3310c6200821fec3fd0d8e218ca6643fd87fa0e1c1c6917487fb1b1c2d885a307f60ff4470863908fd238619880210b621b1c2d1863f1b02267c4df88e104ea00042a383fd07fe49727f1c00104ea3e224dfc4971af5267e4df899f0c5e239a198c5b10b4609c419886ed0b1216347f1863927021e646c090da9fc70e9c13883310b121bb42d885a31fc6030c31b4fe3a1b639e61c98e789eab10ac6f54f4d879e3efa7a3c58721b53ce673084891e8902f605e84808fd71fac31b4331a6964a942d885a30c7626243cc85ab0b6a44bc1c683cf21b615b4354833120b13cce8809368931b3ccc4cf84a113193cce24b849b130d3c9e8da94ee9df30fec1ff812309bd3afe1e391428e5f03743974eaf81ba076a69cd50d1a79275e06e949c9367117c22e8e268d730ff41fd8d388d671acc35c90970d5e3ffa35cc6ab0d72402a359d009213e1acc84a48fda0f21e663cc89d711fa18b44d94e87a66e135497a4e259e6638947a843318d2e0cc273cc001051136162d885a3076e4bfc97a863b13a3135437049cd83123a7a4d3c39d04712226ab290b327491f6e3ed8f3c9067222441988509113079444449a3a01a07cc81a47d98f521f62237c46f07c525ee24b858092b7022407a493d8afa242696b87d491e31f4c2c148c18aa615444d948698cfe4022010cd8512f6310c6c2897b00422744309893d10d2206488f85552696269a434c02113a236144bd8613127a0e84434834f0cfe0ea4484877305ce0b144ad83cf1181218e2d185b50c261a32010cd8512f627341d480250036004c010953b25fe218c4d188f10c5a39e46c2897b079e0ea4460c3e906b2230273cc5ab0b6a256c3508e6b8d2e41626cbc0b921d9361695288f1057227326b2c34d0cfe0e7488f9307103e0ddca0c4d3981761202431c5b10b464d2c4314b5989324d825a7c0bb102d2d0e8808d3c93770f4c4bac6ef07dd252686893a4925b0edc346491d81760712484c10b07fe0fec26f85a30b6a184c48448ab878222aa484d2f50d1922e61db81c485ff0e9417f48af847218a440d87a908d122ae1cc94e929d5226e9f8930485ff0b2c1a982fe911b362486d4721a2b215f210cc24d043109c613885ab0b460fec390860890871b1c1fe83ff11351fb625b86088e4312dc39047eb818618e23c8c56d09f109c613883fb0f2212dc2224791819e10c64b58995086204f495e82b7121109c6138879107e11e663cc89ad0c5e23da3ccc6290c5623823c8c2710f221e641f4838d0fd51e661c387ea8f23033c1fd879084e3033c1fd82710f23111421891a5027909c625b82708cb30b14a8e4271819e09c41b288b884e3033c42a912701ce49fc446813d04e20d7c1ac892d1292183e1e2951684e3) (ReplayFast.packedGroup 6 0x2e240ec81e115390c0e2a3838d06520d641ae81d916fe281c0ef8a9c85c736240048d6b0d6235f2144c0011aa61b1c13a82731b0252dc6954233851235ac3ae42138012347c2a3838d1a8203a49f9404f801202346c4804f1a3e3624004808d009e4ed410980131a820e342a395ab00ce4fcc0fb83872811084e21689551afa361c26882e283bb35343588d44809f004c1c882430a02152c119810900c203ac0ee93b503ee1b2c1c9854d0a8e0e340748213004e01fc1818437232a140c027875d0b1a14ba027c547071a4fcc0274437855a08c432a430380c20e4c1c6942e846701841218393071a0c940d08f7b2756275ca0f41dd8026090c280806103ee0e4c2a6838d0722152c02195230426474a04bd5390f15002611985970011013e0008d3f1a96351c9328d268013004c1198477008602342a6804f012e0c0c0ee82430a02023c0d68009090610da181c547071a076c009804305121b2c2a686c90a8e0e3406e80e501aa120c2f281d9082e235c5c08bc102b216740ad86531746197c5e186a90d36367a0eec04f04661aac1448393071a04f40ee82a9054e190c062830325c62a920eec23308ee1aac027828903ba34c46ae829317020c0e13a8d8083bb04f42a680e5090617945df8d491a8611846934097809e11dc1c98547071a018402f805d2b560774153807b10a9013e046823308ee025c35580611aba0e4c1c6805d054e0a2403d804f0bce2c6c1498d30809f01e403d86ab072601841c6805d054e017c14480010d960e1c1c884d1009e197c2fb833b09a60c0c1b64097811a08cc14484770d56025c12180431aba013c3658393071a1d84153879501e51d8602186cb0a9a039424184170b3a1952027c393071a0aa46bf8761009d1e5632f859d24e5179e2f382750fce365204bc0430a9a151c1c683910a963dec916808f021206b4a93843709060b34072809710e510de2a59268809f1e5402787d1171630c421b8275091234d23e8c54d0a8e152c1498d36809f179c6c7804f1a651d8607287610f2b19cc3378d8c8ec3153424185e517a22e2c14a8d9b1b1e118469746ab800215342a3854b24b911de1198289011a00043558d53000235fc3b08b1f04aa11dc3f4914b0fa200b468f44779af619cc23b8693276a361a355c0010d56480c6a982731a551aae6c0800104ea354a2f3cfe31b19179600085e510be355a2f2c27504e634b22cbc2890d961b1c2ec8638851300041c98387050e480c73c4233811a35fc144800104663e246b985cd0b2e363c6d185e68b2f35cc0008f890d961b1c2cb8d21084a1aac135863d297252bc22d82911b22489c3ca865d23d21792355c42500023e2401d86cb0d8e4f743e8845b0e9e0c7431b865d0522175c8f48d910bcb1aac44b45978bca00041c9854d070e1b1c3fa4233851200041c9854d070e1b1c6b88597046617943fac4812665179607295b8846710742f282330a8e0e3443d8d4a8bcb200c2f2841d0ce600043fa8d290002151c1c68d3f10f703949f948038bca1074339888c846700046ac82331a5d165e6b8808d0b2e107433986cb10064674419c2a501e9200e6768d83091211ec69880dd027a35022f3c833247d165e20e8673000209545b04289811a165c6bb8da31aee00046a88d7904ea35cc3398393070e0a245e34597811a21ec2a6847f00020e4c1c382891006165c2f385e91b46225c22e8bbf04ea356c9da8d4e912f364c9da8d5e900700041c98387051202346aa8d8b04ea11743388bd08b2f368c33785c50002165c7c4845d100618122cbc66f0b8a00ec13a859690f700046c68d571b3219cc2e6841d10f6179c2f49059276a3582446c5cd10f745ec419c8330fd10236046886d848a184242fc2771a5121565488b2f0b462d6a428c055232e566a424c2751ad102360468d889087210c3298645186d210e61686471a2111ee9428d3b183110de0008d5904ea366a046c08d1aba361c2f784370c2200046a986cb07260e1c2a386c7049e347c016805508f636042e38275040e1d3c32e822323e20a448fc8d8288f7173c37786390c6e0a1c23d858e886f357436586c71ad635ec308824f1a3e015421b85cf22fa18e46c1826b2b4910de0008d530d96360413a91a31add023600083930a9a0e1c2a3854b0be60234421832909f635ac6a98d7b1092399c21b847f051236046b8845d04ea2c82424c6c706b21bc2421c6c90be61a7a41bc65316b520ce89589c0902b040c92090dc8fb70d2c4444799897e146c26c475f84be0f541ca471d871e0e1417d46b984e64f22166c013015e0b32333c0130166298a330c6611d9e371c0b88ea68cc346046d6816f1b7518c630a89f7069a27d230ac34f06a22cea2f0c0130bb646622dac00f0ebd03ee30a80fb19c916c622d84a1092e03ec67645ab8b5616c4724845d1c6d16c62308463203916ae8348e4f08be408a2d1d2dd215a45b2218c3992af90fee19e944a84e303740a440138c26004c2d185b5214224b477c422187320d2c1f140cfa2060a5c8ad40218ae21cba009c0130442033c0108431019e008413885ab0442168c30483fb1a823d1c3ed43fb819e008413885b10d8e1c741fd45b1819e008413880130de222342c3856f207e18c424e86b9092a26b2067c221002615d42d880cf0a5e1784419857110f622322f0c0130dee)) (q (ReplayFast.packedGroup 6 0x9b2497c8ff056a24fa136c697073e0d0c51a826d1efd244e44e89571226266449c492d8bc224b4497934b2a9924be1e983cf07a224ba239c4c508e526a60f093ca925f4d2c2db85ad0d4226a4497862f20b219fc34b8924925f19fc49749a99286228c4b1891f13330e7c0dc856b04ba28d22f0c5e10d8e0e1c4ba85e10012151c4cf48dd933223e4479862911b9267e25b8640933326644e9862d135d2666317862b1351265613a8fa09303037415349719efa09cc718496b83ee07d49f04961830a36a20b4c169030e06440c98dac82d305a46f181851b6105a60b481831d6525764ae896102ee060c74f496192ba36c40b78dbe92bb061c0c8817b1b5125560c781771dc924360439546911b434411048378aca04dc41b4755852a1baa396c6c711190a6e14d890c82231d543968110925b233433f88f8925309dc1398f12911b0edc87a45e1875243d218bc2c5062d0b461ea825f055a0ecc1ca82cf05a20c0c2f0487b89324bea382c2291fd51a4e2ba869324f629c2349c49f094a29aa16fc13b06861a641e290ca85b74f340e740df802a002c349407380e6037c9ae8a4e81bf1c1465882db076e32d42a98073102e312c06f8c8b03ca06fc0858d6485b701cc0e140fd826e142c67b40738e0a32c406f8c8b12be01cc57080fd03ca293c05980b901560a3c5d6828105663012140c3d901ba075207ec07315c203f46028ca907b21c1465880df1916257c05d80dd194207542a884971692556c32182ad28460e1433381bb81fe070207ec0df19160acc05c8bac80e701cc0dd91a7075e312c1d98bad076e32d40dd80df19161c1465881e3077e328431e862f1d5a4e7416f82db1eda0a047894073a54a02ec65080df19162eb41cd81c10e0a32c42af81e3077e06e404f896112ba21ec3e987d50fbe42c43d290b50e1e07440e79369274a015c65a8ca9111a125c06487cb0d121b8413a826f27223e2438180eb09720d4407e8dc5083200bc039487b8e0a32c42a8855f01be322c0f1887a8fd342cc8b647e786a24e92382c7e70e0a037c3f491a72a760edc1d78a4f1916312c1a58cb50de20dac33f84d520111fa606f8c8b0e0a293c9528bad19421fa465a863d0c5e184c625836b0de20d2c80247e9a5ea0edc3f389d10fd21f9c2c4912125ea1b1c2f392348fd33a1c3f3c0df19161c143f38a4f254a2eb44af86f106a24e5489080ab0fd232b42b6858f096e039c64b851912522b840ef8f290c264682494c15b24cd1fa63f48ae105664af460247e7949e16442b7856d15c2059465681370fcd1c169528bad21424d74091852926be0edc04f8ca1196a32a42aa93690c5e114440d87a908d611b424984011eed1a4e2b7828f01b2075a06fcc43149e037c57083a9224e070404f810b125232c40f0934b194215443498c050792145c9d480cd19511a4e8cf833d0a2e15440f0855f12c225742bf87d30faa1f5c85890ab0f4a1cd40cb819b026604c49ea94011a7a1a443498ca901921f2c344864b005e1714382492981be2b8449483cd0dda32d49a592a525aa32845d69369102642ac9889257195924a606f8ae1075224a46218a4f03c232c496a92cb0b26301432d856d195232b40b28653026e3c3a494c0df15c20ea49658ca90b463012483c50b0afd22de1d1862f0119225e1d481c3116e070206fc95f075246ec0e0812b07a6236c654856f1962225c3e990ab25ba301406f9223214215c40b38067195a2306a6c82aa912f310c52783d30752257c46d85570ae232b444b8ca90a164d2c460857c91b7076ca3c84769183125c65048b7ab521b2493f48978aa24d2c650488d8c4a32c42a88ca90ab6125c2c087d50f4a42d4344809f2a32448465a45e184be1782444c25f2266178615390ed0bc20a1a43dc581092e32a239bc19b0e6e0f8a42fd2dd195121562b791c70026076241bc1df077e200ea4d81ce8feb15b42c847e9826e071c0b684e302ca1f9e27186a30a221a5478447db83be22223e8d0b122d91e561e093f88ec319fc1a695828ebb12dc2ca4709864a507a13ec27d05060e52037c053031e01ba365c27701491b2604a804500251aae0ed838103851aa62b783b70382070c9ca91c703b20254009468583be1f6a30dc56d24a10bde25a85928503011c14082f7270d179e30d85e581321162009c01321710bae00982ea8b73004ca1b4597802655aa2a6c0132891140e009953e8a03004ca9744f7802650fa0acc01302b10a3e009828e81bf004c06f44af802612ba241c013286911de0099408886f004c8cc415b8026056a1c8c0130d090dce00991368607004c997426180260982171c0130b71009e0098026851341142448e8084673cfc35e8f408433010410c42138aa615749fc857f06e63e9a046c5530aba1c22004c38d1b12002404641dd868a52fa09fc05f01fe495c0b3408d870e04fa027c5f5048e5192004c08d1afe00240468d890002013c109806b04aa08cc1448d6b0d96151c1c686550cb617dc757813d03b90a261c9838d05522cbc14488371ac50a2600080550fa20a546ac918f1cdd08ce6b5842d1af9084e6c48009042608cc02782e30d92151c2a58d1f1b0e0a2488292491ad646a2144c2891a8235741c98547071a152c1548d83052a2c6c18186a30722281c0d081ad09f50e466a08547071a14646be858d09ee) (q (ReplayFast.packedGroup 6 0x4c442888f988083095c0208252926b3f0c36c8fc492670b3c80045af8b5e18ea497c0c501e924960568275278d247e31794c29013154c33f8809223d24661a7867f253221da489c3b70dc124361ad86a2920b003c0058166911301048f742d187aa4e6c12f82a7045e22241684901906e4e92444c3d504be0a9c6b39132876b0f5412f82a7045e1b1c1da888929b60c0a444c3b50d8e0f5412f8ff1111123b675981711bc523a62b195708d0b4f04986427d800209f22d8c3990d0903ee2d880fa91c715749a74039807210320f9c41d03e5234e1a094f28c37146c30d46a98e5a1aa2431c3cf10c50e261d8838891a315acab944838716120a2f3c4750bcd08662ea8218919b0d0ca6948c9a8f250b20e6c3d503991c462b3871091530e7c96748a783c6229a447c1f72a4921de1cf950e90730f14a3044838726120a41bd44b0f111fb699d87d28fa3130426d446f88de15fa32fc7d10fa509b61368e9905263f22281c51701190ffe363950a802300441fec1f903ea0bee1d983fc802300444544207911e4e92008c023041e0044103802311a607dc0fa82fb11a214f443b81e303be23b441c8087219a095446682c507fe54cc8a380c5263a23a21ffc5ad0b4a1fb217dc2fb0a7a21da17dc02311a6077c41c835d1219004610385a503ee07e400894f71e2e243417d841922fa3cb414a88c90a7a0aa41ea88368023081c01188d303f20044468835507fe140c94b853d018a21dc47183bf274a15a4a1c4503802223441aa88cd0046234c1ff820711920ef41f18789216242ac45588e926a621dc14cd40327a9004614c8023060e0dac00888c9060e16cc2d681f70b6e1a8434b8f21052a197c7b84011860e16b400881f9003216dc00f88370d421a5c1ec8d4d0a050a6601188d306ba0d8c46883ff119a008c46994d50f1242ac85882c50776081c48088c90d2e0a62480c1f70a7a2412103c33d040e243441c420786a2008c4694033806645e410348ff8f4a2d623b7c901122622d41c085b30b4a4bfca9d863b0ede23fc1ea820e92270e0448085b30b4a4bfca9d820f118618ec1ea88ff0edd23ce78f88f29187230c15c88a8920b20fc43b476f8b5a16943b74901a5fe008a47fd48921420daa47cc33f058a546a479ce5f052a398a46bc2f506d522ce99f87888e0b0d5438248b183ee07e41079501055122b6378940a9147077ca1d488f8f1242c4855883e9107154c0f1839d069a252488f487fa25255da43ed2c10b1d21ce4948e2704ee09d470f485b8aa65172425d52b0f11211628b937e907f4f54a5a8d3c906f20e446893cb10ed20d609784e881e3124c078482fa16a42fa3bbc55f0a2e1b462a9857e8bc3144441b453d83ee07e41ec898087ff0e641cd88cc86c31574374431587823934a7542fbaa8e022c46b420f841e232448282b91231083e0fd88d3056e23ca0fdc2b3056a25f2011c5b70bc20f3c2d686a1062a083c1e883d3077207dc00c802303f60d7c1b0816110e615ac45688350d2e04d47708293052a4dda0fdc1f50bc20e0410781fb05f50c5610785e1079e0e040fd81f511660d7c17dc12d05f5083e2f083cf041e0ffc459420f8bc20f3c1e883ff1202234418a853d0d9a083c2d685a50b6e1a3436883e50edf53dcaa3808b0c111b461d181f703ea3f344ca829516861b421ffc53d0d9a083c2f083d1079e16cc2d685a50b6e195c350868d0b661694366863907fe232448c862b1cd50ffe0fb869707fd1d562a99568862b14f410785e107a20f3c1e983b910ee21fc441887d058a09741d188f9105e0d043aa869706291d5640986d72696223a29ec20f0bc20f441e783d307721ddc43b88a310fe220c43e825d058a0e7c43988f9105e0d0434b83150ede525a18ad0ab0eea1df418a853d0ea91dde10785e107a22114464891f0eee23e44564777879e0f4448088ff058a0ee441f81350682212c3bb92ee90970f3c1e8890106820b141cf8771292d21162f083cf1096216c45888450b462532422c023079e00641e981610b6e16b435083b91226211434b81351db1244e0dc82c52a2a545c41c48b191f2216c2f083cf116222ca47cc08712d522c62f083b9116206e4489485b8bc20ee42b5884b0e7a07441e885b30b5a07dc32f8f1e9097216c0dc85e107a20f3c1e983b91096249447c85b70b5a1a842d98019003e1bb495b865f01c624bc4a689510ca6033434a8e96925f06e4162951511c624b447449259286249437692b7126624d4496c653019a3c2a425c84b127207846218844909706e42f083cf0772212c49792b9125924be2f083cf07720f94486892d9166244e1629515115123e647c929b12c5212e0dc884b2536244a42dc56b0bc20f3c1dc882510b6249434b86eb0ca624ca42dc5e1079e0ee42d985a5125a24bc42d896313124d2c31d485b8eee20942b586970dd65184329885a925f17841e7892f104a15ac2f083b9258524be4b186ed257222ca496cc430eee20944259513267a2192489c8ed03c220e2425c95703c2212a136c297052a39da107c67d0bc20f3c1e983b9070216b42d281f703ea24b49cf826d119a21dc46888ed0d2e4cf441388a90ef21b74a3083e5041e20e2136c92d0b6e17841e785ad0d4219f499b83d3079e0f4433e939f12260f94136895f056a2402136c55d03ea1a5c49783431ada) (ReplayFast.packedGroup 6 0x162c32088a107821f1c44690a325ea21ac4be81df0442212c43e47c78c82256c3e388a110d6077c4c547c792b619049ae913b013e1f1c4ea48d98a1a275a3e3c4b107ea1ee44458879123e125444a47b98aaa12c41fa83f907ee06e42b587b90f8e20743d4936908ce236424a88e4931722844ea886b0ad60d444c5495b911a15bc2c7891b8c82246a495c50d0a32218248dc49307ee4af448d89b925ba194c2b392e09223214c866892a911b146c28289f5111a14a44ad81df15224af49528911056623aa58fc1b911bb15ac3dd488d8a0a2374597851b1522256c44683d7163d223653183c10d52184c4e489370aaa223488f489d860e2272597c5050a462a442b790c9163f1a8c7a489f50d2e254a548c9f51131270634b807291bb141432085290a36256c46e89c6931706e41fc83f70aaa150449046418c820efc4c592a5057223924adc9f510c1243e312867d122523762b288dd22c65592320c64112b61aa41ec83b913160adc487498b87ee12642b388fba62a441a320c641254a0ae447d464189620fd41fb86290aaa0e7411c881b0f521904232495b89620fd41fb888b0946256c4e088a492b722541db84b11116128c1fa86031002532c21787871055200628c90a110611e863d088008c83128c24c898a896312dc320895b07b612dc49f84b1113227d453185051062165485186f094c714444fa49c1873a15544e049f58782275a44ec6a31139275e1fc86952622158c95849c18c524c9411c49ad89324472444c8890f7e13a24adc95b0962270427b88a50dda26b24e0c4b112b60fd41fb89c1254a449c9a58879013e22442aa89d3a6d218bc4e8c81b0f5211b24e0c4f712b712c44438885896e19062b786408f5f0fd41fb88a51142155431486450ace11943d7848a89e3072424844b189e222142589355133913c625b84b1110a15ac1fb89c10c8a42f441388290f821c34248895b039224fc27889bfa6aa2682278c3f90d2a13c24adc4b1096e24fc4e08645217a0fdc2b588290e1a1244062888512b620ac3a183cd26aa26fa4e0c4b1110a4d544d549bf90ae4fec4d048858a4e1d7444284b1137e26cc851886a937f428c42e488589621bb425b893f10fa077c4b789b312fd21f643e8885138e26ce2b583f7262d21f643e89b4927b4c54a6548f5a62a42f243ec56b079a23d49fd44b190fa12c449e8885139126062b2956511eb144439f87c111b912c62b5887d127a221429381b9136a271c85e8825096222242aa89a0910b144444288f492fb04b44a04921873a4e9247ac1b907f20fdc2b285110f021efc46e487d924225f429388f50963030c89e85450962184c207941d226a21f247ac1b907f20fdc2b588f512da25fc4c0896e91eb06e489387e5254a027c47a812310ad23d61fa83f907ee15543dd87a3102611b49b4862911e926062aa8980935f310c42b49ad8a4e1d724cfc089036124be0dc83f907ee1eec3c08813104a51743569400924321bc4de899f0ada272429384b7011224bc1e6933910521c3441587430ad20fdc24881d30ca604bc49081b101ea266606b80db041d2656415933893030f345f3910692fb12dc1ed89778a4e476249ec56d133d1abe1ce945d0d5e4e92442c93d1109236e3c088da92c71a5449e84e692bf4d544b6493d8f82209c99c48dd87f204dc27448db8f7e2192461c57126010cd61a88197066a1b0245ac51714ad22c633e86c4912f53143459424911f0f5411482a9040e0e3c19e93fe853342c4855829891130fdc1fc8780910b14cc29888658d2a139a42ac653223921461d98d96909b0d1c1a48343146520561ce90e328b9027623b8e6501391c5638a89628edf044c23b472d8ade05640ec46c98aa64b6499e46a187820e74ac2855307c61ad435d92d12ab9199e2ae85808b7320542a745b78ca6450a2d9c9051ef516b62728ee28b4b4bfc9aa85bf26d5165e06e82aa876b1914648423f847e2222008c0110769153600886c881bf004406f453d80222152280c01111b513de008889688ef004433342cd80220b32009c01100250bae00882ea87fb00442dc43918022165a1b9c0110a990c0e008850085c7004427b415980220562147c011051d0a6e008847682b700440ad421780220e42107c01106e507e6008830283ef004417140278022009a0fac1e12b0d008e13e8216803f154c289855b093624f2008c011004607e40fa82fb0a7a083a00cc61306d50046011872d0de216942d983fd0e5a18e443280230ede16b40fb80190b6e07d400f801129ee0954043884d0caa1a842c9856d0d3e184c1b5888f07020f54a9d80e311ba0a6a350c0eb0d41213642688848d430ff40e183811161004643285ad0b4a18240458419002107ee05d84b301ed00462d285b307fa1cb431c80230b5a07dc2db81f5002207ec10788b107020f54a9d86a111ba41647cf8fc71c3217bc428476f804616cc2d283fd0e5a18e437881f51ede3c5413a80108e5b1dbc396489d8d323d22432c1f903ea008c45a82fb1185008e1fe8022909b257c44e8885109a077c432429b83ee41e484c8e951f8e122414d496b83be45ba4b1c9b31c41257e4269566910b221442689768e2b38944d9871492af0d3c33f900292a31a5c7a4494d8d2a3d224a4d2d1267113f625f851b09f9250e02584e0927f14848f249398d2a)))) (q (q (ReplayFast.packedGroup 6 0xd6479148e591ca3cfc26983f51e61242e31788ee91cb15c41dc88e50a0225e2472c3db07724bd4379890b11ca219a485c51f1ec123961ed816d28364d4c4e2836a91bf15c490f83d322424bd42a681d891bb12fc345812d11b7147426e48d98156056a465c553254a06fc04f8880918f0fe41fb81b90abe07842de48bb869624ea457c3f70ab6122a450c5710a0104762618155023913a62af855309d1225624f857c90a70d3449d47c787ea0fdc4e8951885d7214c17583b91886048c851913b21424d741c18381016602ac44c87c710fe26c42a889ce90ff0ee42a9855513491f1e04f83b907ea0fe41fb87c7139e269444f88ef0372159431787bb0f4611b23e3c09f07f20fdc2ac889503721f1c27487bb0f4621fa3e3c5591306078c3e389651142053445781ae829b050c0a68476915f021c46348a1867a0de244ac89511492266a2087d9051e075244ac09f016602ac05c8881051e0a0444a896d11be0acc485489587ea222c46588e50f96367496e488b87ea0fdc4e9488187ea0fdc43cc87913a6224243fc3f507ee2354440896c90a74d7c175480d83860e043ec81d50d56051c406828e8fb3036406a80268f8f0fe448f44b1a8a60752175c2eb0772219c258855310de15449aa88568f8b1ce41eb81d503b6054c2a28477013a219239cc0d92305190606c829a89d30fe41fb81b903c616f21bcc3f907ee15fc1bc87d306ea1eea175c4e9027204dc429855905d627d40978887128e0f5c0ea873913064a9406c80d50f722354107896d0c824e1239cc3b725ea1ce414d47bf8aa621fc88f47a787320d2c1bcc3f907ee11bc1bc85bc85d70ea40e081370ab20fd41fb934b05d622442a89127013e1d163d387450af90bae09782eb24451d163ec846685d70bac39cc05d07ea1ce40bb85788e730fd46f584d31bed15e679884d31e7d13a6429874507f2156427487c10fae1efc85a87a50e7207942bc87c512be154425847c5a6960fe42ac84e90f82209c3e3889122424bd4055820f01b2460c3e247c7a242027c97a83b707f2156427487bf0f4a0fd41fb855108da189437091ad09aa35d43e3457987ea0fdc2bc88a5110e154c9a592a5224e224443c809f110318bc23645798ab215e44c186130aa64a94493857d11aa0e8424993690daa25b4312953b01761ee41c0932b03b515e62ac88810af215f2440c5510aa61e7a2bcc57909611f16963894a8e73214c1fc855909d21f043eb857f0aa2154c440873913624d2c4c147398ab20fe427487c10fae15fc2a885830f8a1ce4445889512fd222634a8888912b127c4b7488b8c264bd408581971116127c9a5899c91170d3c4a0488190a615641fc84e90f821f5c9fa857e8e8b0fe42ac84e90f8a1d140f094c690cb083c0df48538772158c1fc89b710a6209c3e0886490a71a541dc90ff139520362a2809c8f7303644be450187520f4c28047a78772227c24b88948c8325bc24b91a712d912c63d3837913ad10be4af8982877310bc25883f507721ee4320898f1886184c430892b126e0d3c40689c90cfe4b344a983cf11760d6488d480da24e1bb44c48e872406409a320c3b90c821ee42588c430c262034429850d07f21a5446c84e7079a1ef44188881100a0d3c7464853827a222ca278852901b449c25883f5101a1bb44c48e872406409c79d887d8a1a04f2406c997114a0f3446c464189ee0ee6217864109620fe44b489730a1a158c34a84e70f7a201440688870c26249c43e83b9078e1aa44a3898325da19fc4278889869e1b0243ec641085e25cc25888d912d12036217864112e6158c1fc84b112d214344b14801904e50023dcc42f0ac615ac27b88988f5f12d48d247a787f20fdc2b188da8f430fe41fb88dc8f3f4d2c4d8442f8a361e8427b856d0b1e244496a8493224e027c21792a50f3e1ebc44a479f93661ee44de442f8ada10bc99a89aa8f0f1a3c27e442f8ada163c893842f09621e7c4c283f5135e180c28c87868f3f15b443e858e8f0f3cd491c8f58885f15b425883f51112163c24987a109ee244409e879f136226ac3018613188624c442b834f0cfe1464362842f0f0e20323cfd127013e0ea427b849307ea0fe41fb895b0aaa119c3d1879f163e22823cfc3f707ea155423387a90f4e1e7c258813d07f222bc9f68603085e15ac400495b89ee275445289b313791e862b6858f0926222432084b107ea25a44b692a511aa25fc4b7862d1236260c890809f0c06191423487a10ce9246e1fa83f70aaa4c949b449118dda1642444c56d266921f625880090ada449c23891508f8f0fe444446418c821f1c4c5895b12211f1e9af89111316246c531898b12221f1c43e89b4931724444c586cd078223641ed86f1132526e69af89a090fb21f492b4967a34e02ec4b34993a56e271a4c5c98b26aa27524c5c6411355260625a925692fb035410791a6922312c43208985122204f42b7897c922312c43208985122225f699a850513ea146c4c74911896215bc2b6888b131e2604455891089fb15b427e495b8f8e267249ec9970f8e26f248fc13b282a458c274491b90ba1f1e24e87c6911b4354412487d8c82124c25a89ab0f8e2672425c0090a9d1f1e2b383f71279190632084b107821f1c4c988d924ae271a3e3c91b0c82228442586410f8e1f3c4a090a3256e21ac2d889c69097) (ReplayFast.packedGroup 6 0x1d561dc826f0b7a273c1db808d0a0a4284433851107fa270a3a2c26f07720234282868f0d2e39740ae89588b7b09bc1dc808d0d9a1bcc62188670a22270c45f83b90d9a1bcc1d48541877209bc30981c3127602ec43f930f03721e82258c0c101620b3414784b089d313a40bd817f1b9113a676881911b790fe61dc826f136602ec4d243f7861a182a1bec47722410c362e885cf122509be137808d0a0a1574186837d0a26145c4cb886f02464e4c4d885511886260c8f089e5097e0fe41fb8613227625148e591df069a478c45281b903c615049d2437da146023428b826f061a14141be883107fb0b5c97a437d811a145c435885d217a191424f88290e1a22ba186c30d0a2e14248518860861b14244e4426f811a09bc1864379a1424d741c18381016602ac44c430d8a120c321bad1a701760304089880c861b145c430837d137109be137855d0aa60fe41fb90a122764d748f08381072e027c33e92090da6204c3dd81b901762202175c33f10290b9e03c81b084df023428b826e85af15c425f812b05464e640ad88c2854715c41fe426f811a09bc42b82a3254a20ec317891a854709bc2de885684df030ca9d934b10760e041cb83af109e211c173857b04de20c42b8947912fa076a137c3c10aba154c1fc83f703721eec3c4881312421d5436a82d704de0a8a173d34b109e15742a983f907ee0b9c41881b903c61eec86142e7a696213c1e0953b07020fdc2b8802103b6210442e80c510a90236175830d05ce0de4046837509d21d1491e883a8e8b0dd48d384e910ae15749c285bd892e2172274d1a70aa615741fc83f70b7a1d140dc84e90f76204c850839707660ea436a88d50c5e25b23a2d1a7119516f6920920886eb0dd43a2804d0236048c2de474593ca046c09585bd909e13a441885798ae21f641fec1d711b21aaa1bac5530aba0fe41fb934b06ea06e43dd8813135e4da42bc89e507f915e626b91e107fb4a9441d408d86f20ff4046442f897e236a1fec553118e0dd62a983f507ee4d2c1fe9213013e02e4059837487fb4d2c2a983f507ee449c04f804501720dd605583fd10f102362a988c706f202340f28613110e249c9a986c9128d02362a988c706f215741fc83f70b7a0dd40469585110e15c4217896d01761ee4355442f8c5e4a9446a43798aba0de421789a088cf24242bf442f90a64a949c288ea86fb154c89d935d013e222c47543798aa64d7c430934b2a7625cc1d781e50f4e24da173c2eb061a0de44e487c710c226fc2ae885325ea042c09682e7126d0de63e3830d06f210bc1be4465aaf642f2217c8df085e0fd42bc87e4885f15741fa83f907ee448404f842f037207849a588570aa21eec3d1886b094a119a217d121013e15741fa83f7269622442a8874486fb0de445088a50f3e1f1c437830d0aa2231a1bcc7c7061a15741be898310de079421789b10aa20de2217c1e507821574217810b025a046c0958945073208841a587890f1a1e3c87790b10e6a1eac0cb8583025e11949ea84891379119645285710fb2075a217d393127a27521bec7c7061a4bd41be9355078215741fa83f907ee10bc45d85510afa1f4c3ea87bb0f4a1194312891309ae13546ba48bb90ae07942c187df09be1c3c1108930885f0f04085855d085e215c0f284df12620d2c1cc822121de1e243c690b121561cd4aae81970d1e04bc4ce848909364f544c288910a3a3972217c551092e21742ae81e506f30d441bc437d8f8e4bd4085830d0aba213c217896d06fa137c49382e7869e0b9a1bec49712dd0b9e2a883f507f20fdc2be87d30faa1eec3b887a506ea0df4232890f05cd10be22d842e8f8f1f1c09192f50fca260a3e3c3db05d61f1c45d812325ea0ee428f94748f8f0c3417581e30f8e22ee85189c890a7125c4da47c788da428c452446da4ea4822186c2eb0772270c186846d10ce214c4bc83b92146273c9af89a510fe4d741dc809f0172242c3e3485387720bac4e1830d077224ac236c3b910a6273c45d8979254a23bc23688bf9142227a236c3b907ea0fe41fb81b90ad64d2c4d2887f0c5e1eec3d1846d013e449a45dc3b903be227c2b8872f122a0acc95288ee90a70ee497a9121272a214c4bc81df113e02ac2b8815b03ae046c3ec48538772237c44f934b134a272c4d989b690031a5c246c8390ef22002186c3b913862374186885310ce0d441a4834f12f212344ac485391ba0ee462184df10a625e2186c3b9139e0ee44e188dd061a310c433834912b20d3c246d0a712750c361dc89c311ba25e4186889f0ae21234309893a891b0ee41a5833f10ce43244ac430d8772270c46e83f907ee06e42b5830d018a4f54246873c861b15ac0dc83b9138623741fc83f7061a190c69e8825091b1e0445d887e861b0ee44e188dd061a204c4db839d0772168c48a848d134a21fc9b486d511de1894428448d877222fc9af848d10ce0d144ac48bb87724d7c05d8867102e22ea186c33d077242c41868959136e45b4a25891491bb0ee4472889f123e25e446e89cf12421e2485583b9139642f44db48dd8772247c4bc88e5113e15ac26f868b92760e6487789cb0c8a26da26fc4bf11ba1a2ca62812d102e480c26f491f8772247c495cc4310cd247e3f283b911ca227c2b5810b025a24ecad38959123e134c7948359117d247e1dc83f5117e)) (q (ReplayFast.packedGroup 6 0x15742c087df0e1e088426f8ab287170cd4440855d181615442c087d5216a0e2c60a884f16fe305485f899717d10e2e19a8a2112f22adc1e688810aba302c2a885810fa642c40e7813102661f5c39a87d527ee450c2f5873b1206138c28b869109be2fa41a78c0d00571e940dc855108a203243258781097a1dfc04687c9021a10140cd802b0f950cd62a08979110216dc19a871d0716551238ec38b0aa2145c26f843115990e2e28b829911e10cd62db897911021574aad85810ca61f4c19a82990aba16043ef870f11b50cd644085b70a8225e41de855d0b021f7c387822105661f5c38587350fa642ac31f82990aea2abc54d8ad30a2e4cf4105807305f6221c165835507161c7433e810b066916de4bc88810b6e154457385a3198516de44085b70aba16044cec2990fa516de44089790aba16043e990ab25ba2ba20abc15708ed15062db8979110215044ce85511343168c535499d910216dc4bc8541114e03344c1454193ce15442a089e8931f263c58c471b94aa45bc64140a18e3602824cbc0b9102d250e05a828b229a250a29dc84f26d218bc29d92a693270acc50c49918736262a4c7c39d1317145c1a89580930b0e6c1e09416930718fc53c497f873653524bec11d18a525e64b48881119715d4379811d119516de52b8a2114aa22042a883cb0b6d25d62b8812901b2035414d8865070202cc4b7c15b03b1220644081e303ca25bc4ee8973a54a0acc4ed496f8aea4d4c4b4811d109a0dac3798ff312db15c425f812927320364073886492d315d44b48578825315c415180b30d5504762b8811d025202cc05587d902b6075a094c571023a04a4445c7d90d5522064409353111607845748ab715ce156c28b855112cb0f2c32987210dd1222e52a8a2114ae21ec4f14129875e04a40de48818aea25940f0888119062b9c28b8969066215e4aa0488192ca15742a8887f0aba222c44045798ae21b1c9b59121272a179c2dc857892d31bcc1db9395237615e24b2c55d14aa28845218a570ca64cf422892e092c7145c198495f8c8e33424adcc85116a4dfa4acc21b0096011c45c4953861a18224a5ce7d052a39c24a3d33d149125161d38f2685e30bc414349418c8a289a49ec5cf29ad24ee1b683e8926f16848864933a6fe2ffa498c81109ae1b82497c66520d5055e0ab893291ab095c46a825092571a5c622492780e628fc0fa8ad2923f47746d58dc7031a372a242c54509090c162ce830492372454837866920e92456332866f20e1243e951828a921746e427f49098aa6154453948ef951618fc54d48eb851a176c14348e58aa6154461548dd894a18fa399c57f0e661f4a46dc6a1161912c62ae84b091b31574a9e44fb829615c427d48d58baa1822465d35306d6213479748c780862042461c043009a06c245fd0b1073a10ba45dc3bf29c122be1b5884d1e511cee2af873a914b026c22c484d915e213445248af909a0d441a68a30914b290c1a78c40913f0f043e994430fbd22664f2931923c122461e0822091031ba44408653267a2fe2445c3cb2a6d220699e8c84829f053c44048878dee4cda440c145004d21fe28b872090f70f24066868a90f30a1c14585cf254116be34b91b126790bb68ac958885a70bb416989130b4216ba134c01d020209a218dd3870636244a354c3d70d5121be1ec86a8820b041415343b989820ee2435c3d526e9219e34b8cac90c31bbc897485d8d2e2d12198c55d0661216e2a88d0890af519c41348558c8a3332429c5290b1d1c1e3838c36817f0ecc05f484f8aa616048949368908f1a5c5d447dd8d2e1f72420c697193920ee314862b179920c61fc8b22902b532c583480d8212009a383d2dd1a21023604687068df7023437d459b811a166a3e4c08d0f911bf604686fc8dff023437f48018c061b0a38ac7151c491f3e79d87c78b1a3cd216bc2d719551e9e3218ebe8f430e84ad9479f85ae32ba3aac34528411d161d483d112e91d0651485a314e91cb628b81f48daf0f5c3968095238d1b4697a854d22411ab695686888d17194c24b92de82cf15a432480cd22da1d0443d4105820a059a2dec35108dd059e03381668a83125c329955a89d31994aad44db893e1914aad44b18b021f7c38794fc8923127cad6442f8f121f4c40983e30da21aec42d43f985960d549ff43f5a9fe1e221dcc11b29610b5e35189508563120c15841db8fb2076a137c0c50921057635686d2811b09bc1dc808d0a0a16f41fa889f05ae0edc3e790a11276219c1a785111386237c4618fe702ba0daa16bc26f0772273c1fa889f011a141416b89c30d2a14442b188672142310c091838307020ecc1d7935d12f25104477893b269a12c433f8825134a42d436b42d784de0ee41fa889f0b7a023428285710e8a14044bc846d10ce14641a8899108da15c428084bf0c260b5c9a9842f09b60dac8e5900a87eb09bc1dc808d0ad60fd443383f9139e310c4bc892f26be21fa1fcc26f07720fe21fac56b0b7a09bc1dc84e912f2077c1a883f5139e1f3c34543f584de0ee4274897903be023428c89910ad616f41fa892f10fe103c79d44e9877209bc1d484e90a82273a274c3b904de0ea40468519132214444e185bd0f9e24ec89091bb08ee200403e895902be13a22dec3b904de16f44e78755113e0fe689089cb07f226da3c6c1df29f9) (q (ReplayFast.packedGroup 6 0x1e749b4881321564b74373869715b51e762a88aa91d1e2a8424b83308f03006c0f092a5018e4d4c3ce83230f022c323cec8f726a62a543c092dd1e663a3a3c0c5510ab61dde24b89648dc7157439086e2862f04bc18b408d811a1e72325c08104a9166e1d480b905f654c490944bd87964a6a1fec07b04a90bfe9bf90bf15b22b3409682fe85331e6c2cd40fb9606127c57e401b8cb6006c06380fb144a308c614849f2b121f4c85590bd267a2aec9a98bfc81f70a642a984bd25ba168c41587ab01f6160c28b8a7311be279a07dc553093e03ec58183fd1a1d12f65358d01107a191c28b882b1eba1eac28e80fb2b110a661e582990ca6450c2db869285330f2c5358d010c8e16da015c5171d0e3d8200dc2990eee006c24b802b144e12f46194299818e1ddc00d802b1142125c14c8b0d117e22da14cc3cb092e154414c864b14f50a669b4829910251dde00d802b018e125c3bb92a517b51dde95284970aa222845548a130ca2145c3ea81cf216a429c44b453b8aa214ea191c51713e1006e063802b00360c8c1d487770aea26ea3bbcac3158a2af424892a515390c8e01580c70aea216400d8551064618fc3274323864600ac3bb477fa54a276a3bbc5750dde14747b0464f8a2e27ba00dc01b0abe00ac3278517145e184c3bf464f8036193c3bb477f945a1e8450e4777838e15443bb8933214a1e02327c0c700560f3c2ba8860803700ac00d80c6839f2e9c0fa8a128037157c2a885810fa642c41e481cf025e45b43ea90b52156071c31f94010d1e1dfc68b93cb223e145c327801b18e522fe28b89e8916b2504516489da5ba2c2a44bd0bf172d1f2e309836c86471f2c01583228f671ecc14b82951ce522067a982951e39217e50c9369150d213e314862d14351f9e314862d15611f2e2ba84b91ead1ed68e0917c8d23145c4ee402b80561a4425284970aa21a4c6188b0b0a2e12a2348c4a5092e1544349851726a64dfc654464f90be1e02015c0c70f961dfc3da85170b061f5c39a87d3215642c43ea865b0aa2138c2ba8f45109e0f3c8538409067a1f9c561891718622fd42af94c727aa193ca00805702621a4401547e78a2e160c3e990ab0fcd213e85587810fcf4b7414c8b0a8f6b145c32d85510aea3d143da83cf08120d6431f864516611f2e46f80c68eff15443bb877f13061f4c357c55b0d5d1f263228abc8f6b18fc32289328f673eec1498e8a8f032b0c0fa8c048eff42ac3bb92dd13051dde4ee8a27214a28b238ec39b073a2f4a384c04d12611a2e1e5868a8b5f0f1c2d743fd8a3a0ff22d9c1a10b651c161d888968047176c01146af8aa225ea18dc671122905a60b4891e808f011c18d44918ab61242340c4e3113919460f087768b930794448450384861c22202c3d50e0900e62e4803885e3495412f83a705e10b6e1a690fa833b0efc16d413f833a04fa07ec1e101f90cd633795b4818f101419a80c70d5e140c0f28a6b09362982281c6af0ca229ac2028c23077a140c57e855f0c9a340c26f8c670cbf088414c87888ca3101435780c7066a126c60b83bd14c2156c3268ce712d2168c57944a98abe26742bf40c7880a25d435780c703ca078c4f340c7818e1abc4ba84050952308c5358afd1a060ef42af864d8aa6197a254c0c70d5e25d4202855b09520efc326865111ca197c6154651877e45b4858878904420acc3f3839d18de265c5e9464d877e156c5128a73117e45b2254c9e71576551458283bd0cbd080e2ad849f0d262c0c687851706a20efc086c5530e39031e35789750efe2bf42af840518460ef44cd8a6b08320cd41a882b709be319c1cc822105b643bc3c4878b095204cc09886510c9a42c485587710f6a1ecc0e8955d018e1a4437f86fd021a080c34082e88eff0cd435784050efe1e041df849f185245b4858878909be088463647818d5e168c512477f866a127c357897516051c761ce846e8d5f10144ba8335092e1abc0f281e313d11abe19a84a5092e30c43578405066a25d41e0871c8e670e6c2de471d8aa2129424b8b0b0c97145c32546af8d260cd232fc39d0b7b145c2de450392d2232a202c335080a1b14357833526a6140c24b8ccb190604743648c508a07334c64286c912f912f61d1862f0a0510163578335097a101438e8c0b15ce332c661865f0eed1c7624b8cd315d21ddc3ea90b5217e4da46298997176912f619a84050d5e550425e8c0b1986156c28b8732897b125c25e46af866a25a435786c5880a0784573849715d11abe4b486af19862b9c2d18c0a8d5f0cd424b8969080a2ba460683cd0aa222d4325c5b7052e4ea22dbc51722b5085e1d882170db912f69a9895a896312c4664849719a112c624f84a51985101652a838b892e295a19ac881066a0e2c202897911ca12c425e83bf0abe16043ef870f044216dc3508bf68b6f157c2c087df0e1e0efc4cb86a113222e322a0c6292a3112f64728abb158a0f042ae8581109e1f543ef8a9d216a1c3c05c9519044218945599457151512c651789dd0aba23642c087d50fbe42d438786ae880b0e2c19a8881096210142a884df0a2e10c45f6440589620e2c20283bf0abe0cd444085750b02556c3eb87df0e161c3c11084df0a2e0d44443867d0d8a19a45fa44b187160cd44408a250aa212c426f8a1c880b0e2c19a897911022aec4ee85510782) (ReplayFast.packedGroup 6 0x65e1cd8399172903ee00d8021038a02840cb8351039e4bfc07d839b0732137c5ca40fb840607941f1898b0f1242c407d81e50abe45bc430428d916653520e7c0a1038a065c0e7420387760efc56c41cf83ca15741e0864d19464f2c58241978aea006c465819725fe0edc36381c503ca02841e086f7266e4dac2eb863b04ce073c101839b06a2262c38c880301f5080e0f28bd117962e5428b849f0861065e0e280a10aba0f040cb871d051a0794101864d1a050a3638d81c4832f232c2ba86f900360f5412f83b30172136c3338197051a0004a23861921ae19ec889950506560c849de86b29007055c3c4471b878207944c541c59196028400d81c503c2200a1a4c61318a1071600d8021119602841a48ae70abe071438d84b12b1107164658517003612c40e243499196028400d834910070084573434981720ecc46580a10a2e157c4438c83026a0f141a492eb1005221e465801b25fe0b44aa080c52aa11fe61a28c448e371f4c858871b22de1fe415c8ca090f744a4197486180e6127c64d485991ee2a4a0e2c1c50b0520be41787d4908b211456c47f9954e45bc5d242ff8cfa0bfa399c62d19bd028605085710e5e006a2dec55d078216f2198c08b01ed028605083311196278c39989ef25fe1e8e15c89da8e67278c4f8873313b60ae44f7473393c615742a8826b13de12942a0881d0f562272364c4a50aba154432286890f461e9485587d50ff243fc2be86b10ce90cc636481e301421ccc1988a5d25fe4484506809f0c5a21ec52b43318e66448404f92ff00360284349885910c218b443d83311229218697f801b122a23dc5014859a5fe157c50c8a1308a223d2399c6c903c602844728a5d14be4a94506832f0e5b204c8558713a17a295a37dca1912fe01ca364c0a10d921f4c00d90ab280215440ab8947214a2702364c55f0aa21a4c2c046c582ae2942336caaf0c5e2c620e7c3d5233502860e780a103ca154413ec51727f9065e1d980b921da199c31b40a18fbe1c3c3ea90b50fa642ac0e78197014209f2333c3b304be02e4475427d8cce07941e0827d0442225a333c4970d9109f626f827c89b7097c17d427d878207942a8898f0a8221820e7c8cb0142065c0e7934115a9065e13e81e5032e02842a88667092e22fc9fe427d832e232c0e7c5510a2e15742bf86c50af9065e0cb827d0faa42d42a885410142006c0e792ff057207942a884db1551073e0e782b9156109f60cb81e50fbe1c3c050801b04fa261497f8aae84fb07942a881cf0aba0f0439981e50c9a2ac20e7c3d50766097c05c82fb21da0b4413e80d701b60b3ca038026832f1f5405088cb032e42d43d281cf15e24bfc8908aa315d2027c48b41cfa6d24a9455141978142232c577413381ae036c01340a18aa2157c0f0866d10b207842af87d3216245bc03984a50fae1c2c3ea90b50f4a232c2a887130b0a150415c88a7026604c40cb8baf119e145c1a8872d039e15440648689264600d437d80a08e5b189433788b11225065e3ea90b503c2157c3e990b122de01cc2a885410fbe1c3c3eb87350f4a006c2ba83b304be02e417d90ed0e5a22e40858197290e221a0cbc62503c20efc1108551094a229c2af90b122de145c49181e10aa215d462386892646032401a81968e5b07841df82210e5a43845a5471390b2232c0f0855f0fa642c48b780730aa24294642419786d621340cb819b026604c437d871300e2106425c8fda926708a492c929690b307842af893310b125a637b895ba6d616fc10b4933803607840e2c7d302af0f5485890ab29fe20fc1c28265045e083c0ab81c492630dc43188f2e9197006c2ba88db11962454472491fa67a2a3a48ad12107a2446c26f8914922f18b4344491586da011c481c3d1223622843c2807b01b60aac15395b111e3099c32a48e58aea1d1400d48db87a2236689792ff0ddd232e00d83d1114208bc0af80db054e0aac1c78267067622de34e86548b37097c2cd48a18752449c8dd847685e302e417848618aa22c644308ae28e5b1cb46264897a67a2b1a42cc5510cd91b262528b0a8d2327ec8548a3686474a6488f40c78cfe2d3200dc01b018e0c8c3488a2503c2228455d46918d22228406346918d220c8c36492ff14220ad453846c98d220c8c0638a730c2628dc3648a4711ee27ea348c32300360784581883d104a42d434892ff056a2a9a348cb03160a0cbc9528aa68c9f184c5664323818e2284063801b0646193c34889dd10b2448497f809f140e18b4513887ba17a3674344485986461a4400d89dd018e193c51792a5140e0cbc40990ab0f3b42f45134691818e006c191864f094a15742a881e10f3a448497f809f153a18b455e86890f4a1f54348857c8f3b031c191801b03c2193c5628629254a2a74197881b0f52449c04f879c8c9f28b40f088a115850c8e06383230c9e487c062855d0d16237c08e8a7914f6216451c464f8646193c15a92a513b621ec509464f864627bc43d8a788647031c45083230aba006c0f0855125fe193c252883d10561eac15a8e8f0af9193e00d81e10aa2193c24b8b0a8c9f193c2ae857d112e1f4a44ec57d254a3a3a44bd0ab11392186252896290b30e84a96479d8d122af23c0c49712c50cc647b89fc86471e0400d92a503c215443ce8ae306460cc43d0c49716191e760f083cb0aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x142c2028ca311a6184c63744058aa615749528405258e326c5d2849f0e99114e6848c9d254a0f1c67e8bcd220e440419744379a0e3284469861318d910162a98825105642d43d5832f0afa127c5e542ff82b2084c0f0805700362bfc17f83ed95b2234c32742ff960a2c0c2ba871d154e0cbc40990ab107a1d1455d42138036015c17f85531a12084c309845285ff015c00d82ff0a1607d43e987d5215642d496383ed080a01cc65184b11905101602b81f50fbe1c3c3e990ab0a1610dc41e85b7199630ac3ca85c90d1e2dac2028c6e8b6f015c0fa850b0faa42d421b84b10c26015c3df8c50886f33240ae8d0e87db006c02b82ff03ea1f4c85592c70faa42d42ba83ed00e6328c41e832f17fa4c0c5d243ed8426015c00d82ff03ea1f4c85583ed1a1e20f421b43ed8426015c00d82ff03ea1f5485a87d3215615d41f6883d065e1c740508b8287db15d43df8c6d06a61bbc1f642ff9a12341c67e8491254a2f32109c0570036084c2a995451a1e342409b944d0c8a340a109c05705fe142c07e81f516062c143ea90b504262b9c258c3c12a3219948ad421381fa015c0fa87d5216a142c10942ff8036015c57f83cd1a0e15d417f86ef198a16dc21f8647184912a61e2869922c9114e637815911a6328a068d2c70272034217fc15d1a11084e582869505fe084a21bc0a11855101e28b846686fb0994013432b81fa211214dc4770385056639c87c501aa0a6c432820f070602cc23b8159245509f63b2827883eb1564483419b95860ae454e4131859604b440b86a706aa1c1202bc05703ca154419592a500ae006c09881e50aa207d40f28551130a07944238fc10f2904c609880570036145c16583af03ca09f41be83d50f2e0f6c2ba896903ca15449fe87d5216a1e54347819b080a2c8c9b48b748337066c5c3437d970e0ae461b427d8aa20acc46e8bde83eb1e3c3d5827c8263015c0f28551003604c419581f50aa207942de839b25fe2e62098c05703ca154400d81310657142c34a879482630f042ae81e5026207d60f28551073216f2098c64d18f103ee1e781cd0811034634d934480af154400d855d00ae034407d84a50262142c2be87d321561eb438d92c7190904c66438ccd0fc24a944128bb70f4a42d431693690d124db466c40fb80e6335c469861318b1034602b855d0aa2006c0688739096203ec098850b0afa1f4c3ea90ab0f5a42d441e871b181a037414082d102a60df419541318d16028460740fb8e72157466b8cd10a161a8460980dd05020b440a98bbb08ee4e148908cde81a315742a880d1094a03ec28580fd0afa1f4c3d6871b15d103ee252855d0aa22bac0f083cd2b1e503431f873b22861a3c3e98c0f018a190c85894c7025e43dc5a840d195de03f466b40578aba154400d805703c203ec0688131094a4a940fa850b0afa1f4c3ea90ab0f5a1ef43d2883d0e364b1c5ff8ba7050218b40979127013e11ac34a870083eb006c07d805703c2034495283d3075215d40fa80dd05024b2c8cf87e527d6067c07a80670972165c1538621221201dc32a85f106431bbc48991ad09aa112a0fac131094a15742a8887f0cf504c62ae855100e604c428592c711a620ac3d5857d092e184c63940d18aba154400d81f5094a0344285857d0fa61f5c855870b107a4b1c55a83d1123e1f348548ac681a3006c2a881f5094a03420fac0731622142c4698613124d03ee02b81e100360c8407d419ba6d230e207dc8f70aba154407d84a50336142c2be87d30fae42ac38590a70ff1066e47b8a9681f723dc54d4057875215742a8801b00ae0c840cd84a5281a18fc3e987d721561eb439a80fb0a161c6c9638bff0502467c097833d21a61f9207dc55d281a1f543d287d3215612942a8863f075203ec1408437233e1c643f291270c5a067c04f80670d12165c3d38ca483370c842a88073078e101c190813180e615443c08d10814303743e240578aba006c05081f5281a1f4c3ea87d721621e9439a8203094a154431f83a90aba006c2ba84a9233e0cf446d805701a3258c56e4057894a154431f855d214a45bc9ea94c7129e2ea402b81310c5a56b4657912125ea027c085846b08d2145c229819b01a200bc37f8724895330048b78abe83eb154403983c703ea101e285869b27f107d62a88b11080e07d2050c55d00360284a0687d30fae42c4855870b11ee1ddc85384a9152e1fe63e68a8c8eef23dc25285510eee03f447747cd8d2a1f341a786692a691dde25285510c7e2afc8528c2c814315742a8801b014223dc203857f0fa642c4855877701fa2a6a3bbcb11095320fc11788a08143154400d84a90a1603f40508ac289532c4461b840709511c761e788d88e371144322848a8e332ea43f08bd4886f03741e983a704be49548db880f09be442c8848437047a4f9207dc0fb0fc230b2359d3eb01d91a2e666868b018a1f12350c5510eed19ee99e80fa89bf0374a508280886320ac24b92f08657334c9b48bb486431ce445042038d46253207ec3cd01f903ee60092dd1949028634a956e803703ec050832109be28dc00d802113ce080c4658a5529fa1e248558157267a291a190c0fb0142232c52a890914e60574101c0a1119603ec52a801b03c600844f3415d873a0f042ae95850d4210bc3c590ab216a0574aae41cf86961fe20e2c6452899) (ReplayFast.packedGroup 6 0x1c061d185551a71114e893809f0e3a18f430984530aaa1c04409881b21561ea4392873514fe4ce44f74735909e2d62392c9e9267229d2229c453150e213c82c86a311ee281238ec3a9224e4e7c37691ad1d0e165425b80eb2b3e04f20ddc87703751c661e6870488d7155442784a308d61ea440d87008e27124c25b86750c062982382cf3326211c062aa9369223e2822137c65311d2139c097853f04de499a37fd25715011a9ea3b9368808f4a9402344b188a219144d642138946180c33a40478b7a011c10992bd0d2228b2109c213257a0abe3488a2084274af415c8691140d011e023821283a7191c69c41bb8c2628da023c0470b7a1a442588a1913de28b452e862f073a15549b4881910361dcc3d48a7908a206ec249846b013e070c0df83af021628fc33f834d055d06ee3668a5d077e4da453c8569102642c40dc855523b214145019389023228fc33d876105b6293c34782c307aa08a419d812f03a6031407982a708ee0e140dd4047808e084e52a821314e1011e023832b950e0cac52f40478b7a1a442588a2d25ea448405586a7096e03ac0738a030c26083c023822b055609542f889528df71a3c92846a7a24202ac97a8a032712083a258c5bd039e12c4506862d14ae114424c864513c60f34883911d105203143fe89f70cea180c09e84b72a9112c63d182b90ad60f042588a128d231a444c98a5c8d230adc15a8a0c8c9f191c22884990c9d1a2e2b08451092a122a33dc3bf03720b1416d46498ae225ba2dec5bd0c7e236c5418a6f14ee114424c86488c9f033488e4649950628ac53b85670796192497086e88c7f18fc2de843f0dde29bc5418a77093211442de863f07a2446c50b862d25ea193c0108281014229f4351819f0d2a019c82c8597221201da327c6450ace27b497090bc8c7f285c5418621856a28aa2ded2a514b62a0c15c8a168b6f15549a345358d2a28a2229c695150104661d789c502320a6a1ffcf33264d0c3e1cd912285a351449a641cf839e0c3c16883ff11be056453e868114990ffe16889ed039e0c3c5378a8325fe29dc0b38a2b0c8a513450088f7122a2c3a082c10507fd0c3e1688a8314b6073c15c92ff142d0b460e782d1273e1bb418787e509aa4bf2187c4370dda0c3a21bc6ed25d10b460e792a505a2286421b8a2d0566297221bc2d114ba0f0443789ef086e42c485594c72622114a21bc7890df653f451f83f914050b4621b853505a2283229ac43705720adc5034437886e4af44f18a55079a15ac52b84b188a2126447d443790de4bd489080ab0572276c4f984370f1253f450482e307f2036c1158a0b05561a5c88591051e9110de85594cb142510162d18a56863b3d248738f5f0d623d9a187c65b07da3dca17fc7f31bd5073e0e782ff0ddd073e17f8a6f150a2a0c31481cf087e28ac323831c85ff073c17f92a50c7a10145088a710c560e8c15a8a2507a20c3c40988770d210c3e85590b114e20f4495e89e7086e0c3ca258a46880b073c952840510be204c85890ab09ee27bca63933908a75004097878714fd101617f92a50c7a13dc202845326d2204c85582b50f3a2772229c9db140e15aca9683a10c262822202c7e5021613dc1d486290aaa0f448cf833d080a4da440990b1215610dc4ec88f7215227849a389de886f20fc69e866b0cd23d447b184b710d9101627b89db13e60f4447b90a914164c7c504431d9ede0c747b943ed8c8e25021a4c45113590bfe9528a1b150e0bfc15a8a2e85ff0f4495e89f1140a538c8548a51292a29020e7c2ff039e297c952832b8572286a0e7c2ff039e296c52a92a5141a4da440990ab254a283438989e3257a0b4615a8a20839f0bfc0e792a504270ae450841cf873a0f0411c82b91026207c15b90ab0e1e532c1f1833d06560b440e780210425073e1e082b9073a08e440982b72156532c40f870f07c60cf416892a51416073c4ed42d186560b44a25877e86574a9450342ff94e2297454182ff00e62a1c1ce92a51432217ca2289ef05664af451642ff950e0e741e092a51432217c409881f0e1e0acc1f18a2d067a4af4a2589ee85a3289c95e80dd05a2285a109c2ff258e084c52642ff94fa4af45144213a57a287a0e7c555073a51142a0412dab222a1a068c699101100ae02b801b04260bfc01580d103ca331464188d325ea04b462840d180ae006c19580d11942320c309855d039e31141cc90ef0c8a326a068c50b0aba0f1c34d80d10a664fe2195cd07198a4bfc18bc2b9179900ae02b82ff005607940f0815915cd00ae17f82130aea1bdc01542ff8426015c00d82ff06560c5c1e9850b0756157402b801b086e0d2441387c107da14cc9be812f0c8207521f6c0570c260fb21a4c69506910fb6285855d0d2a0d2441587ab0afa127c64d88d318cd0d2696390ff19350c5e6838c9d19fa127c32287e1104e1de464e83c71082258c29a911d0c260314634831724450cae0ac82ff80ae006c17f834900ae0cac0f083ec8657142c2ae832b0a66513c0688ad886932bfc4d48c9c85ff084c17f80570692078442c434980ae0d2447b87e5224202ac107840510561d0c0128a92880b20f42028999045e2302202d44f15750d2658181e1289d0bfe02b801b11ee2d92109c0570036084c0f281e105fe331457381591906234c1a442ff80ae006c17f843708a6)) (q (ReplayFast.packedGroup 6 0x2eac46983cb17ba0d24062921e8563057c1d5822d07a60fa419e93430d8e237c97a91210a820b4c055839504fe1ffc48986230cfa2324107855701b201ec911806704aa17fc15a86bf180508b611682d7155908b61168bcf17120f243278bd6845b178431f815f07564d0c158829f04590ac65cd8b891756431434b88270ef220e2116c63f02be0eac9a183dd1a7a1a5c4138779107216f210bc50d09dd057e10b82c3076e54ec0af82b10e3a16fc64483b7287a1bdc34b86dd291a08b2158ca5b1912315c1a083b70dee0dac34b86dd0b4a08b6910900a82bf057c1ea912101560edca9d92f50dee4d5c36e85a51332083c3438683045e0ac20afc2c309be2ee2089c11302be047408c87390459044e0af83b1022650441d587590459044e0af83b102da0b0c0898c57087a0374010872f050209c466a8557025e051c0a08c89199e1a6c16682c5078e191437592b3104e53ec88b43b182be0ec425788df045912be0ac815e8763057c1d8848382b20daa21ec2c318221bdc37243b18586296c62b834f28a908b6351947d1e91085e0b693550225057e851815e83f3021c2a092f52242094412c876f045a0c3403380650c1206d421e80f482bf057c5568a1703f252ac1618bb929c62c920fcc1f91711057e24183b102be085c3918a988907057c10b83b10a82240c54c43b182be0b5e15a8ac082bf085c1d882d702be4d2c31f872327962d1a1d8c21702be0ec49e583dc87634d2c02342d782be085c1d88483289e245416b448387a228f4a4a8a4c8763057c31082b51806183c5f9429f8c8e53d20afc217079e0eac36388f726964bd4890863f01560ec48cf8483041e2664117815f039a0aac1c78267116e0a7a241d44f16e10ec610b88f70bc1085e1618a5b15da51ec24182c315da296c16583b1058612bc1ea8797289e335437b933712b6085c48e869d04620bd47f544af8586137a241c2c315da296c62b84830c1e3222241c2c3095e2bb437b893109be333c32290af1ee65134062910b221204bc94b84830d3a1a2a257caed14b6513c66a43bb8776077c3aa42c3895e0b0c9aa8d0a8ecb099c88a471d8762522a389c089096603ba247c49d091d1c4628688008bc30ad459a4579869a2cfa257c2c3076e0ae4a9d8bce88d70d442f043dd856a300a14fc395053e0cea161c3db08b6044c0b682c307ba50f42578cb108d62c52257c3db08b6044c0b683dd287a0b0c15c8bab155a11ae37b8697266e15e497a86a311ae402a1eec2c307ba0ae40ac8b1487bb0b0c0ac8aac85870f6c22d811303be0b0c1ee93cb19610f761ed845b0226077c16182b929550b0e16183db08b61bdc2358be318f60acc1d882cb18760f541ee446b85860f6c22d811303be11ac15c8b9b07f21e02235c1df057211aa1eec79712b50b0e161839907b6116c089834b077e077c1f1878921620f7415c945f00e50f7689c896b17550b0e1ee83d507320f6c22d811306960efc0ef86c70dee0f8c3c58771076e4dac99b86830b7e19f42eb84af0586525a345c3d512651a16907833a8a830edc9b8895887bb0e641ed845b02260d2c1df81df07c61e2485583dd1876532c61743dd838e0f7415b8d12889f1ec434543dd8fd2113a130c83707c507e62d18bd68227011c089913b198e342c15c8bce8227011c3bf811319b633740fc8239102642ac1308aed291e54b4608887504e233549638c8884c31dfc0898cdd19b6011c0fc86290aaa520469c41f987420e8c62b93c11771044e3bf8047022609841ee8d1d162a155443a827103f234646589429111a4b1a1eec3dd03f22c5c2aa85410eee204a0fcc25f03f10f761ee85550a82204c85594cb05722f5a1eec2b917c9098613083dc87bf0f8480342618efe09842aa8541102642aca6582b7185d098615b8c3c82271dfc0238261022602fc31e94290eca2f8a089c3df017f097c34283b3017e02e40de92b3022604ca1efc6f50c7a50a43c08f6f0ad60ae41f083df0e9a2f941ae83630aaa34e45d58b9b0cd25482130c77f008e09841eecc3b254a0acc5f1426187ba02e4130856b078203b407b80c509261c4c1ce86292a5a1c446174713878230f43278d1487bb1bd431e942908a60f7438990cd0e390f762b58f6f010e0d7480283dd0f3a0d343c3952d17e51e7630f81210f2b05340d74787987a0ad45f2478185722c923bfd0a3008d1dde85594cb1611137e15a8c1083f30a0413883d901ba05040a384df03f24aca3b2cd1d0df23dbc5bb83e1200a0d741b18cb10cf631ea3a6cf6f0e770f84802473580f2009a392c49926451c765cd82b317e51c4e15b8b89187a19ec60145bd97360ad45f9446b97ae059c5c44453856e2cd2227d3a507c60ef45604437874234e20ddc34329d904b633f83a11291011e02385bd037604b40e7d2d524ad04b602385bd09ee06ec02385bd025a279c53581cf254a28420e7c1cf14e642f441487fd0c8a18ac3899256839f15b421b89890dda0fb451286250b2629144108712825b16f40dd8047039e4a94229884f24ae12dc09e812d096e00242b69127013e12fc309854f089e11aa096c12d14f627c485e88210425114e2b6843713121bb448883ed0cb616fc2c98521276604f4301909283774a9402385bd09ee011c2de81cf08a629c450889e714d642f441290b5056a289421b81bb14e5) (ReplayFast.packedGroup 6 0x422068c5090686034239cc5150a0e296239accd9065e335a093c127033d1cc642b92c68e430cbca72881281af33642548c8c810b0d8c165822929be4d44042802701ae504a38ecbdf10762f821fdc3bf0736157c2bf846f0e3a0fec3e9471d8736157c2bf889f057201ca1bec0492631018e03194ac84e30a040a3814104e203741ec807f010e0df2310c01b0a12188221ec3bf08791a2e015801b0d161932101c2030d46254452540a3ab46028a32ac4b322e1115622a865485eb529c17a93928e070f4420446e58c522d622cbc07b045601a217fd56105fe1fcc3f8457781ba0f642cb82a70be223c2101c4e304050df61be949c86270d5418945338a661994334907e8a67420c33790808423097c1d682108953505409d90b10fa64b9cabb85330aee12a235fc9cd1b7d1a8665f849b19a11a7666084a719bd1a2ea388a468d0701fc39a465f8a9a06d2327c6530c8e2c2a326c02b14d918fe2d18a7a8c47464407b4621805627aa0e9c62b0746074a067c3c9019d185e0158a588be717cc57c849b161517ce24f84a715e916f624f8b068a7714ec15b82b3155d14ee57782b5154514d6577849f15d107462f98031156607440f18be9188616f20e8c1d1227616f20e8c5f30b7a14d42de85f316fa00c4559855f077e0e6c30b8bf7085e42c40e8935f26ba03145f6809f0a76124ca998b2a8c2f428c2de460f8cd619c469c41af829a06ba300c553065e129c97945f78fda55da2f9d0cd0b7b184c50e802b2696184c50e8031156607845f4855f077e19345fb802b0aea2fd415c957916f913ae3909338895f154421e43ed89d6304a018c031095e0fb4866853598862fa2275c49f18190fb625783ed143a17cc257803107da4d2c5f443ed969e006c0158a2d144a0fb429a869309d616f22f9c05717d9178651f805718d912be2f985e10c2617dc95294110c02194c30782b5095d183e2ae8c7718da1424350460198e60ad45cb45e18c2615742fb801b005628dc3498a3b147215442f045f7a69617ce30980310bee17cc9528b908bef184c0188c59107a209485a8a33005617dc62d832f01862e422fbc613006228cc9aa802a8be70dd46288c5325ba209485a93692146316a2f0c50912c903bea9d91a701760e040ac87b902360754a3580ee8b7b154437142538c8e31ca020c253008250ca29bc5092a9d11a6329895e88a74b1c5214431941a0cbc52e40318c2600c42348bed0aa2114c2ae846d17e22fbc284843111c511a61ba84538062184c50e81e500564d5423440318c2600c4229837508da194c15992a5095f2e645ca85090d2a15442574453a54a0acc5cb40318c2600c40158a370a6e16f497f85e0806300c49aa80c308a607942f0c2b31411114e2ad83bd08a619342f04031a6aa28e40188c748bc30acc5cf45bd98de015c52045378aba0e74a968a3e89d7145c2848a2889bf1a8c0fa8f48895f125c37141f58d2a219a092c55303e9045608a8125022a052c03f81b088d30f745fb445387ba290221ed57729ce1f4a1eec55302b90f0e16283c32a2a208a1e3c0bb01e50ec633f86c1100a201c3de90b509d50dfe1e4930a86a74d740918794869301fc0d3880c85c7167c90a42d781ae497a094c7b902510b261c1873082130e0c08442c7801e002c0b542c39bca3cac0c18eb485633d6c6e7818b1d590a66031915527c509e67548e9b02fe36aa12ec04d082d08b600693d28427020c03e802683ef17dc0fb420196a6114c5bb41ff877e077c32f41f9879a193a08ad2bf022a1f62046d2ff011906be0d7808728d107c617192f482bf035c9c74117859e045c915411385662cd2046c613011a2ddc161808d19b6044c0468b77011a31ec541834f17c60e7c1618cdb07564d0c6588697078e0b140f88c3b04ba057c58a8d130ca6471446f8d1883e3234c68c8021091a2c520afc2c503720dfc41c408d82be310c046419f811214ac0db411386ca07e2046c613011903ee07d818f02f2370a07dcde702ee3ba2065c35305963fe430593bd0be6218a046c15f26960232064c4b32a91023631f822d011a2e6c0648bab11a61a5c5ee8021091a2ab2064c15f011a0eac9a18b24811b057c11683d10756467c0468021050203241b692f50a820b4c0cf93eb0f2e03eca1140c982b202360af83ab022608b48cf83d1011a0db419e863f25ea1504169879701962b446358c49079a15ac31681350d2e1b9c413882b0ef21d0c18c88d1043a03141558643019204f404580fbab621952065c6c702be0eac11683d125ea0234169839504b618fc1cf82130196191407d40cb873e448404f80cb03e2126407dcca701f62c220f8c62d073e07c45848adf0ace1f8451a88250a6e23fa0f8c62d073e06e469e83cd0ad6209441481f10e0628d43b187a50ffa0b24653827908d219d422881ff0402490c30086170531084e5808c9f01f706e42b58a348197057c1d5919f067a18b4064c2130c0614643fb87fb21561c2c69e86c30d2e2b7a046c22d011a19140af83ab26862db2046c15f07564d0c59f9121013e0eac3638b670c5a0e7c54c88bd16da06e469e83cd0932209441483490ec61e943fe80c501960324234821301f6096c13c870303fe4a04163808c845b08b40ac82b102be08b41e983ab12750ac60af822d053e18fc1d5934305622e6c5e78b8917ae))) (q (q (ReplayFast.packedGroup 6 0x79e068802b13f603440f38010840715442178a2c83cf15440158211069101d6157868a80c7018c01580d103ce01d43098a37003622ac53641e783ce034403a8613003600ac169820314750b4e00880d1003600ac1cc820314ea1abc3e9846f13fe42ac3ce8a4a855f0f3425742038aa217dc00841e78022034403a801b00561d040688075002200ac0f389a11449079e00883cd095e01d600881e300c70044068802b14aa1544250838b06910046068802b00ea279c008801b13d615644f7940d0fa61eb4252806280eb0044068801b0056056410140638e3627a2008c0d1005601d4008806313ce27bc2528613114245a406d80d10056279c2a8801b13d618843c286950556190c37140638aea0a0495288a1075210fc3f2863300c6019c02f84b9221201dc2bb8320802301d4068802b002227bc4f192a50f45004601580d1050204bc00892a50c2605640f38a3f04ff282415c8a3283cf006c015864d020a0274197881321560ae4229409d94fe297419f807280231cbc2a2828101ba0f64068801b0aea004404e92f5041e018c37b935680eb0344015807513de277401589e7094a154400d89eb0c421a54208407581a200ac2cb8575055e0f6c1e992a5224e2284256911b03ce1f9431980d90e921d2c911914b0e2e04bc03386ef0aea12e420c80eb0a02151c0ac83a907a60344309801b00561504169836d0d460e5412a827f00ea10cc2cd86950b5e1d622cdd0591bb623146f942af81a24a94157801b0056193c2cd8a288c9f03440ac8613003615d432742af80560aba327c6f706d6213434a94c888a7114c250464d94a2297c19f8a80820b2854506833f1415004612f8011020918ce06c92230c2f017c07a460f856627722cdc2b31429165e309803113bd0bae32782eb1585127e3bf86a08937126c24f8c1e8af741f47b9857b2111161632d8c0d22c2304a29bc14b036114ae1b481b68a4b1a5442e4513a9c2434485f44eb83c6224a274c39d0aa6157c30784e92261034695280d089531a6c39844a18036185a13cc95d04f1085e2b08216892f0f549bc448f8ac2123a065c3a5019511be0f1889e813b005404e446781b6165a21ec01b0c990bc6178859a84231a4c02340b5816a0842054c909008d029e0e88bf280af116c02b402b82da00aa04ec01d0139000e0548003014d10be25283488823191c37140d1988603421e1c55907850d262af850909d50bae32787c882a305440cfc2771c5d05464058f9a81af197c0db40d182a2034406b85090a262edc2088bb081af054430980d11722428c5de90bf103a1eac1bc8aa30abe4d7c5d985510afa12945dd40d181a205449af857501ae428c0cf863d0df205747b7419f8a12144c6628411196d035e9af8123037e02cc06b84111131035e309837926be054406890a305d6550409181bf033e15fc3ea90b526d22bc406b811708ee01e41a9835d16ad0baeaa08ae718a2332c2af846681a34d7c21e837902a20bac068834901124da440d87a910261dd431786cd26be184c31e842f0a0a048c0df81b1013e05343448c8515d2314c16f8ccc885f1b342ba86f90c5e10ba1a4c19f027a14dcaa140d185d605449af83790c260d2409e80d108223312068c0890c264d7c0a88c5101a2320c09181bf0a5605340d8434998a2007c66142eb85d61044175935f024606fc059889885d70d249af815105d615d48518cd90c7a1be40ae8509085f14ac842434986f24d7c0a882eb0aa2067c09e8537094215f43e990ab21462bc499c8cd885d7428c665419f8ab2157c575415d8c5e1cca0a8c15102ba4d7c30990a305d60d242a8861323be078c2af842f0f1e1eac2c0857f094214140cf8786885f11bc1a4c61323be0efc0f1855f173e10bc8588123037e16140978349173212a42848b8f021a045c19e847700f20d4a175cb9511062f4a0cfc0890246067c0d8833d0f0105460ae935f06f22a9c2a88613153e125c55586ad21462ac4319867f1aca2a94175810b011214940a88aa08d5b05741bc84971556428c319813d0823048c4f28349037e1044055814e8c670de40ae8613153e2ac400f8aa8892f05741bc935f154e15443098a9f0ab2428c55888e1092e2aa2237c3bf03c653821a4c1230a3e12fc85081bf036606c41c180ab00f20d220aec15d26be10f6091851f13ca06fc02480ab1132053c4cf42e78ede4bd20aec3790aba0e6c9af86130d5a048c85181bf0c660efc21e87a102ba048c0df90a318f21e7c1a68117029a11bc23b850505cd10f61bc935f0d5a428c09181bf0c66184c21e85530aa222ac6374633813e184caa286328f43154c42d46ada6be0de430981e30246428c0df9545013e18ce31987a115fe1ab458347a18f4a4da43178813103642ac3d486890f411e9656686950a121d82319d5450aba2c4c28488e310561eac319857c8f43238c58346338f422c12307c5530c1d0c0e1db936b0c660c0a1a1c7431329050e0dc813b0685045e0a181168f3b34f4321888e8f2b021c9d046ad8c5e1ab49b4478791062f223c0c12f03391dfe253849f197114ee67685a3183d066e29d819a8ab7156c44a47778aba14d42be433f858a0cfca6e41a5834a10223b1c2751fd9141e22880c68787141c300434386861a641e147599752300415a8cac8b5f0d0c16285ae8eab0e0ca2041098a86) (ReplayFast.packedGroup 6 0xb5c02b86130aea041407881590dea54ec43281d1235e0d1459c40f181e2049402b86130426050c54f4213824a041402b8613044e084c2a982b918fd089e0788105024a015c3098b9d09d22e7a109c12500ae184c00d83fb02870ae4569412584fe015c00f86130056049413f8057003e184c0828c5b0aa615742bf87d5216a0e2c5c8832f18b10496285851518aa0b7c62740578286007c02b834b07b600ac00d8575020a1bd40e8855d0b921e3c3d5812509c60b7c10985810b06154c28a8afa824b015c00f85c90f1e1eac3c490ab003600ac1ed834b0aea041437a81d10286089c58881251631089ea658815024a2c320e8c0bb05ae0564a9d91a71e5e21948d793a2820b041400f4143803e015c1a58399274a1e24855855f269a1a3c877864300360efc27580c5033a04bc1ed86130aea1bdc1ed816d12623cbc87b836a80af09fc02b410da72650aca5340f18716007a02bc057072a007a054cc8119160f0c5d040a38e6a2eda02bc01f0056006c05480a300ae007c0788cdf191a2bc409a944d0c8a334a078c01f0c2600ac05d88b902da15d437b836b109a145c99b84d51ff5028e9aa80a280af056402b40a38042336202bc0a9003e05b402b802b003615d437b85170146337c5788cd905be1a741768cd2814702ec16b830705220c0c99b936b1172178c118867d09ae13544cc820f00a2409c72889351d22024c01a80a3044d02a600f802b11a602a49aa8c8c8153056400f88d30a16184c0b680570056006c14885750dee02a499b936b0c6a0c0c1db85410cfa178c11882d70176247410784d509ae01447288f9d126a409c01a85cd2b29033e4f7802114fd007e03180d104fe184c00f8a4107ba28ca00fc27f0022034400d80cf003e008406182d2803f09fc06780d10036007c1cc83c129fa0a34289878913e21b14540401f84fe00440688a5f14b20b7c52b801f14a5033e06887bf0285006e13f801b0056033c2ba865b01e24d5437a8f730252210a078c65b003600ac0e880cf006215d42ac850b11a64d5437a8f7304a60d2c1e0810d02b2301a00dc1d101e20344514801b0252033a129cc130c8a30320e8c25303a24d2c01542538cb60744015857526aa030c37a8f730c8e194c23482b317b1074613f80d10022030c34840ef825203ba07ec12914b103c604e80cf819e03c42ae80d113ba074413f80fd156d03c613f8613019e03c456482b715a503c6078855d019e03f413f801115d24b7429a882b0f56160c285851515d60b7c57240fd87320d2c17590ee81e3033c068827f12e6278a067c0cf01e207442af801104fe03f412982df055e0e64448834b0f1e43bc3d5847b0a2a160c24d84a718610abe008855f04fe03f412982df181a302424d851508ca304a129c27f03a2303c1cc834b108643ba07ec1d10b620fb443840f1819e07442af80d104fe28841cc88b50629033e30980f104a6154c07e85a3002209fc1578c7118a60b7c067851518bd0abe07882af04a7168c36680d10c2609fc2029405069103c62d1861300220eac1dc8253080e0b7c1e480f1056e345a1e4cc7318be20f428a84a72af503c600880bb1172042c1e4855f07320d2c15b899d09d614ec06285150e6e160c03580f0880f0adc68842538b46184c2d8813704a651321d5c5a304fe00441d5840708220b7c234849f197234f428a957a882309fc6664407875609fc09b846928990ee62d180d1056e29e21d5c27f01a2101216fc0bb09660b7a1cac5530aba101a1c5c0c300550d2651c90bf0c7d0cfe3a1882b26210bb617690bc865729fc50a82b5145104b60968a5e864321ec2ad42138176124c2f9865508ae084c2de8b1085bf195422b82138a3a103c1dc8213088d0b4e50a8a8114fe124453a42af905e194213fd34b0021084602f81628407053c847802683cf14fc2454105a6aa00aa04ec01101a202743098a3f2696030c13f409d802203449a580c30406297450682b51442034427180112696079c140812f013a1cbc2a282d72a76030c05d815910ca195408291af078627e2101c0112a760e04061934b09c603443dc81d5025e027415c8159020902760ac809c83cf0044068934b26aa030c19541439156297a096c1e103ca2bc2054c8ab289e2bc203ac9db03c62832031d355002301d403180d1003600ac2ba86ef002229fc21f8a29056a4a9450a401180ea034401580a90022184c101812d085e28fa096c01101a215d403a86ef00c610fc1d48143268600ac054812d1409050e068802b002201d405492a503ce04b452881431435080e0548a37025a29ca0f3c12d145d01d60f382030022157c068801b005601d421e8a7f0aa20f34a0684a50fa64fdc85890ab0d2e20fc525822913fd01d60f3801101a2084403a41e781a2006c01581e7087a29fc97f9121142a027c31686c914e9079e0688063040600440f388f70d2a4bfc309854125ea44841d5919f067a1b1c0e3801b0aea5004413870b055e142438886c30d8204f42ff867d0116095448985730bce08ac2a7810308ed0abe01585e10cb2293a101c20301a200ac00d8a2914fe4bfc15a8a1484070abc0688613002206e401592ff0406289451b8a71148e22a450842038056184c1018551005651bc1a48827094a1de42f082df149d0abe03183ab01a2006c015934313fe084603183ab2686)) (q (ReplayFast.packedGroup 6 0x166e3f38aa70c562c122cbc66d160504e609b813915c1161629893128b0703ec79644f78a222632161c2c309ee373c0c28db489ef06240c78eac895b12b427b81af811a1bba090c2cb0c3e04849e083af035d0d4e0438352892315fc02384af069a2d3c24845818d2a4b222bfc351069e184c237457d811a1be22bdc39507560ae41bb431b8636246c3358673211915e61768629062915de31583ec88cb01e4043823683cb0bb48b6832e83c711940f18ad309ee0792008c01128d90a7e008829e8403004410041138022044a046c0110119011e008804680530044014457580222c3a2b9c01128511586008945a8abf004450b455d80222e222adc011158115660088a2a8aa7004461e4551802234722a2c0111a1914d60088cfe8a3f0044601451d8022325228bc011191114560088cb28a270044678450b80223352284c0111a3107ae00881ea8a03004457b44eb80222bb2274c011162912be0088a5a894f004466e44a58022331a250c0111979127e0088cda893700445cd4497802231aa248c011147911be0088c5688cb004463d4453802231f221ec011150510ce0088a8488630044532442f80222eaa208c01117c9101e0088aac880b00445eb43fb80222f3a1f6c01117710f760088be28793004450043c380222cfa1dcc01116690eae0088b24872b00445a9438b80222de21bec01116cd0dde0088b7686c300445af434980223452197c0111a250cae0088ca6864300445b643158022309a181c01118690bb60088c3a85bf004460842d38022342a157c01119610a360088a7684ff0044584426f80222c5a129c01119f108c60088cea844f0044671421780223182109c0111839079e0088bc483c700441098a3f044e31ec0f18c5925aa513c10b41e3a54a2e741098a3f0736078c0ee8c4a83c7079c11881e318ed08c600892b718f5078e0f18bf5254a2e741cd83cd042628fc11393fb0e8620ac3ce8b408427089c1098c77002231ec340814d1895084e008821318f5089e0088c7b044e28fc1188c77042715b429182130b2108c60088c7b044e28fc118814da6ba048c08b85290156053434181b08463089c51f92a5173a312c11883b718fe1a9c9af8c6c8463089c8508a3e844f004463d81df18b20ea496a82270b264b2c639856d17ea31dc49692ab1895089e0088c7b03be31641e6934b18da4b549528b9d0dda31fc3828217a4ae31da109c1e7188631620f3c3db0de231641e081e515a6079c63b931110561d0cab2821283cf00440f28ad318f6495c28d84bf096e318c63981e70427428c51f41e7802231ec2b68c5902da0d440ef85190b46503c4578f2917ea1e241b893a528c60e6c5ce41e598b2004463d92bd17ea078e15992a51739078649b9110825b1914286849d0259074e05c9505076604920e8c7e50de1053e0ef8206824b097ca8490ec823f004466e8125023e146c66c4143893a40e208fc01119ba047c57892bd182a049428285630d2a51bc413882919a61f04386826e82531cfc3e088e8823f337c669811f198212740928505079a191434a812c824b047c660812519b214340928128825b1584375882710521f0438681e709cd04a666f8cd30c8a33643788695211241b48454125802233742b6935a823f004466e84b712ed04362ea93b8820b0e0472a40fd92e209d413b8e2881a317c424b403d807a3cfa067c7c3042e33ea060c40f283a1b6426c40b18c5a39aa054c12323c24d7428f89e506fa03040d881bf0162053a051c01115310276008857916a501d6008811e80af161c2a74031a8ee1b4a015c01128f9007e31586291765006e667801180360044061802b01a2007c0f281e30062015c0108a150572033a02bc0310036007c0f181e501a2004416b91a72a76083c8d789d88063006c00880c30056034400f81e5006204a419540318036004406180d1003e07940f183db0c1e01d2015c01101a2006c00f81e503c60f6c04e89ef01860ae403a401f84fe03f401580c30062028c02b86cd0042037400f8bb70e6a333466b881321561f843e28c86803f03f401580c30c26028c02b8553003e02a462c8b910642314a054c05701fa00ac06180bb014600c4397854511a6056432a80a881fb034401880a30042027452c40a38036004406180a303c22a8c5a78ac92a760e5c02b855315de0cbc4098819103a42ac3b987ab01fa2bac5748777220e14540c98377020903f602b801b03c22bbc197881d0f56154c28587768147034400880c313c6015c218872d14b900c613f80fd002204342ae80c301a2015c36685750dea00c4609858516fe12cc60481290e721802018c0110cb615d436686f5234e00c41d08553079611a41b08825216a1b5431280a3092615ec269959c81470f2c008846906c2209485a882b0f56196c2ba86cd0dea1574061855320fa15f44b6850b014503f6008810d01a2027407e410d8022030c06881250aba015c2a9801b021a078457787211545049600d8a2103c22ada086ca2113c628340e98a5c820b043409e40f188d2094a031c889100a201c855877126c61b9a02bc27f00c6157400d85750dea337c06880112a762d3c0968a5f01860e5c62d8bbd19a6191402b8c8d11a60b1466c8021182a196c6d088e680af006c06881590259007e285809c8037007c28b8125003e00ac05d827f0036) (q (ReplayFast.packedGroup 6 0x2f22198ce3d2086118c8074149849e16bc7d24141842e19fc12941098d2e147204bc39b012e0f8a064c4ad01924a9405740dd89660cc2064c4e30292050406e8109254a1014a658825216a269c1fd80c9075505260a084ad254a0fb20a0c4ad01ba138c010828102120ae42858141095e052405085168293138c25686a711a612940a3cb4f08dd05060a481470282145c35384a5059a1c4a271c4ad011a129c15c92a50821130e04484b701ed121609b944c88d311a45b7446b8c8a191c5984469a5222a6a20ac3ef07fa109c6fc43fd885610a482043ef9bea40cc216903487b300441d8c65b0dea3dca1bfc1e5134e0adc18a40bd896a02f21bdcf5d1ba205fc76b43759dae3d740c08f2c86870bac0ef80f0867f0cfc0c981791e0d0cfe7fb817b1dd108862d68fe483e708844d181f31ea905c676a8dcf02e23ab216dc56b2a590b4e2928f48805318440148f6884f3257413c4195832a3b4a13cc27905a605c40c58ed285a7372c0ba8db885a3059c65c42219346404420f8df883b300449a441cf8fb2499a054c6130152011c0ec80ef19920b4c09795a9160604dc0e741d981de33240f181d905a61bb468780a9008e0d3c2f181cf839e341a0ecc1d9160603bc66482d325aa164c680856d1a0e10fc614834306fd076607784ad199103be16980ef0152011c098851b1a0d03be16980ef16064af461492a505662f42077c2d301de12dc0ec8d070ada02a402381df078212fca0787890c2608840f141d999ca02a402381372aca143c09440ef85a64694581858f05a60f0405480470ada0cfc68340a981de02a40678d0681530b4c8a384b716d2021c05440ef98863322067c13103b210f402384b526aa03bc06789ee83b30764168837909d10b460ec83db0a520de4851935f254a184c9ae8b0b163247645818aaf03c6027c249850683b304c485180cf85a2076454390cd03c60f6c0a6852900e6476409d86990f26345c25b80cf0ef507661688565038e0f6c16c81e3069a07640a6852900e6476409d8699263612dc43e83b083b30b640f1867f254a0f6c0238a19096a02ec8d391d902561354269959d2866076216cd0cd169e011a168c43d219a02341ed86f904fb078c0cdc08d0aa20e741df81b926be4a94091935d05a615cc31e83dd1d9a027c9b482db10360dec16c827c826300640b684e307b604c4039816502720d1434c861306d61a8c775413180324a941ed835105a2448497a80ab021611ac1e089390bfe066c54d82290262083c2a083fc85a30d4428885cd16320f042b1869526f619fc0ce41d99f2609cc721401983b200643548073068a05b434c84e30d460f6c309836b1fc900661ed86f106a205b41ed82d102b201cc34c801920150b4627181590d4507660b684e307b602342bf86f90c2605642a881e300e60dac33f81d8851f02342a8427187820b420ecc6992016452480441d5869e178a0a5c1350cfe052a0cec61303c5052e1ce8921033a16143c54109895a023408a86f502120a7c32d80af0186052a0d2c4a7056e154a084c08d0dea03741ec808d022a008495287c503aa148c8d380bb0d6502be0578108829712e427f907c8213157415b83ec815f0ad415c82de80ff1f8428b4027804e11a40578271010e01fc0d181a9035a08041e9922307d2076408487d8815f11a405781a50cb603740a580f4834b11a40d2829f07b20374140938f01ea03b414780b709710696234808d0dea417a0a5c375097102be2348115015e12e427f80f501ba0a7c32d9038815f11a4046814b016e02bc14781a52445052e234808d01da052c0d2c7d907a61bbc3aa83ee8297045423480ed01ba196c14f8027082a03dc1e9808d034a0764242814b276617248de94f0829737f48278425202900ae82a866f209d009e08a8469011a00aca08887502964afc27d86f5053e196c06c80d50986422434180271c36230c211902e805711a429b808d0dde00aa2c0c2b5075500ae95c951f07e22434014802a8a6f0454234808d0dea4a941ba85238ae618f425c907909ff12742518534805700ac308909688d311a415b848e88d312b406f852908d1037e29180de88d34af432d84ad091e11a497681150d4613fc66686950a1a421a27fc6a30b021a8c3008c86836b2f04677887718bd0456319848f056e18cc256848f056a188206fd353257a037c95f814b022a13ec06a890b0986009c3418537036a012c1b4864b03c213fa319c633254a079a319c4ad05721282310d2a51761187e338907a8c1f180c5ae45e1809203da247c4ad0285122e89086f08287050c227c4b506f203ba0a1c14306f2011c1a8844f110a183c95e83c1185a178460c444f8286183c1bc8047110a4af432285672996209c41487c10e1a0ae4245844f254a2e1a245d2a51701113e24e850f091e122c062853f106a499a0a1d2bd110a30243078c0f0d2a050c6058c0d0c8a113c87f4143a57a221460484b50cb603c40a18c0c8c1f25b492b46018d2e191482e45f7811a10422f9c08d0c7a1bd42b98f6e8bc7158c34a851107611786301893881af039406b412d8d2a04b22e6c3bf067f0cfcab245c98b3a528a2dec5bd171618bc61445bd8c5618a45c141898cc206244b08db8831306248c08e9a831b16f435f8195031a36a22decdbb1dca062c74e4455a28a11522d7c2472ae9) (ReplayFast.packedGroup 6 0x8bc012c1c7027a531c097856b011a184c85181e314ce0d3c1cf802519e615b428d84fd12221a3c1388cbe845f42d49b4828f216a4da415c845b056a071c09e94c7025e4f5406282a32146011ca27945f028a0edc89091bb08ee0a9c65d8c0909fa0f5411782f0854f099437692b718350a8e610826519810a3e04682528503071c09e94c7025e0f3485e940126221a3c118827d89fa33a204bc3c1012e0cf49b482b3061e0ae440981452896307a11ec115197d072e13c804682c3158c34a835104e105160b08145190105869a58c8f0a3a325c08a813d15ae05843768c990aaa18a49528ba307460ed469c4161887e2fec9a58c8f022a05820d0c04f0555058656b81671921051664b82b9254a2e8a010c06703960684010814504f905561e08096804341cc0d0844d034241cc1c98020821342dc20b4021864a019c0aa9201047a072c10e802123ce44fc0b08109003a1f941b5922106e50086192806702aa450401081ca82ab06840e59073064a019c10e844d0bf60e4c084815504fb11dc07b4109825e0cf40b0813d020e13e42ab856d0a0210c428e916f0e7e1de408483188343072c19280670342090c13e95630ae244fc1b7427d897e072a130c6a319263d220e5d07304c211340e58325043a04bc19e828104fa144a140c3250d46072c8398261089a324c8d2813d1e9109f6254851c84c30c940d0850302ca096e95e8235819200620e5d073064a10641c982430b65028e1ca81df0145066e1e08704806319fc1d086cd05aa072c16f819b069a056428f823508da06ec0188302846b1bcc28f836b0d2e53420ffc6f31e5e0de424141cb895a156c0e3819b07524d2c18a8555299e147c9a183b88337156c2b583a105be0d340cd855903be0044877419b8376066c952855c837715549af831483370b7ca67851f02260d741a940d7896e035a0a5c6970a2d04861ce83a307d902869ca82a280330a3c0ce8019055e0484050843d06824d2c1d481c10152042c2db413b878a06e43be825b039504860ce80a1087a0064157812105da04ec46980210a1104ee147819d093e006415780a1087a0d0427481df0295048695283dd0566127a050c1210142310c95290a1093e0f741c0838505520acc17641218cb6048428480cf1886127a050c21d01420cf400c82af037614240cd84a900320abc097813b050213a20cdc2ed0336127c159913b07b906ee046812103361bd424f82ed0142006415786970376078c1b19245046a004484e41bb851e006415781bb056615541ee80c301dd066e050836506ed04860468745093e21d4274801904fa0aba050c12103360484050850900320abc0ff83dd21fa0cbc1e9892d09d107fe00c82af01421424090828f0d4e4d2c054412183fe023437a849f0cb6004409041ff8142142424f856300320abc34d934d104a42d405f826107b9028600c82af01420bb443a84e903fe127c13ec0bf07ba4ca4130c28f26d24d7c07741ff8142066e38182ec8143028406292bf09d2033419740a18522004404682910cb602842749411093e1bd4090c3df0761028604692e30052127c37a83de805302345654019803200a41e78408805302340148019093e1be405084e903be10f4090827c8143127c9a980cf0a1100a601480a103fe10f2050c2a7014213a401481e3011a127c37c819a80530064090843d011a00a20ffc01915720284274828f03c60e8424f83bf0696006413081ff05d9028604682f501420f6217ac3d70032446a0f2c34f03c5006615382f5087a079400c849e85eb0d741bb41e5854e127c274808d0dea079421e835704f90796153849f051e0e74274833d03be1f6c490850903ca1e22153c08d054d0796858815703c900a62a882a7093e0e7437c857f1e5e0d54014801909d21f6c9d285090f121e2c17a90b1216a17cc86c837e80334d4c00c8508854f1bbc955429d871e0a72132c265008a0fbc1e882a7070a0fa43e5938911410fbe153838521410e4e1f7841507fa37da132c2a7070a4284153804507a20e141f487cb054e10fc2c5839304ce099425a84590a9e12fc02292bd02ca119c450449781024a1a1add0590cca187a193c15110e6064c07e42a791420f4406d82a70c260ea488d90a10f090c7e0bb8db4863b16849f342f1854e1d94155404587a201141d4911b0fca0c9c18f87971332445415540d78a5a130c04480d701e904b64c3812d008a1a3c853934b05e212b40519401104a42d418e951106f90c7624d9369092d07361e1834f079104b604688f707150116022808d039a141c1ac838a808b011496a812c808b011425b812d863a2282022c50706b207341e88fbf06b6133c096850706b218440e683d11f7e0d6c853912711424d2c89787e5133201143c284fb063a0aac02f858d0b16442428593f3082e0bfa096c3d11f7e4af402389f114d212d41e68a7b025a1bfa285cf590a22146430d8cf4899f180c5b1431d81b6185c27d41cd839a142c21f86cd03a24af44509257133213ec94780f4839b141c28584b5087e12dc00492950b1616341f392bd0d9a449c0e880ab01ce03ac0e6826708b2153c8e884cf05fe04f418e450b887e1b3437744fb8a0e0d6c853878501b613ea283c3d5223513fe27f850716522daa283c62b0c522c8227fc0a9164e18bc5bd44fb87aa1a12271cce70c5a))))) (q (q (q (ReplayFast.packedGroup 6 0xdfe6e38f2902fe3b3a1bdc57329750dde97f86f083ef19e40fb43738c1e2dca1b4c3691e810dbe021810886d33cfc1a98f3086c3010c0f741a784262a6a08bc361034e045c34180ab037d0d861b090cd06d10d860d387e480e31064038435788321812012c42300490d56212802486a710840124345893a00921a0c49500490cbe20f802486431074012431988060092036c06d00490c562148024861f143c01243038a1a009217fc42d00490bd6215802485e3109c01242ed896a49ba10bc21706f50b7e2aa86e48287110493840c982860322086c5f502190b4624780c8858b0ad415c8c0e854f106c012411382260eaa151c2b9056e2c6a147c1e311362eea13ec2750b8e0a4c15e87690ece1fbc32e859884e314a402342619bee063c7ee42538c8a0c8211ec0bb008d06de9a580468313166c2cb41698a9a05a202fc05f28d648640b14175836e05a4023417382ea05cc0c441078206041c0e54231804a182417f41cb8362072a117c183030e383a113cc370262304a10bc217032205ec6e142179e0e05dc7074017801e005c04742138c06009204dc09b01e5063621d814482eb0634476817502fe36b20ffc2eb026e210a0f9c35d0c21079e04686ed0eb9071e235846883733bf43358f06836b128c012418195de04dc66b417382e606040be8db082cf110c93841619ea219cc7b141578ce211740544145849a1842018c0310aa5050605d80f6827b04ec71682751c8104ee13982771f1d04b622683930049047622481f30049045617f802480c7244c33e806281df13bc29c84ec81bf158c34a851126f5025e28c802480c70d3c28886950ac6018a012c0252696025c0a08ae5027a009406f8cbb289e4d7c52940df812e00944c084a0804b009404b80df197d009606f92a5178e12b457c802519c9037e06f8227012e12842568501027a045406f8097094203bc3918360822b084c0b3823081df037c10b8097094212b4280813d044e04540778813011a094c1d0811d025a0f448b48145067a0b1409d8c430861047604b84a1215612b42808a4504250456314828e81df037c9b7828e81bf037c08a861301de04749b494f9254a2e4a077c81b0f52204c08a80ef224e027c25680df02ae15545ac8af5215642c407784ad027a4ce4a639401025e1a3c13e4157a15603bc2568af3217a338208ac0ef095a045457d8ce7254a00945e4411d8c264dbc62e40ef81de025c65b81151982037c952863d1972025c9528bb126d2206c3d4881302822b940dc811d0aaa15a424c84510dca4c8c3dd8f51013e100425d858d037e070c1d7812b09b24e1c4944141812e08f208ec0970239045607780970dda045408ec23d0279045604b80ef0dda32dc08a8c09047a0b44572411581de025c3768cb710de071c57240df81de037c3768097196e18b431040dfa54a037a077d2a501de4d5c08a813d012e3dcc322847b087e32e2077c115027a4a9431e8f6f01bf138c314862b177d025e04b82b901be0b64952809702822e4c1cc90f31781037e06f80970572055c9aa92a5012e045455281c7177d037e1ed86f1254a037c86f8097078205041a883e30f121e2c85590b5220e184c0da40dfa54a025c0a093550b4a4d5c4a98f730cd23da204bc15702c212d407780df15f207fc06f8af902ae058425a80ef0282025c0f38046812f037c57c815702c233b42b384b501de050408e8cfb073a025c1dd822e823b037c57c815702c212d40ff80ee81bf09840ab814107b64af49a9847b0cb6051406f8a67068a3cb408e836a81bf055c1ed80de84c3055c0b084b5028209c457c82a3008e4bb413042a3826233ca138ccf302ae058425a80ef028207fc67d809728e208be29d8bc7028a518c5b041ff838e055a0f3ccfb012e44ec5e3416182ae058467d81e714ce04c49b941e782ae451c679814104c222ac1c481e282c3055c1ed86cd22fe0e74366814102ae0f6c53386f102c24d646794141827a08bc0a041578032055c15b8213017e0ae40f3415783fe02341298431073a14040ab88a30a25055e0468253073a10c428081dd028a04f41e083db09220f8c3c481570426168c11841ff811a05041ed861306f2433c0ff4141827a05040ac8144828304f41ed814104e24a9415182b3115a283a151d2bd115a288a138c14104e204f495e92a5054630841598bc885470e6434b8347078219fc46692c50a621d840c3932082831a5c1a38307027a0f6c37983790c260dac0a094d084e304f430992a5257a2fac1598b92845f045404692a510de2f1c1598c1e838f00940e3813d05da09c415182d5045d0a8e01282a284e309c4151d2a50c262e4a138c1c7027a146c25f856d281e1e2445d8620845f4a945d88b9311562f0a012c025045e2094993814504e21284140c2b9003109c647b8360804b08bc0e3813d0e7a531c09788250ad60f34309802504e21c1499380970dce051434784fd19760ea49a18b5c84e31e2c39e81c7027a3194a7e82a322da33ba012c281004908be22d81c7027a42d49b4822f21621d0c3c4882b04e2184c851804705be513c1538cb9217a32fa153c08d038e04f437682a7256e168c67442ed8dda4adc7a6826085bf071c09e839b219e4e92157c4bf109509c612981c7027a06e43098c6529fa330415183a9097a05149a18b62845f42d49b4822f19f6) (ReplayFast.packedGroup 6 0x7d481e404f8baa174c2e785d10c0e013c0aa80a90456117422f83191f1e04ac82b8e41049e091c0728f431fc23ed474283e124220a4c3c187528457013c30385d50ba6173c2e890170456033c0438f3102560b647c182b31fa10b661b181e31bd60c547c1900f05c206ac75b422b8ba6124c115824f01ea03dc7988deb030605dc75b854d1dd908ae30385d10b9e174c02790170baa08ac123812b1e620b140c78fd0858b37541598dde8457013c3038155015217542e885cf0ba6405c1a085bb04560b12147c275051d0b1649e85d50ba6173c162846105d209d45ec42c59f0a38e41398bd884573f441159012857f0a4c39381df231908ae1158f191eea0ace1f0827505ba0a3c0d481e284573cc412880e503c30f840f082bf0ed2452cacc8f8283c30a4414987b5129506d61e68938809f124c2e985cf2b3a013c30381b5254a02141a281b50572330a042c0851765013e02786cd0c0e0d140da85d50ba6173c2e8822b0a6a4a941ec849311ee451c0f0804720b20acc127812a856706a44ab892a8457181c1a281b50a6a181c24985cf0b3a168434f822b06b609943da422b8d2a02c20d4c2fd2151013e30381b502aa013c0468544809f05540278607068a06d42e8939f1a05055624985d30b9e5672027c607068a013c0468348809f181c1a281b50926174c2e785d1009e1b6c0aa404f83521bc42e985cf0ba2181c97f86e107020e148848345009e0ae415b8b84809f0aa4435804f03f319c409541a9861a047a0aacd0309ea0bda095d013065e37ea081c39b0b1a0da2058d2a500e6037402b9127095a027c081812b0c2602c2095cbd5179a2aac5f0915f05bd040e89387e50dda26249cf85a50bae135c26a81e70b2a03ac11840b180e6015c25680dd254a18f4095810311ee1a8c058883b20b20ad43ee412b84ca015a058cd09016232ba081ca9716ca2cf45ba8b33073e0b6a02bc0dd025601cc9528bb7198a18b40d48aeb00ae448442a81f880af04ac0d48aeb079a01cc06e8cc502aa04ac0d48aeb0ad60f3403980dd198a4a945db862d199a191424c805701ea1ba44148b510ffa022c109867480af01cc09592a5176e0374662862d03522bac666864503f20edc97a84b701d6015c08141f98e02047a081c70926d6163408a83bf21ca385202bc12b254a2edc0398ccd01d603740d482b5181e2d44322863d0b7e45142f386c7055608ac3b78477238629640818057042d06a6039812b254a2edc12d82c482ab03142588ccc81bb12d405d80f702564d549a5811f169e469c03992a523b214140d480dc82570f6c09584b526aa1bc48ec872912cd04ae03982b900e60554023812b254a2f54a658825216a269c8518be082ab04ac03992a505722f540aa8aab056e0b420aad4cb105a1c3c415874303f2077c20a878d170e2ea44188b98825701cc952831680e74a945ef82d90c2604ac68d815519ae0acc0398b108567096c20c407399ae078c5ef839f03be1e340ee82b30f1201cc61b8b7321561e720aac6ed25aa1002095c12b017602a416c861303c60d3c9528bdf26d205544098cd721560994383412b8c26078c16c9127038606fc66b8381070a046c095841d1622106c0ef83f50f1910762b7888a82ab02ec05482b302aa30dc0ef825b16210b6695282d914fe2f7c0f1841d1a3605349af8379188632b40548b110cf6335a20ed0a314fd03765db8c5514b224645a880dd0425106e9528bdf08330acc61b44158ad225aa1ecc3d91a0618b45ed4413a24218f2207cb5503be2a6a204c32f2071100e207852705d91006743859487fb424c84e831d222107ae08a881107bd001e0e480070e8e07aa1f7ce03065e406a1d8c3b120750f8e36c929e87bf41346fd82ff20850f761ee8e0d1be20d4c70943dd87ba408c17f902887bb0d54012907e87b318ac3148bca87a702a468b862f17b10f166fd83bfa0260eee0129042876b3e24ab6803b1bd90ec680b832f1bfd0ebe2cf841308b10c7e08f801f075e2eea0b8c171063e060c0b78dc0863f0c7c75043af8c56057405443ad8b1a382c0c38dcc82d303940b443a39d8e06147fa439b9e7a3d041908f30872702bc00c438f86a641321c1c26f026a14521a6d34b017221e21a3c4ad25560592067c1b7008e00649aa8a5d096a1bc4067935914fd0c4e1c0920c85d317542e98e2a8193032425242cba07a40cc2728ef0820b041488942879d02009473d42038132080a053c2871b9100c601880a6850f3d041aa8f30840711c422c41fd86423e220cbc3590ded04be8d3872a81934a94042c085008e032405440df8cfe037a042c08517060adc054408587f60a1c054825b154e02140b68697280207f44124085868e0d345d28b95010a2c82064c2b707b6032455381df17060d449e58ba5040620ac41687430e1e4f54a6393a5018a04bc5908313032d07f61fd804707b60b645ca82b716422e0c0648aa703fa47845e68659050f05345d24203a9962f2a0fec67d010e0fec3b890b503fa042c0e081bf25ea0e0c8d780ab01662f4c1019185029a1c7432c8ba483fb0e6447c82e9174a07f49b3425f8d46386c0bb894d0f3d03ee07d85831ba205f476b4129891204a4468422184420a5c1498ede8443396414a8e5a816b08847ee402385960eb412f80b5225a0f540118286871312bc00c82b90abd)) (q (ReplayFast.packedGroup 6 0x390411f828b0276276c544817904863f82037c5f900c2022c25b9465046e0114037409181d603a40484149811612dc893806e812341347428f431c823ed477b80930bd207243f14071805a01c2037c57b10a20802036c08d0dde4242027d013209a0c8481b4039a0860e3c809401385262492002c039009e17542e985cf0ba2181c0028f8900da004c12383b1206e3f6c16e90e500a619940f1955f05fa42a437840538566381a009c04f000a173c81b85bb0ba2173c2e9804f007200142ea8f8904ea014c3a9876b0e3e094404380812212054414887b301ca22042438047002601bc0a4401387c20b040bc81850cca392c7808ec3203e00d423186cb0122004a0a8c2bd0cca40e2029c053040a40847e9406f852a3fba036c005009e40fa029c03b27be1d8c908827520ed007e332905e800b0014075912700da0014075893d00f6021c07480530c0e091c01c85d50ba6173c2e885bb0afa12d42c681ed008e0c9c1868085008e163403780970f8e3f548128fad07c2078400f811e80df062402384630f32138438e91c3061e04dc70e406d800a021c01c83f100da12447f3406d800a00e41f880eb127a014c2ea85d30b9e12d480d813d010a118c72340538b9e00e4002805300de00e42e78607096a021c1f8806d008d01be18686f102a101b62c680972085014e046808700521be42489004800b00e42ea85d30b9e181c2dd80050972116c03680531fc23e3cac5901280db00142e785d50c0e12e4ac6808d0072174c2e8806f00da063c0da903080db023400c8fd91bbe3de437c802d015a199413a83db0ea63f5c3b5806c831f02342ea85d3031e104413a86ef1f0d063e00c80390baa1744315867f09360c0424886ef290501be00285d50c0e12e422d80390ba617442dd82d900de00cc7c5406f8ba2175401c800504be00640aa806e8067565c462400584be00e42ea85d30ba200142c68033031e406c037d0630cca06a4037905f054a47020d4cde91bba374c70d83e104ea23148e093bb0ea5063e2c681518b9e416a029c5cf0ba2415a019c0050b1a173c82d84b5015200142c6803907e217442e785d50ba6418c019846300a637a46ee8dd307c20b74147405380de039c7234033896a163428287cf058a3f640c78270800b014c30385d30576174411180390baa173c2dd84b501ce24f41438fdd02a200146f78dd91c1a369416e8463172a06a4042400582a20efc0c78f8b1c7a0cc402b800500650a1e30385d10ba6088c01c82db05d1014e30385d3057600e42ea85cf050e0ba41df8191004a39ec7c1805300ad0ba601c8de10c0e17442e986bb04450a1e6fb8fdd077e063c143805300ae3e2a037c02f1d123f9c7cb8f4b24221d4403742d9804a141416c822285b7009435d8fd085b3375cac58de085773cfc6e480251e61088e111904684bf00e4303859d11a908ae70180252035088e6ff8025202d07b693f91c90dc21bc20cbc3d107d243948744057805a4ec405640398ba600e41278deb0c0e173c2ea805720263e0c01680ad0e9e197493190e5202901b612f82ba80af09147d54039807209142e7860703da015c7da806d21ca3eda036c665003216347dc405783da015c01c85d500da065c16c858d1f2e212482f41978c0e4392036c05700aa00bc2e785a104560b6482d91c1032e0a4482c85ef044643ac036422b8b9e07b4115803885b3015c01785d50b9e006416d875b24c6415416c87570f3601b216dc057005e44ac03642d9918a19947c84197832e44120f6c60700ae0094122824f0baa173c0f68fb11f1623143a7865d24c643948224057849e17542e785bb1bae015c6fd406d8b760b6202bc03b05b500e630385d3009e093c2ea8f8905d201b42e883b1076a173c81b80ad201a1d5c3cd8eb900ae00e2174c04f049e174c303821e85b702b43ab879b05b3015c206421fa01a37d4012903280db06ac16d85d5009e3e2412785d3076a173c81b80ad0e9e1974023824f009e37d4303804f0ba609140368faf24c60acc8e082910446087c2f7830705b240f216dc5d5009e093c2e983b51f12173c22d85bb206e403489280ac85b3168493191050567102480f425f852247020dad34b0df105562c681ae80af173c027815500ae023422d903708c615cc05c8e3a80af0acc02b415588b6015c2e985d10f32181c25c40cf811a163436d4057861a033c2e781550de2416c0da86f10c0e199412f869500ad097e2ff90e507f908ae2c6905a83db0eec6fd41b588b615cc05c893c82ab116c0278607095a0d941ac804702ca055429793e90aea12e477e415586ca033c256835902ca116c0238607048a093c02785d50ba6173c2e882650b421674352859f0b76195c0da8155076106d60da8f431dee05dc0ff8e14836b18a433282170b1a097c78741559f120d6c0f6867702aa18b431393df0e9e1bf42f785eb1f75055677f8f5102ee3812067c04f0ba6174400c80cf0f320552067c0cf0455056633f8322819f0d74067833d0bfe0b640ac82db19ae06d457742db803201ce09880728457091402785cf0b3a168411582d90d4a07d481e905908c6442415580e71c890b6600c82b38ba617443cc422b8c0e0c64115830d0de108ae00c91c1048a17542e985cf0ba2181c2ff905b126e1e640fa83fd1f463f3c14a892482ab006496a83590d46) (q (ReplayFast.packedGroup 6 0x80430586670af500be008802f00ea011411480bf0af501d60178f0500af0044086801900ea02ba017c1af00fe004495c843f2569004600880b7005e015c3088029031a110c051c3f324661382017c057016e175403f802f230e028a05bc075005d028ea81820080eb02341d980b9018621e202bc011049a022c127802f035201d492982fa805f00440178057049e01d604686ef07e201fa02bc01102964a3404686ef00ae416a017c08d0dde00bc03a8011000a093c04586090352034203ad2ab0af500be9558392803701d4090823507da081c203401180320234008801b005e02741d480a304960d3405b82b50bed02de9a58019016e155409240b7a696006405b8125856a0fea05bc35f016e03269a5808d0ae61b3c40d87a90032449c04f82b505be101205bc0190cfe0ad424d40a3a6960cf400c808d07160df40a386290aaa184c046838b0bfe00641e185a90cfe05647b68e170322160489d83c8813b02341dc835f006100be00d83930022028c2e783b30172027401740a3876602e4145809da46606f200dc011011a006c04e824b014656349f281d3074e01fa051c019011a028c2fb80b70572047a05bc1af087d028e04e8011014606bc19e80b70abe4ae41ae807e816f10fc11a84070242053c1f640a38022006c00c862b035e416a04ec011067a02740d7843f0249006e19e808d0b9e006c04e813f0fd6049488c861d2181027612980188037173c046801b223218e430e90c10145006e046801b260601fa00dc76d2a09004600d809d04a200040148011016e0a14141820d01da01fc09982cf0ebd02de046949329521874051c86b00fd0046014801b277e023437a801120bd027600d809d0146030c0a340a3811a08545a7863c813b006c2e7808d005e18f42e481fb0c1900be04687eb04c60bea00dc01b04a200bc72b83ab00320ad48b483b880af02341c580190c5218ac1be958d075500be00d82510c2215f40178057024e124202bc251046a3cbc8028de91f023ea4051805500ad00be2be808d07160f0c04e85a910d1006e00d80c300362d3c00d85d52526475c10d804b092e02dc259808d221e530200dc08d159603242ff808d0ae615f41bd81a51f8e386439d857f023e12941f6855526d2206c3d487fd003600643928499005e48dc33a40c98032023413580290afa03240c78395071618a43a6418f80524cb413580c90afa006411a808d00fe01d40e985550c5200c47e382b7052a13ac21b846e82970234a524147811a0c147334091844a095203fc07501220e7403f8235011a006437a8147015e196c14f8201056e156c0dd8d390c4a19bc2bc958d03b2082c1258561200d051e0488019057201fc11a8147017e101a0a3c09100320ae403f8075028e02fc2024147873a42f441290b504724d7405f80bb07f5024603f92a526be024203fc23500fe13ac2578517254a052c048848d028d049604686f50af60ecc05c80c3027e0494803407f831e006415c807f10561d0c95282350abe101c20a842e831f006c1468075073a08d40c741a5811a18f42b99004812301d411a851709d612941ff83ec80eb023411a826f023e0d2403a90cd0866077c048801907060712048c08d023e0d2403a823504de433421981df0b46154c1fc838a80eb023411a826f023e01d40ef843300320ae420880bf034901d6046845301220d2408f8213003201d48784213811a0d2411a826f0426023408f8223086602fc14085f6844702342298091046a09bc08f816d069624049c582068427168c2a941ed808617820f0c0810bc101fe00c94cb00fd012e128825700964d920eec3290c3506560ca819112a90656035837f02fa0652077c3cd0aca1bac41388290f821c3427380ef0a7e13c20e4c315054e37aa0dac417075e47420d4c611000a44420d1c3ef207d03661de834b01b1063e00d832b03ba09fa0adc0e702a326640df4149827603b41c38203240a11da09fc0b90766136c33392290379045e1a5849a822708ac82540d983be4f3a06ac087022d02ce19f837480e70544227837900e5028612d82d1166d01ce309807281230e641d084a680e7024405084ad0172096c0a480b300e62c7459682b516a902ce05986d7015606a42b783810c92232422c94b305a501ce12d809101720a8c05981490156011c039864124cd01ce0ad80728123096c06a92a50226024206ac56f01a902860a8856f014203560df86ab01b2035410740a182a202cc36b80a101ca03ac8e49267027e0702050c151016602ac0d484ad0dae0d9c12d856f008e063c32d861501421b440d180fb0cca4b4a050c4ad008e18541b380a10d4614947f241a38166068c3ec418f82a202cc25686d706ce4a940238615031d068e2dc85e7034506a61c683870a7a07020d1c2c31bca15340bb8ee6831f18f437884ff200904ae095903682a34a940a4c09104b6044a09dd1bb05350246256839480df410c81b82a7202501b60378610800f001c220806d0be201be002860880db4f0c003c0eb029200e400380e920b6163425c865b062654ea003c0070072068c7a1806d047e17e403780eb1c823e3c09d8fe124d60f843a9876b04260b02036c06d0b1a4242037c24324f9001e07580e9012201842fc924700de3d0c7428ef7039205440b68087022e1194a328fe105220c1c1f0800682a3) (ReplayFast.packedGroup 6 0x36c4170819c839b06c4090813f01a21b6c0e0d2a503110576092830f030e347c0ae8dae832303ac092923908f2167c1018129015e06446e68e0b1a4a0c3c0c38db302bb47440ae80b0832341040c88f4083470574157419b8c86031a094c121024a053c033411f81d604840928665023e48e4024814f03d5047e0908125023e055400883c4823f04940a7811281df4a9455440df83ca06fc0e080e7031d026e08b814b029e026c1f8861311421f9489784d3079e0db403d81a28137073408b814b0136079406f811f15d1037e0e681170296026c0a781e50252011c0cd8f4b01de037a0cdc1cd016104a608b820d12cd03be077903e823f026c08b81e5041a40fc1a0896715cd03be08b8505026e1a5409480ee81bf047c09b8ae881373d2c08b814f041a026c4b380468137077c08b81e5041a4a943098e870162259c04d80df161a066c55440df868240fa04dc35103be0f6c1e0809b01be2b3208fc117041a4a943098e870162259c08f81df161a0754567411f95d22ed408f87191985054e97a84d3023904ae22c923480a707e40298665025502e602f87d9042100fe94793eb007e0f5c0a981da81372c140ef811e802300440aa809b02b6002491a80b88137179c04d938c81734a9497a863c8023004409392a50c790046008821f017203241bb80eb082502e610f80290023453494e88110bb2480c463822f0396003c005825f049a004410f864b064a02e4033949e84bf049c1f3890f0c7909360d9820b07c508be94e88c702e902e60aa80d107c648ea008c1550c22019c132815504be004405c804704ca18440aa929d016e09bc12d91cf01420934117425f8c2200a2008c04704ca18440aa825f002209fc6d9425f808e097c0c881831d8a09fe94e802884bf37347ac818b04be4a7475542718b6a072a137c15504ca095a05cc04704ca18440aa8625017109960758263a54a104a12fcf59004a3cda12bcdc905fe3cfa129c22f1eca3d7417f8dd0849b191c969422f845e3b2c76482ff1b6d08d60f68810843f02dc03641c9861e0a2418790328193032411a416b843e07240b58df6831306240ef831e848f091c82240c381863cfa123d015004a37f20b5c21f065e403a015c02b0cd21994826414d86a619a4816412386220c241858f088193048c17880c8824740d41539010819308d41a9900c817f05740d484f880b7016c2ef40898b7a30fa033c12300f200a48a6808904b20d7405f83790052453412a80670192041e163816b020e07ba064c029021201240df40c787be19bc332904e811301e4866812318860534295407980f2021c04480c70a860324952935f048e18f4126812306c1093627f806e8197032c7ee424785ce4482065c0cb1fb50916827903905e2411211cc3e1270638ca11bd2af1cea30c211ad00f20660c848204011875a004206ec0dd002108c620e80108457100c008410382060042112c36f0021017e02f801084471fd400841098212004210ac2650021035e06b8010839f073c008421385da0042106c7290021082e76d8010840f49b40084201910a00420a6c14d002107ee3d78010817b02f400841e591fa00420eec93f0021076697c801083a74aec00841cda6b200420e2c61b002106f64c480108377471c00841b3a3b200420d8d2d5002106be9338010834b495c008418fa39200420c6d1a5002105762b6801082b7162400841598b0e00420a7c5290021052e2938010828f1484008413f8ade0042093c6ed0021049625b8010824312d400841178b2a004208ac591002103562c7801081a3162c00840cb854e3f42063c0c7019303ac9ae40c790a60042061cf3d054e3cc205fc1b301aa06c205cc011096a12dc01481eb253a480c007827902ea03b42da81dd292102de2df92ff060902c60588010815f004402384b526aa4d2c8ec8011008e469c25a80bb01ee03cc02e84d30902115c432409f84b6196a046c08d055502762f88454811b173c9de407f802212d407b844308760bb203ac7910021018e00884b501524a945dd806301d203ac89081c302ba18f41c08385000e0ab2031d2a51776334412d8aef0ad201d41e6801125ea042c1db92a5096a12dc30990a303c6011c1cf809703ca01fc33e84d5011a1b7c031858b01621bec9bd408d8d0e16fc118407f80220edc95284b5096e1b74489858d25b600a203ac011254a2eec66884b5015211442498cdf02b603b404f80c70339015e0088527001100be28d80108053112c08a401b807639b200cc37f032a564a008d2a5011a00443a2802880230064008801b072a54ec8d3802905ae46bc1074019803600640468573269615dc08f4011811a18f400d8011003208d408f84eb094a1bd40908555005e4242014c39300ae006415a809d0051015e2ae808d0822006c1f6934b07f61554309849b0cfe032200dc3db00ae006411a807f0af602bc15c8229080e077c1fc81170035015e952805700620e2202bd2a5006200642bd80af006200443ca807e80634d2c6218046805f19a469c4011802200c403f4011802200bc1228028806300bc008822900ae23dc017c08d0dde00442fa8e67021a01d44a280110bea00bc03a810d00da419c73380b70032160401880cb074a4b2c95a4031811a0db40228030816f0064a4183eb039a069480284b30ce23fca03ac0110bea)))) (q (q (ReplayFast.packedGroup 6 0x49412e84170016033c00781a3010e072c8888073002a02bc0b1813f095a0b444258115099600444a18647056e0ad427b8bb6810f04840e58073002a049409480af02c604fc08a80110336094a039c02502420494039910904ba06fa039c12500e61844043802880e70494872802501da048409280df054a09548a680a70bb601ca06fc02501da048409291c100e6029c8a684172b62002c06f822c814f0054014806902aa029a073c3c50cca091a050c01f20b5027e04f80a1004a449a053c1db209901de012812104c501ce090924f25fe01da034c12500d201cc003808707b901ce337801480d300543378015024a019c0aa814d0a65019e334909880bf424402bc66f0cca424a026c097015d0056026801500ce049401281210152015c039815500d2001c02f82391e95017e00a8125004a0484054806700e60554034809f000e06b4057805f002a019c092812100e605540348007036207e497f935680d343940344073802a01cc12d80a701b3049487240738cb60052033c0150242018e05b914480af06c4026801500c6196a026c015003b0484092801d2212097200ec025037d0056090812500ce453400e8057002a013406c825b01ce037c03940e7804a010c07340d980ae04a40578121024a45340d88025254a098c09e8bbb03be2aba026c067004a036402681be81bf04fc12a825927de450206cc02500ae019c00e8015024204948a684171022167c145887301b22abc09f825b1716037c45287d90982212a06fc0df11e5039e0df811b04610366090812500ce45340128811051621cc5ec81b11776015c00a8129015e070c40b886507020e5c0f1815f01b22e2a00ac025002a13340df401581ce0494090800b002a105c1d785dd102204a405784dd01d6212c06881cd20b503ae0048f4b01a206d2073c1250242002c00a8417075e033e0ac84c51095019e02b8121004a0494067815500d23d2c03380cf02aa06c4012812101ce4a9413191210312416a073c12500ae033c0aa806901d2056401286aa819f015c012802901d2033c053c121004a098c0734067a4c2011a02fce2308c63cc200ec1250242019c0ac80a702aa02dc2d38057029e00bc057808901d203ac22c801d00be06bc01281b102423d2c95291210162062409881811e1903ae0338159004a057426481be81130494043c15500d1019e04385fb024a048405b859d00ae019c04480e704ba105c0e2804304e1039e092812100ce02bc0d8802506d2028401c4089810e015c2fd859d0111033e0c781c2811304940908067038a0224014825d082e072c9cb8174811304fc090812501d2075c01f805f001e105c3e8408780ae04940438089015e033c07480e6819f04842d3802501da229402b80890b3a04942fe802904ba105c0d181cb02ea0ca448240898242049403340878242015c092806700ae009404381510111028689081f8811303a409080b70b3a009409280a107ba4a948908088814303a40908125082e453411682550141021e0578125012e015c09080b70152009409290410662410c74090451f6245340cf824080af04840c880b70bea06c4012812500ae03a40438079015e0aac0a29271019e039e04b8e74810f06442fa805701d20aac09080b703620094092816702aa05143088087015e09b4067c28b18262e2c1a880fc80af04840c885a7004a03b445281250362015c0ac80a702aa02dc2fa80a91096033c7a5905f20b603ac11c80e723ea096c14583d30ca60222075c025024203c4082831e819f048405b84c7019d039e0928121004a06c40ac80a702aa02dc0548f4b20b608e40df85a5035607e405740a78b4e167420b84c5001a00249544057832204842ce812500ae088c089825d082e072c0ba800b022a04fc08381f30b69015e0d88025091501262da8172804b04940128159009203ac0688112804b009402b81550406169c0758049024a0644034d05320360d5470140578406169c0758049024a01b4014402582e2029c02b815d0a96039c092806d0be217d41558069004a02bc08f815509e60d1c82d826d20be1994113411f81ce049403685f50be2184402480eb02420f141238665029202a418c80971cea0984492824b1f1500960ae80e7014e049403685f50be20124075816d03a6055408f80250293091c155900f029239ea012c04901d6049412381210152039c1558319033a009491b8fb0833b37dc6d3814986060a5c25f8c36823f03ac0248125023e091a034c0a7024a01b42fa80e701d601a42d3814882e301240758125057605547a540df847606ea053c04901d6049405381d502aa0674057805702ba152c06f84f303ca416a06fc1d502aa0674057805702ba05c426386db068e07ac0fc84c901bd07e609081c083d707540aa805720b505c60ea8155033a02bc02b815d01d60794264817083cb039c0d7812103b606c4952936b0311076e337905283ab01240758028833b0124075814f00510646092806c80af4a94092812100220454743863c8093049423c859f040601240ac84c500ae153a0aec1251095012691c8125024204a405784790b3e080c90180490bba03ac0f5819104ae19bc0e6815d00120bfc0c191d11d75057609284790bba480c0909239025202bc075804903d6064412b859f040619bc0e6914d02ba38446918dd923a2) (ReplayFast.packedGroup 6 0x83a009d00d0192005c04d839b00060044027811d006603940ab8085023a40d4337803b1f120cd400983e1048600f201dc0c9029e0474124823f00b100ce027805708c602a433786712069000e08e80c9002e013412480031f0607f47c64003823a032400b809b02b6002403d8033010e015c22d827300c2000c3a94033823a032400b804d0492090c22d814f015e0e6c027848700660394338808501a609f401d8fb280c347549359010809b03240a780af002e0474040803d00c20132043c2cd08ea4812019d00d206a170422d80c9029e0474312866f0066121c7c480e5049208fc0428059807a102c7d7403b86423eac2f4805904fa0d0415f4013a01a3ebc01d8012810b3a0c73f83211cf5015e71d8e3f064238d2026c057009900a6014839a8003000473480e11a0901e600b800a80ef111c0b540738bae07da032c14f000e310c85181b280971a5442140498be201b40a5800725fe489402485f1009601b42238913076e46b2025c1bd02ce093c03c90672abe0dc2024c5f100da001c0ee85f100da4bfc91280492abe419c04582f904a2001c07b80f5012a01940f840498be201b406b804725fe001c0a5818d00e608642ea810d2526086c025804880e717c4003807307ee196c419825080e717c4036808b095501c60c983a307c20c7a037c14b240501a6104914f06ad019e0038140805301340b7802880af015c07f80b880c300f40bc839a80bf04e4656813516210136778804d1dd9015e0148185073501361908ef480873bbc22e8f02808302dc305402980523ae201ec03d1fb5005e00b8007078e005c003814b0012053c3088043004a001c07284730239005e026814b000e053c023802f0082184408e8017243a0ce40e78ef1206a0dcc09b81a68083052c003814f03da01040048025098a0172026c14b000e0024012804d00ae13140f6805d882e167c2f2854e80af052c003809b00ae1844008804f037a4a9427f40578296053c30880470c260dc430a803c809b052c003814f008703dc90e8041800e188a012c007004900f67e883211fbd00e60f691a703d1000e38f8002806b02c43f292f5254a469c098831e805b00b4056875100e100ae97a84d5122500a675e83211d6d009e8288029004e40f41909018804f025c01390488053002c7a484d31d8200bc01484d1008605b40b7818520c23bec7f2915d049202e47ca82e1006e172c07c81108053414404b9049004e380417a903c804f0554832402582b6026a00ad03d1c020cbc80c400d800e026a005c029001600340218025082e167c00388c700f2011c00e8015254a02c401391271142085488480e50ffe018418d81c9046d009e005800d00860094463801d01624a94003820b03de042c014818d00f2011c8a6903320863e2c0138275026e02141a080ee805300940068079012e011a012c01d004a0c0c06e40258176003403c80af000e003400e800b008601e4079805d011e00941218fdd1e7e07ec0c28179004f3aec9478ef2804b001c079800d03f6007400a8079004e009410a865b053209140ff8ef2804b0094005800d008601e400380f300ba023c0ec8015003a07ec95291a70c2654ec947804105920daa013c00d00f202ba012c00d00f200740fd800b0086001c079805d011e1a8c012821506b20a649054025800e122c08b4015a1ca002c006872b03f60074012928f00f202bc93880b30162003403c800b008600540d4872b03f60074012928f24e20cdc0578007061e0b2c7d880270cd60a5409181971809009e00680790016010c00a8337015e001c01e830f016a0b2c7d883e10cd6048c6454025801a04bc005401d800e0692007c6f1298a0dc2006c00701ee002c0f6812d017607a2005c00702d6001c08b800d0016003c0728213002216ac054806f0ce24394497400f801a003c740400d8016001c00680af02d6030c0c992710195003e00380c900da009400e800f043a03142f882ab1cea0a24618866b2089009600e800720650076062800701ea01e4026400f818a003c00e8025054e3eaa012c0071f5d0076003801d019201e400387b6803b001c07a400f800e03240078fb0802b0184196400d800e01e40b5400b8192001e005801502420494003872b008610d420b800d2212009a006c00b0242001c3958129015e10d4092801502aa003404b8532801b0074003c00b002a00940908125000e05540088079015e003401c802b013e040a006c125005243940064029824a003e2fa806c801b049400580070286055403c80af02420044074802505560034007401f807a210a007c14505160c9c5c1809706610036003800b0286055403c80af01a203a40928e7511e6064c0c3817b1d62088401f84bf017d001e00a800700ee0282003c00d001604840318006801b002c074800f01b20032007c625004a01a47298e932056024c13b8463006a171408780a4801b007c00a400b802a048409280730016003c0aa801f024a048400a80730016003c006806d016e055482d400f82260044073400d801600a4044800b80e60054092800b0ba617640638155004d002e039802501da0054090812504ba105c006800b114a4e342d3800f02aa01b4013c05f00ae019a007c549218e031a005c1250242105c005800f04ba00540d180cf02ea072c04380a7004e07cc08340a78242)) (q (ReplayFast.packedGroup 6 0x3d406d81188027001c00280f701ea153400483d5064a006a004c065042a001c00280f501b6004c01680088027019408c884c8013019405780050002003c001800d028e059400480fb002605dc77140139b7619ac02f400d80220062002c0050026449c072800d008a0682006c0070006001422180d50a8e003c0ee80130fca4a3c03e912708ee0ea408c843b040e4a94045800d024e529423f8065015e00249d38017241602cc35180150cc6012c82c401782020f941b6826905c60cea009c003000a020c03e808b001a1bc400983f6800b000c00381dd002e019405780050012000c0458001001e19cc207401d829606ca002c009209e19ac0028003011600040078065081e02ba002c009209e19ac0078065036e007402281ff000a3bd200ec16500be3bd200bc00300fa2282002d28f0fc900060008f410006009400b801d003e00142e7808d01ca01fc0204017802e000c0458dc8803b0004002876d1e81000603280050bfe00840008003015e190c04580090ce600740078b73090a2a6a010c007004e03da000c0090ce6007c148801d000a003c00180650116020c01480e5026600847a28e230d723c449459309000209ac01182a102ca3c6c02d8ed08053000c04580090ce63ce45b740218006001c2ff8028803f001400180250056022c2e7921500ca01f49d38021003a003c00f928f02ca058c16792410665007e03280050006009401580af0116173c90a84430cb6008400e801f016500ae0018025011600847928003004a00ac21c82328057001c001802982961112012c0171b910086010865b00ca00740db833d002e003c00380251ea600a454d8a9715160f2c339893880530084032801d036e00a409b80b08053003c00b801d067a008403281b7289a00960e382eb0332210a010c06506e2046400b800300fa372200bc003000e0774003806b01ea008406d8017004a00a4003806b01ea001401080db277e3d12012c065015e003c0ff8ed0804300a4003806b01ea0014012801701ee0254007806501c600ac0578021133209e2010c00701ea003c07b809501c600cc00380f700de173c2f3861900420124017403387aa173ca8182a904ce02ec31d402b802e000c0a5802a805f18dc05e8638805b04641b5402b800e01ac07a800f01ee0254071800300ca111c057821507220dac0ca4029800e01ac096800700d603dc0148004804b001c03580f7000a0094013c027005301bc08e4027800e04b2012c065015e00142e7801723ee3b440be8f24802f01ac00280030296005a010c00701ee01bc04e811c8037486c1544017800e000c0ee80070416045c07a80f7012a003c9f1854d00ca059402284dd0db21bc2002c00b1e7e001400b801b004205fc7684021800a372200dc005002e001c07b80f50016153400882b10036062c6e4401b800e001407a80f7001600842a6820b000636ac7528055005a00cc7514005801200a400e801b09123d147a186711e86019405780270006022c003800b022e003c255865b09be111402280050de2034c97f8d048037007403280af001e006c585944f1a21006e001808b000e006c0124029804e3982002cb6f153600a4066800480532a6c5aa85b116e5009e032800b000e03940ec8047018a000c0458027004a001c105800f15364b94a27868f00ea2dca013c00b000e03940ec8003011610ec38a80090152006e255801a804b00a40b0401b8cd619c47b540158d4602a402f81f500864162008c00701ea05a407b400f8402000a005c14b0005002600380091bea019407a8f3d01ee08f40bb81831de2153475c40098006052c0038009206a40cc00586b12079002e0038009206a000c222903300fa022c005903b001e0b5400a915309ae0fcc8df8eb91f1200dc01a86690cde40e40089036802b001c35e8fda801f001c005903b0cf2000c00484450bba003404580650d1a09ec0f3800f0c623f6a005c007001240d435b90328013002c001843b0011002e0038fdb0016001c7ed90330d7640ea005c0030116485c00390330d6a40f2004c00700123e240018445001a4034045801b04d609cc13a8e3b206e173c020847504160304a524009800e000c0518444800b171c13a82bd275a0812001c0090016000c0368005016e00aa009d121076e02ac17240098016000c0368005016e439403c8013000e00241278053001a1bc40d4824f002a0d6401781f4801300e4893803907e2002c0048005000601b42d38025004d00e6378800c804f02ac09581d0800b01e4001800500da169c00380130176121c9aa87ea8007002c0038013005e000a00bc00701ee019411e40138016005c01e8013001600ec2698065008e00e400381ed0212105c18e8026807b00ec01c800703da08d420b91090635004e01d914d0072004c12c800b09a6001c0f6815302120034378835903e9004e005803b09a600e411280128077002c26991a6804b009400540398016134c0038038806b170c034403380ee04b412592331cd20bcc26e40298cde19c47a74013800e004c00b81e1004a002426984c5234e01740df4013800e000a008c61900e5000e00980c90136053c08e802902b600fc0018011009e02bc33880348053026c0018011009e03240a780af0012056c00b811d0052004c33880a908c200cc0728056806701ec07992350132) (q (ReplayFast.packedGroup 3 0x1407a800f001203dc04a93e300060034018800b001a00c400183db000e001407a80f7012a003c00480e300a24f8c9e881dd03fe210c288814b037217b476e400d80ca02bc003800501ea03dc04a800f00124f8c00080030686002e0a582168013000c0a58007000a03d406d800902320032004c00b0012001c00280f500ca0a740088067008d0036003800b0012085400280f700ca21ac318800d0479002e0048215000e001407b800300ca002c00a8371045254144358267002602442e7863b08fa111a009c01300120854032801506e221ac1c2800b000e001400180af04f2111c00384d70dc206ca00ac007000a) (ReplayFast.packedGroup 2 0x65015e0004004806300090006002865b042a000c0a58009000a001c000812d009206ca000c00300fa022c003814b0416045c00580ab00124a94000800f00ca083c09d92f509ba070417780711fc1002e00380032242449c00e4009800602ec1154005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33516 : (runProg 6 (evenMask 217) (s33516,get4 s33516 0) p33516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h35 h60 h63 h64 h72 h78 h80 h88 h99 h103 h106 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3831,Z7723,(R u1 Z3 1)⟩,⟨Z901,(R Z4947 u20 20),Z901,Z901⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u60 Z2633 60),(R (R Z6854 u35 35) u99 99),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u72 Z179 72),Z4203,Z7819,(R u72 Z179 72)⟩,⟨Z1138,Z5045,Z1138,Z1138⟩,⟨(R Z1972 u110 110),Z5653,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u60 Z2961 60),(R (R Z7138 u35 35) u99 99),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4374,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,Z5280,Z1357,Z1357⟩,⟨(R Z2240 u99 99),(R (R Z5792 u103 103) u120 120),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3320,Z7373,Z3320,Z3320⟩⟩,⟨⟨Z575,(R Z4540 u120 120),Z575,Z575⟩,⟨(R u93 Z1484 93),Z5421,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2459 u64 64),(R (R Z6584 u35 35) u99 99),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3593,(R Z7521 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,Z7745,(R u65 Z30 65)⟩,⟨(R Z958 u20 20),Z4968,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1832,Z5549,Z1832,Z1832⟩,⟨(R u113 Z2720 113),(R Z6936 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4239 u120 120),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1191,Z5210,Z1191,Z1191⟩,⟨Z2041,(R Z5676 u120 120),Z2041,Z2041⟩,⟨(R (R Z3047 u124 124) u127 127),Z7183,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z497 78),Z4415,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1391,(R Z5318 u20 20),Z1391,Z1391⟩,⟨Z2273,Z6000,Z2273,Z2273⟩,⟨Z3378,(R Z7421 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z599,Z4599,Z599,Z599⟩,⟨(R u29 Z1507 29),Z5443,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2508 113),(R Z6697 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3658,(R Z7565 u64 64),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R (R Z7776 u35 35) u99 99),(R u65 Z64 65)⟩,⟨Z1019,Z4989,Z1019,Z1019⟩,⟨Z1863,Z5587,Z1863,Z1863⟩,⟨(R Z2786 u120 120),(R (R Z7004 u35 35) u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4296 u20 20),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),Z5230,(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5715,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7263 u35 35) u99 99),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z539,(R Z4455 u120 120),Z539,Z539⟩,⟨Z1416,(R (R Z5348 u20 20) u120 120),Z1416,Z1416⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z6316 u35 35) u80 80) u99 99),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3464,(R (R (R Z7455 u35 35) u80 80) u99 99),Z3464,Z3464⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),Z4674,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u110 110)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5465 u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2525 49),Z6774,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3719,Z7614,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4099,(R (R Z7794 u35 35) u99 99),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),Z5012,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5612,Z1940,Z1940⟩,⟨Z2841,(R (R (R Z7073 u35 35) u80 80) u99 99),Z2841,Z2841⟩⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨Z1327,(R Z5254 u120 120),Z1327,Z1327⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5753 u103 103),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R Z3209 u110 110),Z7330,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z559,(R Z4499 u120 120),Z559,Z559⟩,⟨Z1451,(R (R Z5378 u20 20) u120 120),Z1451,Z1451⟩,⟨(R u45 Z2393 45),Z6432,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3505,(R (R Z7473 u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z784,Z4925,Z784,Z784⟩,⟨(R u24 Z1623 24),Z5497,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2558 113),(R (R Z6830 u35 35) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3765,(R (R Z7700 u35 35) u99 99),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7731 u64 64),(R u1 Z18 1)⟩,⟨(R Z907 u20 20),Z4953,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1735,Z5532,Z1735,Z1735⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6862 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z185 72),Z4212,(R Z7829 u64 64),(R u72 Z185 72)⟩,⟨(R Z1143 u88 88),(R Z5193 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,Z5658,Z1987,Z1987⟩,⟨Z2990,(R (R (R Z7144 u35 35) u64 64) u99 99),Z2990,Z2990⟩⟩,⟨⟨(R Z455 u77 77),Z4384,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1368,(R Z5287 u103 103),Z1368,Z1368⟩,⟨(R u60 Z2248 60),Z5805,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3331,Z7381,Z3331,Z3331⟩⟩,⟨⟨Z579,(R Z4558 u103 103),Z579,Z579⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2467,(R (R (R Z6600 u35 35) u64 64) u99 99),Z2467,Z2467⟩,⟨Z3614,(R (R Z7531 u35 35) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3884,Z7754,Z35⟩,⟨Z967,Z4973,Z967,Z967⟩,⟨Z1836,(R Z5555 u120 120),Z1836,Z1836⟩,⟨Z2748,Z6948,Z2748,Z2748⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4254 u20 20),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1196 u88 88),(R Z5214 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2053 u8 8),(R (R Z5683 u103 103) u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z3051 u127 127),(R Z7195 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4428,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1396,(R Z5325 u20 20),Z1396,Z1396⟩,⟨(R u106 Z2281 106),Z6048,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3390,(R Z7437 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z606,(R Z4606 u120 120),Z606,Z606⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5448,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2512 113),Z6748,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3675,(R Z7587 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R (R Z7780 u35 35) u99 99),(R u65 Z68 65)⟩,⟨Z1029,(R Z4994 u103 103),Z1029,Z1029⟩,⟨(R Z1867 u99 99),Z5593,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2797,Z7009,Z2797,Z2797⟩⟩,⟨⟨Z315,Z4314,Z315,Z315⟩,⟨(R u29 Z1261 29),Z5236,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2166 106),(R Z5721 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7274,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z544,Z4476,Z544,Z544⟩,⟨(R u60 Z1423 60),(R (R Z5359 u20 20) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),(R Z6332 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3470,(R (R (R Z7459 u35 35) u80 80) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z729,Z4687,Z729,Z729⟩,⟨(R u29 Z1567 29),Z5471,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z6784 u35 35) u80 80) u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3735,(R Z7629 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4104,Z7798,(R Z139 u99 99)⟩,⟨Z1091,Z5019,Z1091,Z1091⟩,⟨Z1947,Z5619,Z1947,Z1947⟩,⟨(R u24 Z2847 24),(R (R Z7086 u35 35) u99 99),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 Z386 72),Z4346,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1333,(R Z5260 u103 103),Z1333,Z1333⟩,⟨(R Z2211 u35 35),(R Z5762 u103 103),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7349,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z563,Z4515,Z563,Z563⟩,⟨(R Z1461 u124 124),(R (R Z5386 u20 20) u120 120),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2397 45),Z6520,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3546,(R (R Z7478 u64 64) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4929 u103 103),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5510,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2579 49),(R Z6838 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3794,Z7705,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R (R Z7735 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z926,Z4957,Z926,Z926⟩,⟨(R u106 Z1753 106),Z5537,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2679 u120 120) u124 124),Z6866,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z194,Z4219,(R Z7836 u64 64),Z194⟩,⟨Z1148,(R Z5198 u20 20),Z1148,Z1148⟩,⟨(R Z2003 u35 35),(R Z5664 u103 103),(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7157 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4399,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1380,(R Z5299 u120 120),Z1380,Z1380⟩,⟨(R u60 Z2252 60),(R (R Z5824 u103 103) u120 120),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3341,(R (R (R Z7402 u35 35) u80 80) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z583,Z4571,Z583,Z583⟩,⟨(R u93 Z1495 93),Z5432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6620,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3619,(R (R Z7535 u35 35) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R Z7767 u64 64),(R u1 Z40 1)⟩,⟨Z980,Z4979,Z980,Z980⟩,⟨Z1855,(R (R Z5562 u103 103) u120 120),Z1855,Z1855⟩,⟨Z2757,Z6987,Z2757,Z2757⟩⟩,⟨⟨(R u78 Z282 78),(R Z4262 u20 20),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1200,Z5220,Z1200,Z1200⟩,⟨Z2067,(R Z5698 u120 120),Z2067,Z2067⟩,⟨(R u60 Z3060 60),(R (R Z7239 u35 35) u99 99),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z513,Z4435,Z513,Z513⟩,⟨Z1407,(R (R Z5332 u20 20) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z6136 u35 35) u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3424,(R (R (R Z7444 u35 35) u80 80) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z613 u80 80),Z4615,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1533 93),Z5454,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2516 113),Z6757,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3684,(R (R Z7598 u35 35) u99 99),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z88,Z4080,(R (R Z7785 u35 35) u99 99),Z88⟩,⟨(R Z1036 u88 88),Z5000,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1873 45),Z5599,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u63 Z2805 63),(R Z7021 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z323 u8 8),Z4322,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1293 93),Z5242,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2176 106),(R (R Z5728 u103 103) u120 120),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R (R Z7298 u35 35) u80 80) u99 99),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z548,Z4490,Z548,Z548⟩,⟨(R u60 Z1432 60),(R Z5367 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2331 45),Z6364,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R Z7463 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z748,Z4704,Z748,Z748⟩,⟨(R u93 Z1581 93),(R Z5477 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),(R Z6789 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3756,(R (R Z7688 u35 35) u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4116,Z7804,(R (R Z164 u8 8) u20 20)⟩,⟨Z1102,(R Z5025 u120 120),Z1102,Z1102⟩,⟨Z1954,(R Z5626 u103 103),Z1954,Z1954⟩,⟨(R u24 Z2856 24),Z7097,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4352,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1347,Z5266,Z1347,Z1347⟩,⟨(R Z2215 u35 35),Z5774,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z7362 u35 35) u99 99),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z567,(R Z4524 u103 103),Z567,Z567⟩,⟨(R Z1465 u124 124),(R Z5403 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2421 109),(R (R Z6536 u35 35) u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3564,(R Z7484 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4935,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5515,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z6843,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3813,Z7710,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R (R Z7739 u35 35) u99 99),(R u65 Z26 65)⟩,⟨Z933,(R Z4962 u120 120),Z933,Z933⟩,⟨Z1818,(R Z5543 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R Z6877 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4231,(R Z7845 u64 64),(R u65 Z227 65)⟩,⟨Z1161,(R Z5203 u20 20),Z1161,Z1161⟩,⟨Z2033,Z5670,Z2033,Z2033⟩,⟨(R u60 Z3009 60),(R Z7169 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4406 u120 120),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1384,(R Z5308 u120 120),Z1384,Z1384⟩,⟨(R u60 Z2262 60),(R Z5853 u120 120),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3357,(R Z7413 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z590,Z4584,Z590,Z590⟩,⟨(R u29 Z1501 29),Z5437,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2495 49),Z6656,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3635,Z7546,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R (R Z7772 u35 35) u99 99),(R u1 Z44 1)⟩,⟨Z986,(R Z4983 u103 103),Z986,Z986⟩,⟨Z1859,Z5575,Z1859,Z1859⟩,⟨(R Z2782 u120 120),Z6996,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4276 u20 20),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u24 Z1216 24),Z5225,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5709 u103 103),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z3067 60),(R (R Z7257 u35 35) u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z522,Z4450,Z522,Z522⟩,⟨Z1411,(R Z5340 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R (R Z6200 u35 35) u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3439,(R Z7448 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4635 u103 103) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u113 Z2521 113),(R Z6764 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3703,(R (R (R Z7604 u35 35) u64 64) u99 99),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4088,(R (R Z7789 u35 35) u99 99),(R u1 Z100 1)⟩,⟨(R Z1041 u88 88),Z5006,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5604 u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7055,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z4331,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1315,Z5249,Z1315,Z1315⟩,⟨(R (R u106 Z2183 106) u110 110),Z5741,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z3195,(R Z7305 u80 80),Z3195,Z3195⟩⟩,⟨⟨Z555,Z4495,Z555,Z555⟩,⟨Z1444,(R Z5373 u20 20),Z1444,Z1444⟩,⟨(R u45 Z2383 45),Z6388,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3498,(R Z7468 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4921 u20 20),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5484 u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),Z6799,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3761,(R Z7696 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4195,(R Z7811 u64 64),(R u72 Z172 72)⟩,⟨Z1120,(R (R Z5032 u103 103) u120 120),Z1120,Z1120⟩,⟨Z1963,Z5641,Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R (R Z7119 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4362,Z406,Z406⟩,⟨Z1353,(R Z5273 u120 120),Z1353,Z1353⟩,⟨(R Z2236 u99 99),Z5781,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7367 u35 35) u99 99),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z571,Z4535,Z571,Z571⟩,⟨(R u29 Z1475 29),(R Z5410 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2450,Z6552,Z2450,Z2450⟩,⟨Z3575,Z7512,Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4942 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),(R (R Z6850 u35 35) u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3827,Z7716,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7724,(R u1 Z4 1)⟩,⟨Z903,(R (R Z4948 u20 20) u120 120),Z903,Z903⟩,⟨Z1725,Z5527,Z1725,Z1725⟩,⟨(R u60 Z2645 60),(R (R (R Z6855 u35 35) u64 64) u99 99),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z180 72),Z4206,Z7823,(R u72 Z180 72)⟩,⟨Z1139,(R Z5047 u120 120),Z1139,Z1139⟩,⟨(R Z1974 u110 110),Z5654,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u106 Z2978 106),(R (R Z7139 u35 35) u99 99),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4377,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1358,(R Z5281 u120 120),Z1358,Z1358⟩,⟨(R Z2241 u99 99),(R Z5794 u103 103),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3323,Z7375,Z3323,Z3323⟩⟩,⟨⟨Z576,Z4547,Z576,Z576⟩,⟨(R u93 Z1485 93),Z5422,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2460 u64 64),(R (R Z6588 u35 35) u99 99),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3595,(R (R Z7522 u35 35) u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7749,(R u65 Z31 65)⟩,⟨(R Z959 u20 20),Z4969,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1833,(R Z5551 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2726 113),(R (R (R Z6937 u35 35) u80 80) u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4246,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1192,Z5211,Z1192,Z1192⟩,⟨Z2042,Z5678,Z2042,Z2042⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7188 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4421,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,⟨Z1392,(R Z5321 u20 20),Z1392,Z1392⟩,⟨Z2275,Z6004,Z2275,Z2275⟩,⟨Z3382,(R Z7434 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z600,Z4602,Z600,Z600⟩,⟨(R u29 Z1509 29),Z5444,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3671,(R Z7566 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R (R Z7777 u35 35) u99 99),(R u65 Z65 65)⟩,⟨Z1023,Z4991,Z1023,Z1023⟩,⟨Z1864,Z5588,Z1864,Z1864⟩,⟨Z2787,(R (R Z7006 u35 35) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4298 u20 20) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1254,(R Z5231 u120 120),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R Z5717 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7268,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z541,Z4462,Z541,Z541⟩,⟨(R u60 Z1417 60),(R Z5353 u20 20),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R Z6320 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3465,(R (R (R Z7456 u35 35) u80 80) u99 99),Z3465,Z3465⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),Z4675,(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z721 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1564 29),Z5467,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z6775,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3722,Z7615,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R (R (R Z7795 u35 35) u64 64) u99 99),(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R Z5013 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z5613 u120 120),Z1943,Z1943⟩,⟨Z2843,(R Z7078 u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z352 u103 103),(R Z4338 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1328,Z5256,Z1328,Z1328⟩,⟨Z2189,Z5756,Z2189,Z2189⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7344 u35 35) u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z560,Z4506,Z560,Z560⟩,⟨Z1453,(R Z5380 u20 20),Z1453,Z1453⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6436,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3528,(R Z7474 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z787,Z4926,Z787,Z787⟩,⟨(R Z1629 u64 64),(R Z5499 u120 120),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2575,Z6832,Z2575,Z2575⟩,⟨Z3771,(R (R Z7702 u35 35) u99 99),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7732 u64 64),(R u65 Z19 65)⟩,⟨Z920,Z4954,Z920,Z920⟩,⟨(R Z1736 u42 42),Z5533,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2676 u120 120) u124 124),Z6863,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z186 72),Z4215,(R Z7832 u64 64),(R u72 Z186 72)⟩,⟨(R Z1144 u88 88),(R Z5194 u20 20),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1998 u35 35),(R Z5659 u120 120),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u106 Z2991 106),Z7148,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z459,Z4387,Z459,Z459⟩,⟨Z1369,(R (R Z5288 u103 103) u120 120),Z1369,Z1369⟩,⟨Z2249,(R Z5807 u120 120),Z2249,Z2249⟩,⟨Z3333,Z7388,Z3333,Z3333⟩⟩,⟨⟨Z580,(R Z4559 u103 103),Z580,Z580⟩,⟨(R u93 Z1490 93),(R Z5427 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2469,Z6608,Z2469,Z2469⟩,⟨Z3615,(R (R Z7532 u35 35) u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R Z7758 u64 64),(R u1 Z36 1)⟩,⟨Z968,Z4974,Z968,Z968⟩,⟨Z1837,Z5557,Z1837,Z1837⟩,⟨Z2749,Z6949,Z2749,Z2749⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4256 u20 20),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R Z1197 u88 88),Z5216,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2054 u8 8),Z5693,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u60 Z3054 60),(R Z7196 u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4431,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨Z1401,(R Z5327 u20 20),Z1401,Z1401⟩,⟨(R u106 Z2283 106),(R (R Z6068 u35 35) u99 99),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3413,(R Z7439 u80 80),Z3413,Z3413⟩⟩,⟨⟨Z607,(R Z4607 u120 120),Z607,Z607⟩,⟨(R u93 Z1530 93),Z5449,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2513 113),(R Z6749 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3677,(R (R Z7588 u35 35) u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R (R (R Z7781 u35 35) u64 64) u99 99),(R u65 Z69 65)⟩,⟨Z1030,Z4996,Z1030,Z1030⟩,⟨(R Z1868 u99 99),(R Z5594 u120 120),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u63 Z2801 63),Z7011,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z318,Z4315,Z318,Z318⟩,⟨(R u93 Z1281 93),Z5237,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2170 106),Z5723,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7279,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z545,Z4479,Z545,Z545⟩,⟨Z1425,(R Z5361 u20 20),Z1425,Z1425⟩,⟨(R u109 Z2323 109),(R Z6336 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3471,(R (R (R (R Z7460 u35 35) u64 64) u80 80) u99 99),Z3471,Z3471⟩⟩,⟨⟨Z745,(R Z4695 u120 120),Z745,Z745⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5473 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),(R Z6786 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3738,Z7630,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R Z4107 u120 120),Z7799,Z141⟩,⟨Z1095,(R Z5021 u103 103),Z1095,Z1095⟩,⟨Z1948,Z5620,Z1948,Z1948⟩,⟨(R u24 Z2850 24),Z7089,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u72 Z392 72),Z4347,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1342,Z5262,Z1342,Z1342⟩,⟨Z2212,(R Z5763 u103 103),Z2212,Z2212⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7351,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z564,Z4516,Z564,Z564⟩,⟨(R Z1462 u124 124),(R Z5388 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6524,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3547,(R Z7479 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R Z802 u8 8),Z4931,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R Z1654 u88 88),Z5511,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2586 49),(R (R Z6839 u35 35) u99 99),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3799,Z7706,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R (R Z7736 u35 35) u99 99),(R u65 Z23 65)⟩,⟨Z930,(R Z4958 u103 103),Z930,Z930⟩,⟨(R u106 Z1755 106),(R Z5538 u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2680 u120 120) u124 124),Z6869,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4220,(R Z7839 u64 64),(R u1 Z195 1)⟩,⟨(R u24 Z1154 24),(R Z5199 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7162 u64 64),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R u78 Z486 78),Z4402,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1381,Z5301,Z1381,Z1381⟩,⟨(R u60 Z2259 60),(R (R Z5828 u103 103) u120 120),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3351,(R Z7406 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z584,(R Z4575 u120 120),Z584,Z584⟩,⟨(R u93 Z1497 93),Z5433,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6624,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3620,(R (R Z7536 u35 35) u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R (R Z7769 u35 35) u99 99),(R u1 Z41 1)⟩,⟨Z983,Z4980,Z983,Z983⟩,⟨Z1856,(R Z5564 u103 103),Z1856,Z1856⟩,⟨Z2768,(R Z6991 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4266 u20 20),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u24 Z1203 24),Z5222,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u72 Z2069 72),Z5700,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u60 Z3061 60),Z7241,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z517,(R Z4438 u103 103),Z517,Z517⟩,⟨Z1408,(R Z5334 u20 20),Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6140,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3427,(R Z7445 u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z614 u80 80),Z4616,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5455,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2517 113),Z6758,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3689,(R (R Z7599 u35 35) u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4083,(R (R (R Z7786 u35 35) u64 64) u99 99),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z5002,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1880 45),(R Z5600 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u63 Z2807 63),(R Z7026 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z325 u8 8),Z4326,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1304,(R Z5243 u120 120),Z1304,Z1304⟩,⟨(R u106 Z2177 106),(R Z5730 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7300 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z550,Z4491,Z550,Z550⟩,⟨Z1440,(R Z5368 u20 20),Z1440,Z1440⟩,⟨(R u45 Z2332 45),(R (R Z6368 u35 35) u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,(R Z7464 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z750,(R Z4714 u120 120),Z750,Z750⟩,⟨(R u93 Z1582 93),Z5479,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R (R Z6792 u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3758,Z7689,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4190 u20 20),Z7806,(R Z165 u20 20)⟩,⟨(R u24 Z1107 24),Z5027,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1957,(R (R Z5628 u103 103) u120 120),Z1957,Z1957⟩,⟨(R u24 Z2859 24),Z7099,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4354 u120 120),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1348,Z5268,Z1348,Z1348⟩,⟨Z2219,(R Z5775 u120 120),Z2219,Z2219⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R Z7363 u35 35) u99 99),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z568,Z4531,Z568,Z568⟩,⟨(R u29 Z1468 29),(R (R Z5404 u20 20) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6540,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3566,(R (R Z7485 u64 64) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4937 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5516,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z6846,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3816,(R Z7711 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R (R (R Z7740 u35 35) u64 64) u99 99),(R u65 Z27 65)⟩,⟨Z934,Z4964,Z934,Z934⟩,⟨Z1829,Z5545,Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z6880 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4232,Z7849,(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5204 u20 20) u120 120),Z1167,Z1167⟩,⟨Z2035,(R Z5672 u103 103),Z2035,Z2035⟩,⟨(R u63 Z3018 63),(R Z7173 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u106 (R u78 Z492 78) 106),(R Z4407 u120 120),(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨Z1385,(R Z5313 u20 20),Z1385,Z1385⟩,⟨(R u106 Z2269 106),(R Z5858 u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3372,(R (R (R Z7414 u35 35) u80 80) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z591,(R Z4589 u103 103),Z591,Z591⟩,⟨(R u29 Z1502 29),Z5438,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z6676,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3639,Z7547,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R (R Z7773 u35 35) u99 99),(R u1 Z45 1)⟩,⟨Z988,Z4985,Z988,Z988⟩,⟨Z1860,(R Z5577 u120 120),Z1860,Z1860⟩,⟨(R Z2783 u120 120),(R (R Z7001 u35 35) u99 99),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4291 u20 20),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z5226,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2083,Z5711,Z2083,Z2083⟩,⟨(R u60 Z3068 60),(R (R Z7258 u35 35) u99 99),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z531,Z4451,Z531,Z531⟩,⟨Z1412,(R Z5341 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R Z6260 u35 35) u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3460,(R (R Z7452 u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4636 u103 103) u120 120),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1554 29),(R Z5460 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z6768,Z2522,Z2522⟩,⟨Z3706,Z7608,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4090 u103 103),(R (R (R Z7790 u35 35) u64 64) u99 99),(R u1 Z102 1)⟩,⟨Z1042,Z5007,Z1042,Z1042⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7064,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z332 72),Z4332,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1321,(R Z5250 u103 103),Z1321,Z1321⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5743 u120 120),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R Z3205 u110 110),(R (R Z7311 u35 35) u99 99),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z556,Z4496,Z556,Z556⟩,⟨Z1445,(R (R Z5374 u20 20) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2384 45),Z6396,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3500,(R Z7469 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4922,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1606,(R Z5486 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2555 113),Z6804,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3762,(R (R Z7697 u35 35) u99 99),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4196,Z7813,(R u72 Z173 72)⟩,⟨Z1127,(R Z5034 u103 103),Z1127,Z1127⟩,⟨Z1966,(R Z5643 u120 120),Z1966,Z1966⟩,⟨(R u113 Z2928 113),(R (R Z7128 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4363,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5275,Z1354,Z1354⟩,⟨(R Z2237 u99 99),(R Z5784 u120 120),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3317,(R (R Z7368 u35 35) u99 99),Z3317,Z3317⟩⟩,⟨⟨Z572,Z4536,Z572,Z572⟩,⟨(R u29 Z1477 29),(R (R Z5413 u20 20) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2453,(R (R Z6572 u35 35) u99 99),Z2453,Z2453⟩,⟨Z3578,(R (R Z7513 u35 35) u99 99),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4943 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5522,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6851 u35 35) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3828,(R Z7717 u64 64),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R Z7726 u64 64),(R u1 Z8 1)⟩,⟨(R Z905 u20 20),(R Z4950 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1731,(R Z5528 u120 120),Z1731,Z1731⟩,⟨(R Z2651 u20 20),Z6858,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z181,Z4210,(R Z7826 u64 64),Z181⟩,⟨Z1140,Z5049,Z1140,Z1140⟩,⟨(R Z1975 u110 110),(R Z5655 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2979,(R (R Z7140 u35 35) u99 99),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z446 65),Z4378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1359,Z5283,Z1359,Z1359⟩,⟨Z2242,Z5802,Z2242,Z2242⟩,⟨Z3325,Z7378,Z3325,Z3325⟩⟩,⟨⟨Z577,Z4555,Z577,Z577⟩,⟨(R u93 Z1486 93),(R Z5423 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2461 u64 64),(R (R Z6592 u35 35) u99 99),(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3596,Z7526,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,Z7751,(R u65 Z32 65)⟩,⟨(R Z960 u20 20),Z4970,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1834,Z5553,Z1834,Z1834⟩,⟨Z2734,(R Z6938 u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z270 u8 8),Z4247,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1193,Z5212,Z1193,Z1193⟩,⟨Z2044,(R Z5681 u103 103),Z2044,Z2044⟩,⟨(R Z3049 u124 124),(R Z7189 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z499,Z4422,Z499,Z499⟩,⟨Z1394,(R Z5322 u20 20),Z1394,Z1394⟩,⟨Z2277,Z6008,Z2277,Z2277⟩,⟨Z3384,(R (R (R Z7435 u35 35) u80 80) u99 99),Z3384,Z3384⟩⟩,⟨⟨Z601,Z4603,Z601,Z601⟩,⟨(R u93 Z1527 93),Z5445,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2510 113),(R (R Z6722 u35 35) u99 99),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3672,Z7580,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4070,(R (R Z7778 u35 35) u99 99),(R u65 Z66 65)⟩,⟨Z1024,Z4992,Z1024,Z1024⟩,⟨(R Z1865 u99 99),Z5589,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u63 Z2795 63),(R (R Z7007 u35 35) u99 99),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z300,(R (R Z4300 u20 20) u120 120),Z300,Z300⟩,⟨(R u29 Z1255 29),Z5233,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2164 106),Z5719,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7272,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z542,Z4463,Z542,Z542⟩,⟨Z1419,(R Z5357 u20 20),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6324 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3467,(R (R (R Z7457 u35 35) u80 80) u99 99),Z3467,Z3467⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),Z4676,(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u29 Z1565 29),Z5468,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R Z6779 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3724,(R Z7617 u64 64),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R (R (R Z7796 u35 35) u64 64) u99 99),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),Z5016,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,Z5615,Z1945,Z1945⟩,⟨(R u24 Z2844 24),Z7082,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4339 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1329,Z5258,Z1329,Z1329⟩,⟨Z2199,(R Z5757 u120 120),Z2199,Z2199⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7346,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z561,Z4507,Z561,Z561⟩,⟨Z1456,(R Z5384 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2395 45),(R (R Z6500 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3531,(R Z7475 u80 80),Z3531,Z3531⟩⟩,⟨⟨Z796,Z4927,Z796,Z796⟩,⟨Z1639,Z5501,Z1639,Z1639⟩,⟨(R u49 Z2576 49),Z6834,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3773,(R (R Z7703 u35 35) u99 99),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R (R Z7733 u35 35) u99 99),(R u65 Z20 65)⟩,⟨Z921,Z4955,Z921,Z921⟩,⟨(R Z1737 u42 42),(R Z5534 u103 103),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2677 u120 120),Z6864,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z187,Z4216,Z7833,Z187⟩,⟨(R Z1145 u88 88),(R Z5195 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2001,Z5661,Z2001,Z2001⟩,⟨(R Z2994 u124 124),Z7153,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z473,(R Z4390 u103 103),Z473,Z473⟩,⟨Z1370,(R Z5290 u103 103),Z1370,Z1370⟩,⟨(R u60 Z2250 60),Z5809,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3335,(R Z7391 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z581,(R Z4560 u103 103),Z581,Z581⟩,⟨(R u93 Z1492 93),Z5429,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2478,Z6612,Z2478,Z2478⟩,⟨Z3616,(R (R Z7533 u35 35) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,Z7759,(R u1 Z38 1)⟩,⟨Z972,(R Z4975 u120 120),Z972,Z972⟩,⟨Z1838,(R Z5560 u103 103),Z1838,Z1838⟩,⟨Z2750,(R (R Z6950 u35 35) u99 99),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z276 72),(R Z4258 u20 20),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1198 u88 88),Z5217,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2055 u8 8),(R Z5694 u120 120),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z3055 60),(R Z7197 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4432,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨Z1404,(R Z5329 u20 20),Z1404,Z1404⟩,⟨Z2286,Z6084,Z2286,Z2286⟩,⟨Z3417,(R Z7440 u80 80),Z3417,Z3417⟩⟩,⟨⟨Z611,(R Z4608 u120 120),Z611,Z611⟩,⟨(R u93 Z1531 93),(R Z5450 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6753,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3680,Z7590,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R (R Z7782 u35 35) u99 99),(R u65 Z70 65)⟩,⟨Z1031,Z4997,Z1031,Z1031⟩,⟨(R Z1869 u99 99),Z5596,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u63 Z2802 63),Z7012,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z320,Z4318,Z320,Z320⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2171 106),(R Z5726 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3158,(R Z7286 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z546,(R Z4482 u103 103),Z546,Z546⟩,⟨(R u60 Z1426 60),(R Z5363 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2325 109),(R Z6344 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3472,(R Z7461 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z746,(R Z4696 u120 120),Z746,Z746⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5475,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2532 49),(R Z6787 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3739,(R Z7631 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z150,(R Z4108 u120 120),Z7801,Z150⟩,⟨(R u24 Z1096 24),Z5023,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1949,(R Z5621 u120 120),Z1949,Z1949⟩,⟨Z2852,Z7092,Z2852,Z2852⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4350,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1343,Z5263,Z1343,Z1343⟩,⟨(R Z2213 u35 35),(R (R Z5764 u103 103) u120 120),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3306,(R (R Z7353 u35 35) u99 99),Z3306,Z3306⟩⟩,⟨⟨Z565,Z4519,Z565,Z565⟩,⟨(R Z1463 u124 124),(R (R Z5392 u20 20) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2409 109),Z6525,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3548,(R Z7480 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4932,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z5512,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2588 49),Z6840,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3803,Z7707,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R (R Z7737 u35 35) u99 99),(R u65 Z24 65)⟩,⟨Z931,Z4960,Z931,Z931⟩,⟨(R u106 Z1756 106),Z5540,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2682 49),Z6874,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4223 u103 103),(R Z7841 u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1155 24),(R (R Z5200 u20 20) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2031,Z5667,Z2031,Z2031⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7166 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z488,Z4403,Z488,Z488⟩,⟨Z1382,(R Z5303 u120 120),Z1382,Z1382⟩,⟨Z2260,(R Z5830 u103 103),Z2260,Z2260⟩,⟨Z3352,(R (R Z7410 u64 64) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z585,(R Z4576 u120 120),Z585,Z585⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5434,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R Z2487 u80 80) u110 110),Z6636,(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,⟨Z3632,(R (R Z7537 u35 35) u99 99),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u20 20),(R (R Z7770 u35 35) u99 99),(R u1 Z42 1)⟩,⟨Z984,Z4981,Z984,Z984⟩,⟨Z1857,Z5572,Z1857,Z1857⟩,⟨Z2780,(R (R Z6992 u35 35) u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z285 72),(R Z4270 u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u24 Z1205 24),Z5223,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u72 Z2071 72),(R Z5703 u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z3062 60),Z7243,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z518,Z4446,Z518,Z518⟩,⟨Z1409,(R Z5335 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2299 45),Z6152,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3434,(R Z7446 u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z616 u80 80),(R Z4627 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5456 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2518 113),Z6759,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3690,(R (R Z7600 u35 35) u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R (R Z7787 u35 35) u99 99),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z5003,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),Z5602,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7039,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z328 72),Z4327,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1307,Z5247,Z1307,Z1307⟩,⟨(R u106 Z2178 106),Z5738,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7302 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z551,Z4492,Z551,Z551⟩,⟨Z1441,(R (R Z5369 u20 20) u120 120),Z1441,Z1441⟩,⟨(R u45 Z2337 45),Z6380,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,(R Z7466 u80 80),Z3493,Z3493⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4715 u120 120),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R Z5482 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z6796,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3759,Z7690,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R Z4191 u20 20),Z7808,(R (R Z166 u8 8) u20 20)⟩,⟨(R u24 Z1108 24),(R Z5030 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1960,(R Z5630 u103 103),Z1960,Z1960⟩,⟨(R Z2861 u64 64),Z7100,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4355 u120 120),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1349,(R Z5269 u103 103),Z1349,Z1349⟩,⟨Z2222,Z5777,Z2222,Z2222⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7364 u35 35) u99 99),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z569,Z4532,Z569,Z569⟩,⟨(R u29 Z1471 29),(R Z5406 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2435,Z6541,Z2435,Z2435⟩,⟨Z3572,Z7491,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4939 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5517 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6848 u35 35) u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3823,Z7713,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3878,Z7741,(R u65 Z28 65)⟩,⟨Z936,Z4966,Z936,Z936⟩,⟨Z1830,Z5546,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6925,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4234,(R Z7851 u64 64),(R Z244 u77 77)⟩,⟨Z1186,Z5208,Z1186,Z1186⟩,⟨Z2036,Z5674,Z2036,Z2036⟩,⟨Z3045,Z7177,Z3045,Z3045⟩⟩,⟨⟨(R u106 Z495 106),(R Z4408 u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1388,(R Z5316 u20 20),Z1388,Z1388⟩,⟨(R u106 Z2270 106),(R Z5864 u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3373,(R Z7415 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z593,(R Z4591 u103 103),Z593,Z593⟩,⟨(R u29 Z1504 29),(R Z5439 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),Z6693,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3641,(R Z7551 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R (R Z7774 u35 35) u99 99),(R u65 Z62 65)⟩,⟨Z1017,Z4986,Z1017,Z1017⟩,⟨Z1861,Z5579,Z1861,Z1861⟩,⟨(R Z2784 u120 120),(R (R Z7002 u35 35) u99 99),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4293 u20 20),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5227 u103 103),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨(R Z2107 u42 42),Z5712,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3072 60),(R (R Z7259 u35 35) u99 99),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z533,Z4452,Z533,Z533⟩,⟨Z1413,(R Z5346 u20 20),Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6276,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3462,(R (R (R Z7453 u35 35) u80 80) u99 99),Z3462,Z3462⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4643 u103 103),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z5462,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),(R (R Z6770 u35 35) u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3716,(R Z7611 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4091 u103 103),(R (R Z7792 u35 35) u99 99),(R u65 Z115 65)⟩,⟨(R u29 Z1044 29),(R Z5008 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,Z5608,Z1936,Z1936⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R Z7068 u80 80),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z334 72),Z4334,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1322,Z5252,Z1322,Z1322⟩,⟨(R (R u106 Z2185 106) u110 110),Z5745,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R Z3207 u110 110),Z7325,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z557,(R Z4497 u120 120),Z557,Z557⟩,⟨Z1447,(R Z5376 u20 20),Z1447,Z1447⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6416 u35 35) u99 99),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3501,(R Z7470 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z776 u77 77),Z4923,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1618,Z5494,Z1618,Z1618⟩,⟨(R u113 Z2556 113),(R Z6805 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3763,(R (R Z7698 u35 35) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4198,(R Z7814 u64 64),(R u72 Z174 72)⟩,⟨Z1128,Z5042,Z1128,Z1128⟩,⟨Z1969,Z5645,Z1969,Z1969⟩,⟨Z2946,Z7133,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z420 1),Z4364,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,(R Z5277 u103 103),Z1355,Z1355⟩,⟨Z2238,(R Z5790 u103 103),Z2238,Z2238⟩,⟨Z3318,Z7370,Z3318,Z3318⟩⟩,⟨⟨Z573,(R Z4538 u120 120),Z573,Z573⟩,⟨(R u29 Z1478 29),Z5418,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2456 u64 64),(R (R Z6576 u35 35) u99 99),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3589,Z7517,Z3589,Z3589⟩⟩,⟨⟨Z883,(R (R Z4944 u20 20) u103 103),Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5523,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2626 u99 99),(R (R Z6852 u35 35) u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3829,Z7718,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7729 u64 64),(R u1 Z12 1)⟩,⟨(R Z906 u20 20),Z4952,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1733 u42 42),Z5530,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2670,Z6859,Z2670,Z2670⟩⟩,⟨⟨(R u72 Z184 72),Z4211,Z7828,(R u72 Z184 72)⟩,⟨(R Z1142 u88 88),(R Z5052 u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u110 110),Z5657,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u106 Z2989 106),(R (R Z7142 u35 35) u99 99),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4380,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1360,(R Z5286 u103 103),Z1360,Z1360⟩,⟨Z2247,(R Z5803 u120 120),Z2247,Z2247⟩,⟨Z3327,Z7379,Z3327,Z3327⟩⟩,⟨⟨Z578,Z4556,Z578,Z578⟩,⟨(R u93 Z1488 93),Z5425,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2466,(R (R Z6596 u35 35) u99 99),Z2466,Z2466⟩,⟨Z3613,(R Z7530 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R Z7753 u64 64),(R u65 Z34 65)⟩,⟨Z962,(R Z4971 u103 103),Z962,Z962⟩,⟨Z1835,Z5554,Z1835,Z1835⟩,⟨Z2737,(R Z6941 u80 80),Z2737,Z2737⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z4248,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1195 u88 88),Z5213,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2047,(R Z5682 u103 103),Z2047,Z2047⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7191 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4427,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1395,(R (R Z5323 u20 20) u120 120),Z1395,Z1395⟩,⟨(R u106 Z2279 106),(R Z6044 u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3385,(R Z7436 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z605,Z4604,Z605,Z605⟩,⟨(R u93 Z1528 93),(R Z5446 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2511 113),(R (R Z6739 u35 35) u99 99),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3674,Z7581,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4071,(R (R Z7779 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z1025,Z4993,Z1025,Z1025⟩,⟨(R Z1866 u99 99),(R Z5590 u103 103),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u63 Z2796 63),(R (R (R Z7008 u35 35) u64 64) u99 99),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z314,(R Z4307 u20 20),Z314,Z314⟩,⟨(R u29 Z1260 29),Z5235,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u106 Z2165 106),Z5720,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7273,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z543,Z4471,Z543,Z543⟩,⟨(R u60 Z1420 60),(R Z5358 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R Z6328 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3469,(R (R (R Z7458 u35 35) u80 80) u99 99),Z3469,Z3469⟩⟩,⟨⟨Z724,(R Z4679 u120 120),Z724,Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5469 u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2529 49),(R Z6782 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3733,(R Z7626 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4103,Z7797,(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),(R Z5017 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R Z5617 u103 103),Z1946,Z1946⟩,⟨Z2846,Z7084,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z383 72),(R Z4340 u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨(R Z2210 u35 35),Z5759,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7348,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z562,Z4514,Z562,Z562⟩,⟨Z1460,(R Z5385 u20 20),Z1460,Z1460⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6508,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3545,(R Z7476 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4928,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1645,(R Z5504 u120 120),Z1645,Z1645⟩,⟨(R u49 Z2577 49),Z6835,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3793,(R (R (R Z7704 u35 35) u64 64) u99 99),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R Z7734 u35 35) u99 99),(R u65 Z21 65)⟩,⟨Z923,Z4956,Z923,Z923⟩,⟨(R u106 Z1749 106),Z5536,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2678 u124 124),Z6865,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z191,Z4218,Z7834,Z191⟩,⟨(R Z1147 u88 88),(R Z5196 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2002 u35 35),Z5663,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2999,Z7154,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u42 42),(R Z4391 u103 103),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1376,Z5298,Z1376,Z1376⟩,⟨Z2251,(R Z5812 u120 120),Z2251,Z2251⟩,⟨Z3339,(R Z7394 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z582,Z4567,Z582,Z582⟩,⟨(R u93 Z1493 93),Z5431,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u110 110),Z6616,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3618,(R (R Z7534 u35 35) u99 99),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R Z7765 u64 64),(R u1 Z39 1)⟩,⟨Z979,Z4977,Z979,Z979⟩,⟨(R Z1839 u35 35),(R Z5561 u103 103),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2754,Z6952,Z2754,Z2754⟩⟩,⟨⟨(R u72 Z277 72),(R Z4260 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1199 u88 88),(R Z5218 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2056 u8 8),Z5696,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3056 60),(R (R Z7206 u35 35) u99 99),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z512,Z4434,Z512,Z512⟩,⟨Z1406,(R Z5330 u20 20),Z1406,Z1406⟩,⟨(R Z2293 u124 124),Z6088,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3422,(R (R Z7443 u64 64) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z612 u80 80),Z4614,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5452,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2515 113),(R (R Z6755 u35 35) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3682,(R (R Z7597 u35 35) u99 99),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4079,(R (R Z7783 u35 35) u99 99),(R u65 Z71 65)⟩,⟨Z1035,(R Z4998 u120 120),Z1035,Z1035⟩,⟨Z1871,Z5598,Z1871,Z1871⟩,⟨(R u63 Z2804 63),Z7017,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z321 u8 8),Z4321,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5239 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2172 106),(R Z5727 u103 103),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7296 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z547,Z4489,Z547,Z547⟩,⟨(R u60 Z1429 60),(R Z5364 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6352,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3488,(R Z7462 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z747,Z4703,Z747,Z747⟩,⟨(R u93 Z1580 93),Z5476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),(R Z6788 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3741,(R Z7632 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4115,Z7803,(R (R Z162 u8 8) u20 20)⟩,⟨(R u24 Z1099 24),Z5024,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1950,Z5623,Z1950,Z1950⟩,⟨(R u24 Z2853 24),Z7093,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4351,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1346,(R Z5264 u120 120),Z1346,Z1346⟩,⟨(R Z2214 u35 35),(R Z5766 u103 103),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7360,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z566,(R Z4523 u103 103),Z566,Z566⟩,⟨(R Z1464 u124 124),(R (R (R Z5393 u20 20) u103 103) u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2412 109),Z6528,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3563,(R (R Z7482 u64 64) u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4933 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5513 u103 103),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6841,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3811,Z7708,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R (R Z7738 u35 35) u99 99),(R u65 Z25 65)⟩,⟨Z932,Z4961,Z932,Z932⟩,⟨Z1761,Z5542,Z1761,Z1761⟩,⟨(R Z2705 u61 61),Z6875,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4224 u103 103),(R Z7842 u64 64),(R u65 Z226 65)⟩,⟨(R u24 Z1158 24),(R Z5202 u20 20),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2032,(R Z5668 u120 120),Z2032,Z2032⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7168,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4405 u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨(R u60 Z2261 60),(R (R Z5833 u103 103) u120 120),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3353,(R Z7412 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z588,Z4583,Z588,Z588⟩,⟨Z1500,(R Z5435 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2493 49),Z6648,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3633,(R (R (R Z7538 u35 35) u64 64) u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4060 u20 20),(R (R Z7771 u35 35) u99 99),(R u1 Z43 1)⟩,⟨Z985,Z4982,Z985,Z985⟩,⟨Z1858,(R Z5573 u120 120),Z1858,Z1858⟩,⟨(R Z2781 u120 120),Z6994,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4272 u20 20),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u24 Z1210 24),Z5224,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u72 Z2074 72),Z5708,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z3066 60),(R (R Z7248 u35 35) u99 99),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z519,Z4447,Z519,Z519⟩,⟨Z1410,(R (R Z5336 u20 20) u120 120),Z1410,Z1410⟩,⟨(R u45 Z2301 45),Z6156,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3437,(R Z7447 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z617 u80 80),(R Z4631 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5458,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2519 113),Z6760,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3696,(R (R Z7601 u35 35) u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4087,(R (R Z7788 u35 35) u99 99),(R u1 Z99 1)⟩,⟨(R Z1040 u88 88),(R Z5004 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),Z5603,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7054,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u72 Z329 72),Z4330,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1311,Z5248,Z1311,Z1311⟩,⟨(R u106 Z2182 106),(R Z5739 u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3183 u61 61),(R Z7303 u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z554,Z4494,Z554,Z554⟩,⟨Z1442,(R Z5371 u20 20),Z1442,Z1442⟩,⟨Z2382,Z6384,Z2382,Z2382⟩,⟨Z3495,(R (R Z7467 u64 64) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4716 u120 120),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R Z5483 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R (R Z6797 u35 35) u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3760,Z7693,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4194,Z7809,(R (R Z167 u8 8) u20 20)⟩,⟨(R u24 Z1111 24),(R Z5031 u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1962,(R Z5639 u120 120),Z1962,Z1962⟩,⟨(R u49 Z2895 49),(R Z7106 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z4356 u120 120),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1351,Z5272,Z1351,Z1351⟩,⟨Z2225,(R Z5779 u120 120),Z2225,Z2225⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7365 u35 35) u99 99),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z570,Z4534,Z570,Z570⟩,⟨(R u29 Z1473 29),(R (R Z5408 u20 20) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2446,Z6548,Z2446,Z2446⟩,⟨Z3574,(R (R Z7492 u35 35) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4941 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R (R Z6849 u35 35) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3826,Z7714,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3879,Z7744,(R u65 Z29 65)⟩,⟨(R Z957 u20 20),Z4967,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1831,(R Z5547 u120 120),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6932 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4235,(R Z7852 u64 64),Z247⟩,⟨Z1187,Z5209,Z1187,Z1187⟩,⟨Z2038,Z5675,Z2038,Z2038⟩,⟨(R (R Z3046 u124 124) u127 127),Z7181,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u78 Z496 78),Z4414,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1390,(R Z5317 u20 20),Z1390,Z1390⟩,⟨(R u106 Z2272 106),(R (R Z5996 u35 35) u99 99),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3375,(R Z7419 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z594,(R Z4592 u103 103),Z594,Z594⟩,⟨(R u29 Z1505 29),Z5441,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z6696,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3654,(R Z7560 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R (R (R Z7775 u35 35) u64 64) u99 99),(R u65 Z63 65)⟩,⟨Z1018,(R Z4987 u120 120),Z1018,Z1018⟩,⟨Z1862,(R Z5582 u120 120),Z1862,Z1862⟩,⟨Z2785,(R (R Z7003 u35 35) u99 99),Z2785,Z2785⟩⟩,⟨⟨(R u78 Z290 78),(R Z4295 u20 20),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),Z5229,(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5713 u120 120),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7262 u35 35) u99 99),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z536,(R Z4454 u120 120),Z536,Z536⟩,⟨Z1414,(R Z5347 u20 20),Z1414,Z1414⟩,⟨(R u45 Z2306 45),(R Z6296 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3463,(R (R (R Z7454 u35 35) u80 80) u99 99),Z3463,Z3463⟩⟩,⟨⟨(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R Z4644 u103 103),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110),(R (R (R u78 (R Z719 u77 77) 78) u80 80) u110 110)⟩,⟨(R u29 Z1556 29),Z5464,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z6772,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3718,Z7613,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4092 u103 103),(R (R (R Z7793 u35 35) u64 64) u99 99),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),Z5010,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1937,(R Z5609 u103 103),Z1937,Z1937⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7069 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z340,Z4335,Z340,Z340⟩,⟨Z1323,Z5253,Z1323,Z1323⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5748 u120 120),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R Z3208 u110 110),Z7328,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z558,(R Z4498 u120 120),Z558,Z558⟩,⟨Z1450,(R Z5377 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2386 45),Z6420,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3503,(R Z7471 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z783,Z4924,Z783,Z783⟩,⟨(R u24 Z1620 24),(R Z5495 u120 120),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3764,(R (R Z7699 u35 35) u99 99),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4202,Z7818,(R u72 Z178 72)⟩,⟨Z1131,(R Z5043 u120 120),Z1131,Z1131⟩,⟨(R Z1971 u110 110),(R Z5648 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u60 Z2959 60),(R (R Z7137 u35 35) u99 99),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4370,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z5279,Z1356,Z1356⟩,⟨(R Z2239 u99 99),(R Z5791 u103 103),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3319,Z7372,Z3319,Z3319⟩⟩,⟨⟨Z574,(R Z4539 u120 120),Z574,Z574⟩,⟨(R (R u29 Z1483 29) u61 61),Z5420,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2458 u64 64),(R (R Z6580 u35 35) u99 99),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3591,Z7520,Z3591,Z3591⟩⟩,⟨⟨Z900,(R Z4946 u20 20),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R (R Z6853 u35 35) u99 99),Z2628,Z2628⟩,⟨Z3830,(R Z7722 u64 64),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33516 ok33516)
