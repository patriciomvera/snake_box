import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s32328 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 8633859947400709554314) (lf 112161863598126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 1062939682415673380) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 936838892513165334) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3408225) (lf 13490004103) (lf 13490004103)) (node (lf 11879702701) (lf 8855211861385427648542) (lf 11879702701) (lf 11879702701)) (node (lf 8117504253868195217548) (lf 1130538759554515012) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 972878686393663536) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 13423108168) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642742935) (lf 9298167919530025418806) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 8707610875103090622472) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 1071975472529522776) (lf 16175194345) (lf 16175194345))) (node (node (lf 1466531) (lf 954862087988478004) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 972862741059141644) (lf 12953575583) (lf 12953575583)) (node (lf 2056413) (lf 1044949472155336716) (lf 2056413) (lf 2056413)) (lf 206716105818200))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 138550545711156) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 1071947981182058534) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1107999867609726998) (lf 7315693605) (lf 7315693605))) (node (node (lf 3020005381) (lf 3309933) (lf 3020005381) (lf 3020005381)) (node (lf 16308936883) (lf 6641611587432091074604) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353741) (lf 138004280246376) (lf 132506252353741) (lf 132506252353741)) (node (lf 110016382146554406048989228) (lf 8707836077074692112432) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 47832447049751) (lf 15033720928) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 698134917183275016) (lf 499755) (lf 499755)) (node (lf 135804116164807) (lf 972891877848842248) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577896691) (lf 9076861052532334362712) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 1080969471201927232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 792718756098211854) (lf 12953526449) (lf 12953526449)) (node (lf 6241820749) (lf 936839991487938574) (lf 6241820749) (lf 6241820749)) (lf 16980484285))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 61026184060943) (lf 138551351017536) (lf 61026184060943) (lf 61026184060943)) (node (lf 7969930299079227113608) (lf 1062946279485440048) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 936856485638996004) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 101716973625493) (lf 963864884029276204) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1130534364192292972) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167084) (lf 1044953873154637912) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5972877333) (lf 89620801503262) (lf 5972877333) (lf 5972877333)) (node (lf 2056371) (lf 138002669043720) (lf 2056371) (lf 2056371)) (node (lf 5973401685) (lf 828743704692031500) (lf 5973401685) (lf 5973401685)) (lf 68727329169461)) (node (node (lf 12416508069) (lf 1080987066810892384) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 1130534357884059662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778327) (lf 1107999867072856078) (lf 778327) (lf 778327)) (lf 3162371))) (node (node (node (lf 4764917767) (lf 3457359) (lf 4764917767) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 15033172046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724082885) (lf 138004548485228) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 936845490656772134) (lf 16040911015) (lf 16040911015))) (node (node (lf 149536802717708) (lf 10940039198) (lf 149536802717708) (lf 149536802717708)) (node (lf 11437512784544503578646) (lf 963865983540903982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 117112149942421) (lf 828743704423596040) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192058031) (lf 1107999870696734788) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546511) (lf 1080958479508570156) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 1130484879725854732) (lf 16980091061) (lf 16980091061)) (node (lf 123709622493385) (lf 6494001588452941152268) (lf 123709622493385) (lf 123709622493385)) (lf 974935)) (node (node (lf 15637815433) (lf 95669054717996) (lf 15637815433) (lf 15637815433)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 15101321425) (lf 114361558532116) (lf 15101321425) (lf 15101321425)) (lf 3375377)))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 123156980039726) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745221) (lf 1130538757407031332) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 7969741119849947774998) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 7895990176750040891422) (lf 16174686383) (lf 16174686383)) (node (lf 8707854109071898083468) (lf 1130522267014070342) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 936856486444302384) (lf 16040943819) (lf 16040943819))) (node (node (lf 116558232961156) (lf 13690830915) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 9298167925027583557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 114361558433800) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507191877809) (lf 1071984268622545000) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773348923200854310916) (lf 900827140072210486) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 1062934733606715404) (lf 1581121) (lf 1581121)) (node (lf 2056415) (lf 1107999866938638348) (lf 2056415) (lf 2056415)) (lf 2056435))) (node (node (node (lf 1409359877) (lf 3424567) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884133) (lf 12214452278) (lf 130304812884133) (lf 130304812884133)) (node (lf 128106595147913) (lf 101166882185264) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 936839992964333604) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3375473) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929043885775664726162) (lf 7822203208151649861676) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 138004682899566) (lf 131956429430988) (lf 131956429430988)) (node (lf 139104127639725) (lf 9076861030542101807152) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118209782145171) (lf 16107462768) (lf 118209782145171) (lf 118209782145171)) (node (lf 11584834534455200006170) (lf 738675560167014408) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 122609976533143) (lf 1098992667415445512) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880243) (lf 9076897092324469669996) (lf 16577880243) (lf 16577880243))) (node (node (lf 10847144907794593103878) (lf 963880284506996808) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 882790748645785614) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 7969786151448175050766) (lf 15101305037) (lf 15101305037)) (lf 210014640521278))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 117661166649416) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8560262142083443753096) (lf 1098975076504469552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 972891879727890468) (lf 7986864231) (lf 7986864231))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322458773) (lf 810743595673223214) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 1108015261108060268) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298240007367613317292) (lf 1108013064030961768) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 153937533648916) (lf 810742501865848876) (lf 153937533648916) (lf 153937533648916)) (node (lf 9224227824150015983770) (lf 1130531058946473992) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973401673) (lf 8559955859918876213260) (lf 5973401673) (lf 5973401673)) (lf 134706483601589)) (node (node (lf 11879637129) (lf 1135039060579942512) (lf 11879637129) (lf 11879637129)) (node (lf 125907840344261) (lf 792718756500865044) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 828744804740546580) (lf 778271) (lf 778271)) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3424597) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 891820488761327684) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 936856485773213734) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1543675923) (lf 13087637548) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 7527091336166825705524) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704738771093) (lf 6493929528659879837704) (lf 134704738771093) (lf 134704738771093)) (node (lf 131957436268718) (lf 972891882009591878) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 8191210140077751713934) (lf 864786796906020910) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 747682759690207244) (lf 4362592311) (lf 4362592311)) (node (lf 123159866671304) (lf 7969786150348663422988) (lf 123159866671304) (lf 123159866671304)) (lf 135805995245751)) (node (node (lf 1044931881714614408) (lf 109962706092076) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217785703672605851654) (lf 1062934734277804054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1843421) (lf 1098979474081218580) (lf 1843421) (lf 1843421)) (lf 3522833)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 105565196386356) (lf 33538124849165) (lf 33538124849165)) (node (lf 12101460469257547055112) (lf 1130511269750145062) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 8929278100447367282850) (lf 8781442895090918227990) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607917) (lf 7896026205547059920926) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197523471) (lf 1071965573368102982) (lf 61028197523471) (lf 61028197523471)) (node (lf 1941613) (lf 8707755012281399296048) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 1597518) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298113886230101524552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 7305793433487435923464) (lf 135804250415315) (lf 135804250415315)) (node (lf 16175177905) (lf 1108015264664830060) (lf 16175177905) (lf 16175177905))) (node (node (lf 11611185285) (lf 918839888039215168) (lf 11611185285) (lf 11611185285)) (node (lf 1441187619047702576) (lf 1130537656284774412) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728667) (lf 828743704826249230) (lf 1728667) (lf 1728667)) (lf 1711436585663037500))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 131953610063926) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906181) (lf 891809493645049904) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 936845490522554404) (lf 16443613413) (lf 16443613413))) (node (node (lf 112161729912970) (lf 3277173) (lf 112161729912970) (lf 112161729912970)) (node (lf 11363716799950764670996) (lf 7896026213243641315372) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 5839167571) (lf 1130531064315183192) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091597) (lf 972886383511928902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 1130500272620437512) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061571222) (lf 9076770936559321677832) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8389566579)) (node (node (lf 11745419399) (lf 963882481382768716) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 114359612325902) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1107986672933322766) (lf 16980353229) (lf 16980353229)) (lf 16980385985))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 13690847308) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 107764488822852) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 1098992669294493732) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988614) (lf 3539325) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002839869819446395028) (lf 7896026214343152943150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 5460866824533992112136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584211023) (lf 936857587298123844) (lf 7584211023) (lf 7584211023))) (node (node (lf 253979) (lf 900827139401121836) (lf 253979) (lf 253979)) (node (lf 8389140541) (lf 1130534357481406472) (lf 8389140541) (lf 8389140541)) (node (lf 5973385289) (lf 828744804203675660) (lf 5973385289) (lf 5973385289)) (lf 134705544077493)) (node (node (lf 12416589989) (lf 105563719991326) (lf 12416589989) (lf 12416589989)) (node (lf 125907571875973) (lf 1130512368053829652) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 9002749779680795328532) (lf 1843297) (lf 1843297)) (lf 3416479))) (node (node (node (lf 13355835527) (lf 3490135) (lf 13355835527) (lf 13355835527)) (node (lf 4362477615) (lf 131955757547606) (lf 4362477615) (lf 4362477615)) (node (lf 114912724033677) (lf 972885282054144068) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 1071971071664439334) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 12080021539) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 9298167918430513791028) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002018649834406084) (lf 7969669054559328321544) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946281) (lf 1098992671576195142) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 15033958558) (lf 95668451000366) (lf 15033958558) (lf 15033958558)) (node (lf 4228309039) (lf 101164465217548) (lf 4228309039) (lf 4228309039)) (node (lf 761883) (lf 114361558466572) (lf 761883) (lf 761883)) (lf 135805928128694)) (node (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 792723704772952100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1843409) (lf 1044949472692207636) (lf 1843409) (lf 1843409)) (lf 3375385)))) (node (node (node (node (lf 1204363) (lf 3391789) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 116560312827956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119310502125765) (lf 138002669289510) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 1062950677196406806) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 954849988058923038) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879339913230) (lf 118761215164443) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129722466349) (lf 1071971072335527984) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5838725143) (lf 14228676692) (lf 5838725143) (lf 5838725143)) (node (lf 12953526453) (lf 9298113888429124780108) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881943) (lf 8707745983091911983112) (lf 122610110881943) (lf 122610110881943)) (node (lf 16174948529) (lf 8781695132953935151192) (lf 16174948529) (lf 16174948529))) (node (node (lf 15369281669) (lf 954868679756505152) (lf 15369281669) (lf 15369281669)) (node (lf 12953575601) (lf 738675560569667598) (lf 12953575601) (lf 12953575601)) (node (lf 1810525) (lf 8781325797102559870990) (lf 1810525) (lf 1810525)) (lf 16980549869))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 12885540928) (lf 1433647) (lf 1433647)) (node (lf 119311039013001) (lf 972874286937866288) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 9002803831672416895012) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239499) (lf 3424633) (lf 3154239499) (lf 3154239499)) (node (lf 134702322573477) (lf 7527172396562072010796) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1130538760896692312) (lf 16309215443) (lf 16309215443)) (node (lf 139104127590573) (lf 129756332228716) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870385950048390) (lf 878296495940796446) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564827) (lf 1130511267736879112) (lf 1564827) (lf 1564827)) (node (lf 1777753) (lf 936826797213990924) (lf 1777753) (lf 1777753)) (lf 8389566549)) (node (node (lf 100617059360903) (lf 116553870327875) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1044920335231418382) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 972891878251495438) (lf 6510338127) (lf 6510338127)) (lf 16913268928))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 131403384938639) (lf 131955086458956) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 16846028984) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 8707908128071660404772) (lf 15638257863) (lf 15638257863))) (node (node (lf 3288457225) (lf 3441023) (lf 3288457225) (lf 3288457225)) (node (lf 30239992635415) (lf 900815588220796974) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 8707493781512778776584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7449927759) (lf 1044949475913433156) (lf 7449927759) (lf 7449927759))) (node (node (lf 1269899) (lf 107213927071788) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 729161) (lf 936838891842076684) (lf 729161) (lf 729161)) (lf 1103514964915290292)) (node (node (lf 15637880997) (lf 116558836432926) (lf 15637880997) (lf 15637880997)) (node (lf 7822338331541218279556) (lf 792718756635082774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 193520556818524) (lf 8560081965106489327636) (lf 193520556818524) (lf 193520556818524)) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 1130533261996294212) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145189) (lf 9076861025044543668262) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8265042165009354391606) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 8707601867903835865096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662171696) (lf 9076770970644182138950) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 516143) (lf 891797947766325260) (lf 516143) (lf 516143)) (node (lf 12765570287955020955674) (lf 1107986672799105036) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 7986913385)) (node (node (lf 15772000427) (lf 98967723868206) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 891802896575283236) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 9076861015148939018260) (lf 1990885) (lf 1990885)) (lf 3359007))))) (node (node (node (node (node (lf 90119) (lf 3195173) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 11677581358) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 1130533259848810532) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 7969732112650693017622) (lf 1892547) (lf 1892547))) (node (node (lf 13490004101) (lf 3440993) (lf 13490004101) (lf 13490004101)) (node (lf 106114751783085) (lf 9297933719155262193694) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707800064226900869260) (lf 114362498113606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960235) (lf 1044936280431722544) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 7896107289032050409536) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 828759097586614280) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074449) (lf 1098997070293794904) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1351717) (lf 1080962874132160564) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1130522263121756172) (lf 12819292335) (lf 12819292335)) (node (lf 1810587) (lf 1062963870664851468) (lf 1810587) (lf 1810587)) (lf 206716105719896))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 105565330604086) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 1130534359494672422) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 8707908120375079010326) (lf 7852564549) (lf 7852564549))) (node (node (lf 5167751181) (lf 3211631) (lf 5167751181) (lf 5167751181)) (node (lf 12282388627) (lf 7379481350381815316524) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353737) (lf 129756331991148) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057873101) (lf 8781623053369664536624) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 84023517546408279781031942) (lf 15033172035) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516147) (lf 698136016694919176) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 1044949471886901256) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 9003074085033454960744) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 12953526449) (lf 1130500273023090702) (lf 12953526449) (lf 12953526449)) (node (lf 8389369941) (lf 828759097989267470) (lf 8389369941) (lf 8389369941)) (lf 9335178535360133824700))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 112163608428616) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 1130533260654116912) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 936857585150640164) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863667727) (lf 3219847) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 1008900880974069804) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 1099008061853302892) (lf 64327135158341) (lf 64327135158341)) (node (lf 8855504637150434525356) (lf 1098997068683182168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972877321) (lf 1008913529518686238) (lf 5972877321) (lf 5972877321)) (node (lf 1400987) (lf 972862740790706184) (lf 1400987) (lf 1400987)) (node (lf 6510288983) (lf 7231790286609372577804) (lf 6510288983) (lf 6510288983)) (lf 112434676543674628493180980)) (node (node (lf 11208532105) (lf 1080987068958376032) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115941660810297348) (lf 1130537656418992142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054815) (lf 8707836058382994440206) (lf 6376054815) (lf 6376054815)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 3490127) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 16107044942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 138004682702958) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781959) (lf 7969786164642314584102) (lf 16577781959) (lf 16577781959))) (node (node (lf 149536802717704) (lf 10603749406) (lf 149536802717704) (lf 149536802717704)) (node (lf 11437512780695877238806) (lf 8855401021365870575662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510599237781) (lf 936830095480487944) (lf 121510599237781) (lf 121510599237781)) (node (lf 131957436268774) (lf 8560262135479863541828) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12819095703) (lf 1080971124496269356) (lf 12819095703) (lf 12819095703)) (node (lf 16980091053) (lf 698140415009931276) (lf 16980091053) (lf 16980091053)) (node (lf 1008925627905638600) (lf 828753600296828940) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 974903)) (node (node (lf 15637880969) (lf 98967589650476) (lf 15637880969) (lf 15637880969)) (node (lf 47834058006599) (lf 114359612391446) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 972878684514615316) (lf 1843423) (lf 1843423)) (lf 3408145)))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 131953073193006) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 792724804284579878) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 828759098526138390) (lf 1925283) (lf 1925283))) (node (node (lf 80396297311661228071944203) (lf 3539297) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 132504104607919) (lf 9297942726354516951070) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028197556295) (lf 1044943975603830854) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 7969876242132420296752) (lf 16040943787) (lf 16040943787))) (node (node (lf 116560313360530) (lf 13691805772) (lf 116560313360530) (lf 116560313360530)) (node (lf 9076653869361651925142) (lf 1008916274136858696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 972878683709308936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 1099005866386817128) (lf 16175177961) (lf 16175177961))) (node (node (lf 10773348927598900822020) (lf 963877534855512118) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702576) (lf 1130533258238197772) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826971) (lf 8707836057283482812428) (lf 1826971) (lf 1826971)) (lf 2056427))) (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 116560447045686) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013061) (lf 138001058758704) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 828759099465662500) (lf 16443580645) (lf 16443580645))) (node (node (lf 94567463469188) (lf 3408241) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 8855220876281263800364) (lf 1482805) (lf 1482805)) (node (lf 131956429430984) (lf 138005085552756) (lf 131956429430984) (lf 131956429430984)) (node (lf 130307900154029) (lf 114362364133444) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985488007) (lf 16107044931) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 747682759421771784) (lf 1564861) (lf 1564861)) (node (lf 135804116066455) (lf 1107999866670202888) (lf 135804116066455) (lf 135804116066455)) (lf 16309182643)) (node (node (lf 10847144912192639614982) (lf 1008916278633300040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 581699) (lf 1130511268139532302) (lf 581699) (lf 581699)) (node (lf 16980386013) (lf 114361558482958) (lf 16980386013) (lf 16980386013)) (lf 210014103650366))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 123158724870216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1663051) (lf 1130537658700693552) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1044949473765949476) (lf 7449927751) (lf 7449927751))) (node (node (lf 86871016292486) (lf 3441021) (lf 86871016292486) (lf 86871016292486)) (node (lf 6936804533563976614036) (lf 7084369475098456277038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 1130538762238869612) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 1108015263054217324) (lf 1957999) (lf 1957999))) (node (node (lf 153937533648904) (lf 819749701120606252) (lf 153937533648904) (lf 153937533648904)) (node (lf 1548349) (lf 1062934733338279944) (lf 1548349) (lf 1548349)) (node (lf 729175) (lf 9002677717688710758412) (lf 729175) (lf 729175)) (lf 139104664461525)) (node (node (lf 12416508041) (lf 94568603549726) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 1130500273425743892) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 936831195797438484) (lf 15101321431) (lf 15101321431)) (lf 3318163))) (node (node (node (lf 13355786375) (lf 3490133) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 131955623329876) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886871693) (lf 1130512371275055172) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 936857585284857894) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 819754093462863924) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007206597) (lf 828744803935240200) (lf 134705007206597) (lf 134705007206597)) (node (lf 131957436235950) (lf 1044949476047650886) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 15101075615) (lf 900815593925050414) (lf 15101075615) (lf 15101075615)) (node (lf 4362592303) (lf 1130494775330652172) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 8707655913298387664908) (lf 778333) (lf 778333)) (lf 135805189939383)) (node (node (lf 1044936279761125512) (lf 112161729380396) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 98531217821732469624815622) (lf 1130534358420930582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272273) (lf 936856484565254164) (lf 15101272273) (lf 15101272273)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 109963242962996) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098123534344) (lf 891803996086911014) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1876069) (lf 891813891356016662) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 7896107270340352737310) (lf 16174817457) (lf 16174817457)) (node (lf 12322920488879339946054) (lf 1130534361642156102) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68726792478765) (lf 972891880533196848) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 3691175955) (lf 14227767331) (lf 3691175955) (lf 3691175955)) (node (lf 106115288719541) (lf 8265105225299742343240) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 936856483759947784) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507057660081) (lf 1099009164921700462) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15369347237) (lf 918841539252813888) (lf 15369347237) (lf 15369347237)) (node (lf 175926223028272) (lf 1130538755796418572) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 936830095883141134) (lf 2056395) (lf 2056395)) (lf 1711436585662906428))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 138550679928886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502109321) (lf 1130512369932877872) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 7969786163542802956324) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 8264961094718503436332) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1062968269717995608) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 1107994372333289542) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 819742003734659206) (lf 16912449603) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 2056381) (lf 101165472743432) (lf 2056381) (lf 2056381)) (node (lf 9076770979996205891734) (lf 8707908112678497615880) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7852679253)) (node (node (lf 15503581351) (lf 963882476215304259) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 138002669092878) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 936856484162600974) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16175079617))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971431) (lf 116561923440716) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 138001864130628) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 1107999868549251108) (lf 6912794663) (lf 6912794663))) (node (node (lf 783713206178758790) (lf 3359103) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 8264961095818015064110) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 5534653800828964536328) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584210991) (lf 7969885260326791331908) (lf 7584210991) (lf 7584210991))) (node (node (lf 221195) (lf 918828892922937388) (lf 221195) (lf 221195)) (node (lf 4094074925) (lf 1098963530357309448) (lf 4094074925) (lf 4094074925)) (node (lf 729173) (lf 936831195260567564) (lf 729173) (lf 729173)) (lf 1135041812513980628)) (node (node (lf 11879620745) (lf 109961766567966) (lf 11879620745) (lf 11879620745)) (node (lf 125908377247941) (lf 114359612375060) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348696) (lf 828759098391920660) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3359067) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446959) (lf 138552827412566) (lf 62126769446959) (lf 62126769446959)) (node (lf 121510062301325) (lf 1130522266879852612) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145191) (lf 1098992669428711462) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161207443) (lf 12080930868) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 864791189248278582) (lf 135802505339063) (lf 135802505339063)) (node (lf 8117540287063797563540) (lf 8707538817509052563464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129856946225) (lf 1107999870830952518) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15033958558) (lf 107214061289518) (lf 15033958558) (lf 15033958558)) (node (lf 4228309023) (lf 101165472776204) (lf 4228309023) (lf 4228309023)) (node (lf 778323) (lf 1044936278015803404) (lf 778323) (lf 778323)) (lf 1112522164304265398)) (node (node (lf 3154485291) (lf 123156845821996) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 1130500274499485732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 106994141370981130044981282) (lf 9002983966861419020308) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147973) (lf 1130522264866586662) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 936856484699471894) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 3691405331) (lf 963857187447881758) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644899552838074382) (lf 118761215713368) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 1098992670099800112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3691175943) (lf 14362632278) (lf 3691175943) (lf 3691175943)) (node (lf 105565532897460) (lf 1080981565829988430) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415303) (lf 936857583271591944) (lf 135804250415303) (lf 135804250415303)) (node (lf 8892402629997261095088) (lf 9003056061838852423768) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99517413499013) (lf 963875879145463872) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581247) (lf 1130493675953225742) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 6493992582353198022670) (lf 6510321749) (lf 6510321749)) (lf 16980549853))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349415) (lf 116561118134336) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 1130522265537675312) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 9076590807967389319204) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301723143) (lf 3449251) (lf 5301723143) (lf 5301723143)) (node (lf 134702322573461) (lf 900814488709169196) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 1062977065811017832) (lf 14430134419) (lf 14430134419)) (node (lf 130307497500845) (lf 130855843856494) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963870386419851398) (lf 783715955963707422) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 891797947497889800) (lf 2056383) (lf 2056383)) (node (lf 53332287348821) (lf 7969633027961332547596) (lf 53332287348821) (lf 53332287348821)) (lf 8389566517)) (node (node (lf 127005875364007) (lf 131952334995534) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 1130531059349127182) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 1044949472289554446) (lf 794719) (lf 794719)) (lf 138554573062336))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 131404458745999) (lf 138552156323916) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 138003206307928) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 9076861023945032040484) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288440841) (lf 3473791) (lf 3288440841) (lf 3288440841)) (node (lf 65424633159703) (lf 7896107279136445759534) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 936826796945555464) (lf 119311307530437) (lf 119311307530437)) (node (lf 7449731119) (lf 1062963874422947908) (lf 7449731119) (lf 7449731119))) (node (node (lf 1302559) (lf 954857689941966892) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 698136016963354636) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509781) (lf 7969732107153134878732) (lf 123709622509781) (lf 123709622509781)) (lf 9298262528114529304756)) (node (node (lf 15637717129) (lf 117658348077086) (lf 15637717129) (lf 15637717129)) (node (lf 8412634141899923931268) (lf 1130500273559961622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556818520) (lf 8707655917696434176020) (lf 193520556818520) (lf 193520556818520)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 6420241643651337650206) (lf 7583703085) (lf 7583703085)) (node (lf 130305886822541) (lf 1071964473856475204) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 882806693846089776) (lf 15638241481) (lf 15638241481))) (node (node (lf 3556941843) (lf 13087719478) (lf 3556941843) (lf 3556941843)) (node (lf 100617327796375) (lf 954863182198456374) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 6494001586253917896712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507192107241) (lf 9076861042636729712710) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1351843) (lf 1080959575597277230) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 1130512367516958732) (lf 516127) (lf 516127)) (node (lf 1827037) (lf 936856484028383244) (lf 1827037) (lf 1827037)) (lf 7986913369)) (node (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 1130512369127571492) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 9076897043945958047764) (lf 1876163) (lf 1876163)) (lf 3440927))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 116559910174766) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964745) (lf 1130534359360454692) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 9076536757075279380502) (lf 1892515) (lf 1892515))) (node (node (lf 109960357789828) (lf 3473761) (lf 109960357789828) (lf 109960357789828)) (node (lf 132503030849709) (lf 6641611579735509680158) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 138002669551686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 1071957878195994672) (lf 15906726091) (lf 15906726091))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 8265042170506912530496) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426781003847) (lf 936845488643506184) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194321) (lf 1108004269548552280) (lf 16175194321) (lf 16175194321))) (node (node (lf 10773132750418740527108) (lf 1135006073083625524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292319) (lf 1044920335097200652) (lf 12819292319) (lf 12819292319)) (node (lf 1827027) (lf 1071971069919608844) (lf 1827027) (lf 1827027)) (lf 206715971502168))) (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 109963377180726) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906183) (lf 1130537658029604902) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 9076861016248450646038) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887797121270128132100) (lf 3244399) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308953267) (lf 7527055302971760164908) (lf 16308953267) (lf 16308953267)) (node (lf 123159329734856) (lf 138004548681836) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507057873069) (lf 9076770958549554233392) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 698139315229851656) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 1062963870396416008) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662515) (lf 9076861061328427384936) (lf 16443662515) (lf 16443662515))) (node (node (lf 10846928735012479320070) (lf 109962102161480) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1581241) (lf 101165472792590) (lf 1581241) (lf 1581241)) (node (lf 8389369933) (lf 7231916388498450808846) (lf 8389369933) (lf 8389369933)) (lf 210014640652382))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 91276186993368266130636814) (lf 13422411848) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262138234951729288) (lf 1071953478740197424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274567) (lf 7969885242734605287460) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 3375485) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702591025301) (lf 8265096202707324796972) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 1130537662727225452) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298240007368015970476) (lf 1108004267937939544) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5972860937) (lf 783720904101576748) (lf 5972860937) (lf 5972860937)) (node (lf 2056363) (lf 1130522262853320712) (lf 2056363) (lf 2056363)) (node (lf 6510288983) (lf 936830095748923404) (lf 6510288983) (lf 6510288983)) (lf 139104664576213)) (node (node (lf 15637733541) (lf 1135030262339436640) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115943859833552900) (lf 1130538755930636302) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778319) (lf 9076861011850404134926) (lf 778319) (lf 778319)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3375445) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 16912449614) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 138005085356148) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 114361558679590) (lf 16577781927) (lf 16577781927))) (node (node (lf 149536802701320) (lf 13087522846) (lf 149536802701320) (lf 149536802701320)) (node (lf 11437512784544503480342) (lf 8855446057362144362542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704738771141) (lf 8707529810309797806088) (lf 134704738771141) (lf 134704738771141)) (node (lf 1080995317913796782) (lf 8707908145663846449220) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12819095695) (lf 1135001675037114412) (lf 12819095695) (lf 12819095695)) (node (lf 1135012671898681516) (lf 738675560435449868) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 123159866687700) (lf 7305703363693911605260) (lf 123159866687700) (lf 123159866687700)) (lf 7986667575)) (node (node (lf 828759099600830600) (lf 100067101294636) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687948871) (lf 1130522263792844822) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101305049) (lf 1062950677062189076) (lf 15101305049) (lf 15101305049)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 138550143057966) (lf 33538393350157) (lf 33538393350157)) (node (lf 57729259970569) (lf 1130500274633703462) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 936845489583030294) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 12953460909) (lf 7822230222052832739358) (lf 12953460909) (lf 12953460909)) (node (lf 43435743043599) (lf 1062958374113345606) (lf 43435743043599) (lf 43435743043599)) (node (lf 15772246187) (lf 936857585955946544) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087049461892) (lf 1335374) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 1080973869248528456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 1062950676256882696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507057856721) (lf 1108013065641574504) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274414894044026257412) (lf 1008913531129298998) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047702576) (lf 1071941932861472780) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1728715) (lf 8707908114877520871436) (lf 1728715) (lf 1728715)) (lf 2072701))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 6936768500368374268044) (lf 117659958689846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107132035269) (lf 882802294390292528) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7231916400593078714404) (lf 15638241477) (lf 15638241477))) (node (node (lf 112159649513604) (lf 3457393) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987297813) (lf 7896017206044386557996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 138005219770486) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057823949) (lf 972885284000301124) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532423) (lf 16107724912) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 1130494775062216712) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571270) (lf 8560262102494514708488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9224480056519836713138)) (node (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 891797947900542990) (lf 614467) (lf 614467)) (node (lf 14832804045) (lf 972878684111962126) (lf 14832804045) (lf 14832804045)) (lf 16980517089))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 131954818023496) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 1107982275759226928) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 1062963872275464228) (lf 7449927719) (lf 7449927719))) (node (node (lf 95667109314694) (lf 3473789) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759972) (lf 819750794927980590) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 1130537662861443182) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584211051) (lf 1108016362565845102) (lf 7584211051) (lf 7584211051))) (node (node (lf 153937533632520) (lf 864785697394393132) (lf 153937533632520) (lf 153937533632520)) (node (lf 4362575925) (lf 1130533257969762312) (lf 4362575925) (lf 4362575925)) (node (lf 6510288981) (lf 9076464693983683182604) (lf 6510288981) (lf 6510288981)) (lf 139104664461493)) (node (node (lf 15637880999) (lf 98966650126366) (lf 15637880999) (lf 15637880999)) (node (lf 125908377215173) (lf 138001058529300) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101321375) (lf 6493992585651732906004) (lf 15101321375) (lf 15101321375)) (lf 3326211))) (node (node (node (lf 10134610055) (lf 3359063) (lf 10134610055) (lf 10134610055)) (node (lf 3288719405) (lf 138552693194836) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 114362363895876) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584161865) (lf 7969885243834116915238) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 8265042163909842763828) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 7305586267904576503816) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407344877742) (lf 1062963874557165638) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1573022) (lf 900827139535339566) (lf 1573022) (lf 1573022)) (node (lf 4362592287) (lf 792718755963994124) (lf 4362592287) (lf 4362592287)) (node (lf 761939) (lf 9002803818478277361676) (lf 761939) (lf 761939)) (lf 135805928259798)) (node (node (lf 1044936280432230536) (lf 11543363628) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127008023060679) (lf 1130537656955863062) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101272273) (lf 9002893894868871446548) (lf 15101272273) (lf 15101272273)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 112162266251316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532535098123517960) (lf 1130512369261789222) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7315726437) (lf 114361558548502) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624270987) (lf 3178857) (lf 13624270987) (lf 13624270987)) (node (lf 1080969475564880044) (lf 8265042151815214858270) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12322848423038629232654) (lf 1130537660177088582) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68727060930637) (lf 1044949474571255856) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5838659603) (lf 14228414548) (lf 5838659603) (lf 5838659603)) (node (lf 12416639157) (lf 9298167929425630068808) (lf 12416639157) (lf 12416639157)) (node (lf 122610110881991) (lf 7969876220142187741192) (lf 122610110881991) (lf 122610110881991)) (node (lf 16175145169) (lf 1108019662711341172) (lf 16175145169) (lf 16175145169))) (node (node (lf 12148056197) (lf 105564055650368) (lf 12148056197) (lf 12148056197)) (node (lf 175926223011888) (lf 698139315632504846) (lf 175926223011888) (lf 175926223011888)) (node (lf 1663131) (lf 828744804337893390) (lf 1663131) (lf 1663131)) (lf 1711436585126035516))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 109964048269376) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 114361021718576) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 8560081973902582349860) (lf 15906676901) (lf 15906676901))) (node (node (lf 112161729912964) (lf 3375481) (lf 112161729912964) (lf 112161729912964)) (node (lf 101716973740181) (lf 864785691690139692) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309199059) (lf 1130533263338471512) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 118761215950936) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963857191810515078) (lf 16913031292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564851) (lf 138001058430984) (lf 1564851) (lf 1564851)) (node (lf 9076798002144061472918) (lf 9003074032256896827400) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 7852679221)) (node (node (lf 12282290311) (lf 1080976073842098252) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 972862741193359374) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 7969876223440722624526) (lf 1826911) (lf 1826911)) (lf 16913400032))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971407) (lf 117661435084876) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 138001998348358) (lf 15772246155) (lf 15772246155)) (node (lf 16040927463) (lf 8707836070477622345764) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739465) (lf 3383707) (lf 1006739465) (lf 1006739465)) (node (lf 9002857885867424645268) (lf 9297978763947629002798) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 936825697433911304) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7449960527) (lf 8560181070686570725444) (lf 7449960527) (lf 7449960527))) (node (node (lf 1302683) (lf 918841537910636588) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 1130537656016338952) (lf 8389107765) (lf 8389107765)) (node (lf 6510288969) (lf 7969669056758351577100) (lf 6510288969) (lf 6510288969)) (lf 1135041812513980596)) (node (node (lf 15637815461) (lf 112160789856286) (lf 15637815461) (lf 15637815461)) (node (lf 117111747289221) (lf 1062934734143586324) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 936845489448812564) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 3391835) (lf 13355901063) (lf 13355901063)) (node (lf 7583703087) (lf 131956428636256) (lf 7583703087) (lf 7583703087)) (node (lf 130306155323533) (lf 1044942876092203076) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 9076770953051996094502) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161436819) (lf 12080144436) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 7896071254737473241142) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834406036) (lf 6493992579054663139336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913457) (lf 8560262136579375169606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1835200) (lf 963865988708352046) (lf 1835200) (lf 1835200)) (node (lf 516151) (lf 138001058463756) (lf 516151) (lf 516151)) (node (lf 778315) (lf 1062950676525318156) (lf 778315) (lf 778315)) (lf 135805122822326)) (node (node (lf 11745468587) (lf 131952938975276) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 138001058660388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892581) (lf 8707908119275567382548) (lf 1892581) (lf 1892581)) (lf 3490073)))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 110514274869385) (lf 1062940781927301158) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 936857584211116054) (lf 7852630117) (lf 7852630117))) (node (node (lf 3020005387) (lf 3178861) (lf 3020005387) (lf 3020005387)) (node (lf 12282405043) (lf 9298113863140357341214) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 138003206504536) (lf 123709085556937) (lf 123709085556937)) (node (lf 110016824881924623630630988) (lf 1107999869354557488) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5838921751) (lf 14362001475) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 9298167936022699835476) (lf 516157) (lf 516157)) (node (lf 119311441649815) (lf 7969885227341442498568) (lf 119311441649815) (lf 119311441649815)) (node (lf 1990771) (lf 9076843038133824847960) (lf 1990771) (lf 1990771))) (node (node (lf 125906229502117) (lf 963877535526600768) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559225) (lf 747682759824424974) (lf 12953559225) (lf 12953559225)) (node (lf 6510321741) (lf 936838891976294414) (lf 6510321741) (lf 6510321741)) (lf 16980549821))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 26941189316623) (lf 117660629778496) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 1044931880975925296) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 114361558663204) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3506553) (lf 3154370575) (lf 3154370575)) (node (lf 103916265447573) (lf 7896107278036934131756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 1130533264412213352) (lf 16309182611) (lf 16309182611)) (node (lf 139104127393965) (lf 134154378739828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551422750854) (lf 878307491057238046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 1130512367248523272) (lf 1466539) (lf 1466539)) (node (lf 48934106603593) (lf 5534689831825006821388) (lf 48934106603593) (lf 48934106603593)) (lf 7852564533)) (node (node (lf 8486322024707295297670) (lf 1135023665269669972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 1062934733740933134) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338079) (lf 1071971070053826574) (lf 6510338079) (lf 6510338079)) (lf 16107962560))) (node (node (node (lf 4764852231) (lf 3359055) (lf 4764852231) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 14227767374) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 138004280049768) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 828759099599880230) (lf 16577847527) (lf 16577847527))) (node (node (lf 1225005487863463944) (lf 3506559) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 11437260579116744491030) (lf 8855337970971087274030) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307530389) (lf 7969633025762309292040) (lf 119311307530389) (lf 119311307530389)) (node (lf 110620845065368920025317422) (lf 1071971073677705284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10551960982613777399830) (lf 963864889196724268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 1130481581190922252) (lf 16980123837) (lf 16980123837)) (node (lf 119311441764553) (lf 9002749775282748817420) (lf 119311441764553) (lf 119311441764553)) (lf 1135041811574325428)) (node (node (lf 12416589961) (lf 131951999451166) (lf 12416589961) (lf 12416589961)) (node (lf 8412670170696942895236) (lf 138001058545686) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520556802136) (lf 8781442893991406600212) (lf 193520556802136) (lf 193520556802136)) (lf 3490059))) (node (node (node (lf 4899020807) (lf 3318163) (lf 4899020807) (lf 4899020807)) (node (lf 7583834161) (lf 7527046288075924013086) (lf 7583834161) (lf 7583834161)) (node (lf 130306960629901) (lf 1130534361507938372) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 891813893100847152) (lf 16175145161) (lf 16175145161))) (node (node (lf 3556941829) (lf 12886237248) (lf 3556941829) (lf 3556941829)) (node (lf 135801968418983) (lf 8265105215404137693238) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 7305658325498614562824) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 1044953874765250648) (lf 16175194349) (lf 16175194349))) (node (node (lf 1368227) (lf 1080971124630487086) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 114359612309516) (lf 12953575607) (lf 12953575607)) (node (lf 1810643) (lf 936857583540027404) (lf 1810643) (lf 1810643)) (lf 7986815065)) (node (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 114360216412196) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876131) (lf 6493992586751244533782) (lf 1876131) (lf 1876131)) (lf 3473695))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 117659421818926) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259986953) (lf 1130537657895387172) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 7305658333195195957270) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3490145) (lf 1138699) (lf 1138699)) (node (lf 12953460911) (lf 7822203200455068467230) (lf 12953460911) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 972886381565771846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 1107986675215024176) (lf 15906726059) (lf 15906726059))) (node (node (lf 98966046916740) (lf 13691543628) (lf 98966046916740) (lf 98966046916740)) (node (lf 7010591510958326464662) (lf 954868679756595264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 7969786148149640167432) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194289) (lf 1062977069367787624) (lf 16175194289) (lf 16175194289))) (node (node (lf 10773348927599370608674) (lf 878307492667850806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819226783) (lf 1130531059214909452) (lf 12819226783) (lf 12819226783)) (node (lf 1827019) (lf 1098992667683880972) (lf 1827019) (lf 1827019)) (lf 2072827))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502125705) (lf 1130538757541249062) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 6494001601647080685604) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835723) (lf 3285391) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 783720898397323308) (lf 16308920467) (lf 16308920467)) (node (lf 131955422757064) (lf 130855843618926) (lf 131955422757064) (lf 131955422757064)) (node (lf 139104127639757) (lf 9003074054247129382960) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118208171532435) (lf 16107044899) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 1130485978969063432) (lf 516123) (lf 516123)) (node (lf 135804653068487) (lf 1071971069651173384) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880275) (lf 9076870070726705397868) (lf 16577880275) (lf 16577880275))) (node (node (lf 10847144912193109418018) (lf 963880282359513160) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581233) (lf 138001058480142) (lf 1581233) (lf 1581233)) (node (lf 15101305045) (lf 936845489046159374) (lf 15101305045) (lf 15101305045)) (lf 210014640652350))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 116561655005256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 1130534360165761072) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 9076689887159191650340) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938911367) (lf 3391869) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 6715425586424339398702) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610181) (lf 1108015258624950299) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 1099005864776204392) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 153933104447496) (lf 878297596391964716) (lf 153933104447496) (lf 153933104447496)) (node (lf 2056347) (lf 1044920334828765192) (lf 2056347) (lf 2056347)) (node (lf 5973401673) (lf 7969660049559096819724) (lf 5973401673) (lf 5973401673)) (lf 139104664576181)) (node (node (lf 12416589991) (lf 1135030264486920288) (lf 12416589991) (lf 12416589991)) (node (lf 117111747322053) (lf 1130494775867523092) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 6493929535256949604372) (lf 6375989279) (lf 6375989279)) (lf 3219847))) (node (node (node (lf 10134560903) (lf 3391829) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 117661971955796) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 138005219573878) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 1107986674543935526) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 11544059948) (lf 1204243) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 9298167915131978907694) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307415701) (lf 6124994647185017716744) (lf 119311307415701) (lf 119311307415701)) (node (lf 1080995317913796782) (lf 9076861041537218084932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14966579343) (lf 1135014320024813612) (lf 14966579343) (lf 14966579343)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 123159866687688) (lf 936845488911941644) (lf 123159866687688) (lf 123159866687688)) (lf 7986667575)) (node (node (lf 1044936280432230564) (lf 105564659515436) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 47834057990151) (lf 1130531059885998102) (lf 47834057990151) (lf 47834057990151)) (node (lf 15101305041) (lf 1071957876316946452) (lf 15101305041) (lf 15101305041)) (lf 3490065)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 100067638165556) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333745161) (lf 138001058676774) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 7969786155846221561878) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 16174686381) (lf 9297969747952281223198) (lf 16174686381) (lf 16174686381)) (node (lf 61029271330887) (lf 1130533262130511942) (lf 61029271330887) (lf 61029271330887)) (node (lf 9224444023324234301610) (lf 7969885249331675054128) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 116560313360516) (lf 639043) (lf 116560313360516) (lf 116560313360516)) (node (lf 9076653869361651826838) (lf 8265096218100487585864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 1107986672530669576) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175177937) (lf 1071986467645800556) (lf 16175177937) (lf 16175177937))) (node (node (lf 12148121765) (lf 1080963973643788342) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028284) (lf 1130534357749841932) (lf 175926223028284) (lf 175926223028284)) (node (lf 2056403) (lf 9076861010750892507148) (lf 2056403) (lf 2056403)) (lf 1711436585663037532))) (node (node (node (lf 1409392645) (lf 3473723) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 123157516910646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455598217) (lf 1130511270421233712) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 7305703376888051138596) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11363716799950764785684) (lf 7379517379178834346028) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1728595) (lf 1044953871208480856) (lf 1728595) (lf 1728595)) (node (lf 132507057823917) (lf 114362498351174) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782210711) (lf 16912449571) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 792718755695558664) (lf 1548459) (lf 1548459)) (node (lf 8191327264458147414166) (lf 8707836055084459556872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007157)) (node (node (lf 12282355879) (lf 1135017068199903304) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 1130512367651176462) (lf 680003) (lf 680003)) (node (lf 16980353237) (lf 1071957875914293262) (lf 16980353237) (lf 16980353237)) (lf 16980517057))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 138551887888456) (lf 131403519221903) (lf 131403519221903)) (node (lf 7181279307) (lf 1130538758212337712) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 1071971071530221604) (lf 7986798663) (lf 7986798663))) (node (node (lf 95668115988618) (lf 3506557) (lf 95668115988618) (lf 95668115988618)) (node (lf 9002857885867424759956) (lf 7822239238048180518958) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130538762373087342) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211047) (lf 1108019661100728436) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269787) (lf 900814494413422636) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 1071941932593037320) (lf 4362575917) (lf 4362575917)) (node (lf 6510288981) (lf 6493929530858903093260) (lf 6510288981) (lf 6510288981)) (lf 139104664330421)) (node (node (lf 15637733513) (lf 100066161770526) (lf 15637733513) (lf 15637733513)) (node (lf 117111478853765) (lf 882790749048438804) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967038111) (lf 936838892378947604) (lf 14967038111) (lf 14967038111)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688749) (lf 123159664394326) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 138002669535300) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282160193960349040712) (lf 972891879862108198) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 13087653934) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8265096207105371308084) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 936831194992132104) (lf 134704470204565) (lf 134704470204565)) (node (lf 1974385) (lf 1071971073811923014) (lf 1974385) (lf 1974385))) (node (node (lf 1835166) (lf 918829992434565166) (lf 1835166) (lf 1835166)) (node (lf 532543) (lf 1130500272888872972) (lf 532543) (lf 532543)) (node (lf 761931) (lf 9076590794773249785868) (lf 761931) (lf 761931)) (lf 135805928259766)) (node (node (lf 1044936280432214152) (lf 116559775957036) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 118210990497927) (lf 1130538756467507222) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843417) (lf 972891878654148628) (lf 1843417) (lf 1843417)) (lf 3277079)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 12080234548) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614661) (lf 114360350629926) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 972878684648833046) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 8855355976573503766558) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 1130538759688732742) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930605) (lf 1062963873080770608) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691241495) (lf 14227767363) (lf 3691241495) (lf 3691241495)) (node (lf 12953526455) (lf 1135019264605536332) (lf 12953526455) (lf 12953526455)) (node (lf 135804653084887) (lf 8560172030501967134728) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175145137) (lf 8707908156658962727000) (lf 16175145137) (lf 16175145137))) (node (node (lf 15369412773) (lf 107215269249088) (lf 15369412773) (lf 15369412773)) (node (lf 12953575609) (lf 698140415144149006) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956932425629850) (lf 936831195394785294) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088509751603462204))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 112163071557696) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668971721) (lf 138002669371440) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 8707655926492527198244) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 7822284272944942678060) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130534362850115672) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590605) (lf 127557308973160) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870386419851410) (lf 774708756708950046) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564843) (lf 882790748243132424) (lf 1564843) (lf 1564843)) (node (lf 9076798001593970114710) (lf 9076861008551869251592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389566565)) (node (node (lf 15503646887) (lf 1135019269370642508) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 1130522263255973902) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 936857583674245134) (lf 6510338135) (lf 6510338135)) (lf 16913400000))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 105015105872015) (lf 123158993305676) (lf 105015105872015) (lf 105015105872015)) (node (lf 1053954476615417994) (lf 13960151195) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 9076770951952484466724) (lf 16577798375) (lf 16577798375))) (node (node (lf 3288457229) (lf 3408255) (lf 3288457229) (lf 3288457229)) (node (lf 1499191) (lf 7822284274044454305838) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 7969624018563054534664) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7449960495) (lf 972891881875374148) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269907) (lf 94568939372588) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1107970729612066824) (lf 8389107757) (lf 8389107757)) (node (lf 794713) (lf 6493992581253686394892) (lf 794713) (lf 794713)) (lf 1135041812513849524)) (node (node (lf 12416491657) (lf 10603839518) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172896167502018) (lf 1130538756333289492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 7969786154746709934100) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 3440987) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 138553498501216) (lf 4362477613) (lf 4362477613)) (node (lf 130306960629957) (lf 1062957274601717828) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 8707908129171172032550) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7896107283534492270646) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 936838891573641224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 8781623065464292442182) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 882790748511567884) (lf 4228243487) (lf 4228243487)) (node (lf 778267) (lf 1098979473544347660) (lf 778267) (lf 778267)) (lf 1112522164304265398)) (node (node (lf 11611234443) (lf 138550008840236) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 882795697320525860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 9003056024455457079316) (lf 1925349) (lf 1925349)) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 130303739125925) (lf 131953475846196) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013063) (lf 1130533259983028262) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 972891878788366358) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167489035) (lf 3244397) (lf 5167489035) (lf 5167489035)) (node (lf 12148170899) (lf 9298239963929923944478) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 127557308735592) (lf 132505178579145) (lf 132505178579145)) (node (lf 110016824881924623630630956) (lf 8560262124484747264048) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 47832446984211) (lf 15033172003) (lf 47832446984211) (lf 47832446984211)) (node (lf 499763) (lf 16845832219) (lf 499763) (lf 499763)) (node (lf 135804250415255) (lf 8560181037701221892104) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913395) (lf 8781713147352444665944) (lf 7986913395) (lf 7986913395))) (node (node (lf 125906229436549) (lf 1080969474624847936) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581245) (lf 1130494775464869902) (lf 1581245) (lf 1581245)) (node (lf 8389402717) (lf 7969732108252646506510) (lf 8389402717) (lf 8389402717)) (lf 16980484317))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 61026184060967) (lf 131954281152576) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769540) (lf 1130531061630828592) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 1107986674409717796) (lf 1892455) (lf 1892455))) (node (node (lf 5301854223) (lf 3539321) (lf 5301854223) (lf 5301854223)) (node (lf 134702859493557) (lf 7822338316140471222316) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 1071986464089030764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9298240007368016167116) (lf 135253890367606) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1543675913) (lf 900809546275553310) (lf 1543675913) (lf 1543675913)) (node (lf 1466523) (lf 114359612276744) (lf 1466523) (lf 1466523)) (node (lf 5973401685) (lf 6493920523659648335884) (lf 5973401685) (lf 5973401685)) (lf 7852433461)) (node (node (lf 11879637157) (lf 1135024764781297750) (lf 11879637157) (lf 11879637157)) (node (lf 97926090784102505085681668) (lf 1071941932995690510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6376054863) (lf 1098992667818098702) (lf 6376054863) (lf 6376054863)) (lf 138554573062336))) (node (node (node (lf 2617434119) (lf 3408207) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 14362001486) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153036) (lf 129754721378412) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911047) (lf 7305703377987562766374) (lf 16040911047) (lf 16040911047))) (node (node (lf 149534520999944) (lf 3539327) (lf 149534520999944) (lf 149534520999944)) (node (lf 11437512784544503578662) (lf 954858784151945262) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704470319301) (lf 6493920521460625080328) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192090799) (lf 1098992671441977412) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10551960982613777399822) (lf 1008900885470511148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 698139315498287116) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509769) (lf 9076536751577721241612) (lf 123709622509769) (lf 123709622509769)) (lf 2023543)) (node (node (lf 15637881009) (lf 138549069316126) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172895966150788) (lf 882790749182656534) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321433) (lf 9076590799171296296980) (lf 15101321433) (lf 15101321433)) (lf 3244301))) (node (node (node (lf 598025) (lf 3375457) (lf 598025) (lf 598025)) (node (lf 11216124835161333678124) (lf 7895981169550786134046) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8707854109071898132676) (lf 1130537660042870852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 114361558761520) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5704687637) (lf 12885450816) (lf 5704687637) (lf 5704687637)) (node (lf 135801968418967) (lf 8855446061760190873654) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 936839991085285384) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107217) (lf 1062968273274765400) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1400995) (lf 1135002774548742190) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 138002669076492) (lf 12953575599) (lf 12953575599)) (node (lf 1810635) (lf 972891878117277708) (lf 1810635) (lf 1810635)) (lf 7852597337)) (node (node (lf 15771984011) (lf 109962840309806) (lf 15771984011) (lf 15771984011)) (node (lf 57729259987013) (lf 138002669273124) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 7305649325995941199894) (lf 1925351) (lf 1925351)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p32328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3eea84ac4b30a61424e39086370c21424626483c2a11f18dc27288c69e9f0ec47a7508d805a0f0422c80d901b6367481f8d58a117010c81f508985b641f2843c3a102d942163bf8e3d058a3942841c02b004e3562840c64f0a0e0faa7ffc0430032023c7ff8348861f198c03583f6861b0c3419a830ea0ff00ec828507d82f241da83dc51d07ed41e60058007026541de323805f035541d61d983f0a0e701c41fa42d5832a0414168c2d5065a0b423aec51b07e104ee216862d0cfd04de09d8013026d1d5e07581068d931d742fc87568d8b1b242fb86c4a0e312742d484889037169405190090d36085c46688af103541be31d81a089c313842cb506d811a02aa835c7210ea941a639086370ea9419e169831aa0cb028c6c141bd870a0e1c0de506387060c1a830c60f0045417e0758134a0bb17d42fb86e4a0af415c75b4f4b9e96091a82dc0a314ad416615d8106831305dc01882130311415e75a877f1d7941563908f74a0a702340645051811a02ba827c08d00451dd63c387b88ee31dc43008774a09b3a5c74c86f11d29412e0be90498cca06f2455c37f1155411e06681f7011a08d2418c8df06522104418504585c22364414c8bb1051410e117823703ee02b2820c76f0eda0c14297503f811a02b281ec159015912d625a872ca07702340655023a0463a527ffc2b5020d3a0e7ff8e82a07305fc0fb8022a06f00543084ecf8ca622c61d583e88e873b3c3bf8ec48c4b0eac03183ea831b18940c68743100e229c4585035853a0d22760c77b1d8140ce0258108a06305f43308610904722cc411502f8cde06a4816cf3911293fde0098ff6a0571de4656502983ea0972813c4d1204b232c434c8bb10d1408e74d87791d39231e1d8843300820f72393c6110f121c9c2cb480d875605e4406884b03561d941f548b9886219fa3e8c8c70fa222042eb47d38fa622e2810c3510f21407e1d483c09a8700c401c8d42a03b2304425501b82ee062280cc0670109405e0f381ef0362021280ac25d0dcd404e32a867ea0231e243918596a01f07d404980c8816b03ac08440b18162002405a500d8b5a0f1c240437382a20dcc08b815c9fdb05441bb80c302bd1d2e1b58fec8e8b1d2c3a28610a0171d843d2500986ae1a6c3ca48ab83ea0a0c131410f8b4a1a54455410b8216002c087500780960f623e3c0190026173c06547c5800a1f1c3e243f980ea0fe2802c5d920071eac800cf3510fd1fce45d87f29feb17b428e8ff487f30ecc295866307f13ffe740877d1d0d3ff631683d69f93186c0c447ed87663f223e5c7cb0fd91c2638486e889d7146c1fb44df89be13ac2cb4ffb812609440644ff982c204d47fbc01901953fd620f85669fe70a941a44ff18b5a12127f7c29d06113fa60b08fe901913fb61a883909fd73ad475b877d1d7d3fa600c81349fcf17bc0b94fe581d604e27f1c3a71fc317c40b94fdf876205ec02680229fbb12cc2cb4fdb8bce11b42524bbf97822efc2cb4fd99006225a7ebc63b009a0f6a423c87d108d3f560b0813300320322401c8c310053f4e0b080ce9fa31c843b94fcf85560c6a7e6c4211f9719647e14fc98a3a107c1fb4fc781da0d227a4c0eb00920b24086480b82c23d223e7c7cf101502660ac80989f8b0ecc1f94fc387660fd27e0c7990f7d3efe32f866704bd3eee1d98fba9f63064401147f99f621fe23fec7d50ff93d260658019026521867a488609f7b1a0c3714fbb8cce0fd27dcc17d03793ede07881329f6b03ac0994fb383ea0a04131485d90ba3ec646a887e9f5f07d41314fad8b5a13ca7d5c3b307f13ea67cb85d89f4f0ecc33383f89f4b05f433381bc9f4716a424e84809f4312cc27c47df91661f7a7cfc8d510b91fae45387ea913f22cc44f4f9d8e421d4a7cdc5a909013e66461884490db235443647d58faa218240cc8c910313e5e7a0888090e322244384f958fa621ba7c9c84710fa20227c8c5b1090d3e3e1ad8f6a9f1b211446188969f1705540ac80ca9f131cec1aa87929f0f1a0c36048d391a61be27c2c65d0dc53e0e0fa825e9f03195c33f4f7f83ea1aec0c9822e9efb18ac3aa86010cfd3dee2fa876e9ef3180430386e29eef17d42fb86e29eeb19743b748d391a6235445448ad8faa22b27b9c5c50da21e927b8c311067a099a7b7c17f03020d227b6c5c506de1b447b4cf69071d3dae0fa82329ed33cbc3d54f67901a23044214f6588a6165a7b1c78706c61af43d14f619ea20e3a7afcf5107191f9e41e80e10faf1f5c3f34f5d831e0d7c1164825919220927adc3b5076e165a232c4650b2d14fe29f84b109a53d6603a83f49eaf0a747a94f5586a2293a7a9c1f506be0d227a8cf41106d3d3e31b83dc9e9b200479cc8c110191bae79783928dd31ba42ff86ea81a302fc79c40cf819e0044068483f871a1f663ec883e911b17143d547c38f8622342f94f4b9e8e1eaa7a4c8af11b53d1e46d881f915e207a40ec8d510393d1625984f49e8706540f548ab8df21e544558f419192231a79fc06501953cf641a8f3b91aa1fe279cc5c702a21b441bd87ab02be3cde46e87ff91121ffa79ac8d511a51f6e46988db0fb61f5446288610f2a15bc24b4f3386be08ba798c3911e5f234c46a8834872b16e42ec4393872a0c741c945dd88a211fa2edc5dd0ad6176a796c36907253cae34783430b2d) (ReplayFast.packedGroup 6 0x172c6ce8d591eb614dc037808d008612ec01148b3a16617945ff8bfd0a2e14447ad8597116600b48418e4109ce11a480348b380f219141d58407216613f41f5884d1186211486684ea8bbf18c4341911487eb1bdc33740799c9622cc32c83b300f20fec2ef83f519ed177e72588b30cb20ecc03c83fb1eb2177c88b82db21de394a293c5272119223e03a907a8bbf392c71e81df1c62177c3168e41075218a4726862b1ca219e4309911700aa05e4459912700e2367411e81a5101e230c44790ab1ca6194438f85f30d023ddc72744dd89ba165a855ce4b0bbe18b47208079081644a472445df9c9622cc32c83b300f20fec2ef8e4902863d667ac8e008bbf445c0bc8055225a394c32881ab101e230c447807907f6392c45986590cfe38f489380751c0204fc6e790ab21923944720871f0c460ea42ef512d80f20fec72588b30cb244ac70090efa25243ba895c3b300ea14ac1fb51299c9622cc32c83b3225201e288bce4b116619641d9807907f6445c71448a38dba17cc45188c3111d0fd603583f4a2530fec3ae5127916601e41fd8fcb1c95445e03b83f4a00b16ec80248b39c9622cc88b8cf6a2070e240b64b038e0219fa2efc5f30e021c2c2ef48b39c8601e42008e41080a39248818e4b2192373c71e88b31c6204fc5818e00a207390c03c8e4b1c7a440c724840503c633da881d1031167077c72548a591662292881ce4b03c6440a892c20f0c3e1174350510399ee38c48818e4b00f2100472090c92247373c09f8e00a2430fec04250c98c5a4322889c1fb04b943ee0b08134a1d344646e750cf80820212864c4e7219113ae2f7856880f3392c27580791c7a01c46ce806b19ee036488950cb8cb243a203cce4b1c7a078c03c50bb88b202b2856d0fb118e390203cce4b09d633dc71e807922262c0e03680d91b39177e72786811c9901e667b8e0102863924865813f1b9e433c03c8e431c52194c0bc8e3d009e001c00981df221a38c4729865701b635642ef90bb020e04247208315063242b40ba90d10352156c2b0811d04e22c0a88fc7210ed9447631486830df61b0a866d0fb2199446e32584911161446601e808489d713ac67b8e4b222f078c71e51158f321afa27dc4e90ad113de27b857d09f5442e1ad822ca20f0ec41ee50f78b1a161c29650d380760212275ce4b1c7a13ac6ac80db222513ae8858e3d09d6434c700907b1c9205146e78043220e43dc72851078c3a188c72691071c81434e869910aa1f30ec402390f8a217390c71e910b2227077c71850fb89ce13a487d8e408bbf184c5ff8bfd0bbd442e06d8d5901b236748858e49028a050c71e8dcf1c02010c0b08757063205b2885c0db1ab203646ce84eb0c262ffc5fe8e3d039a38a48858e530bbf177c72086231ca21c848898dcf027e38040b0851f05f204da889c2c509d21d6215ac2bd056a0d22881c0db1ab203648848d9c8d431a0435044eb89d6356406d910289d713ac6ce80d9220541ee32c83b320f517962f284e30ad141ee212907a89d74424275511182c2032a275ce0109d6390c869c6590766050c8698e48a21f180c302802289d7433c2758e28a21b0eac16d908121a24296852884e89d713ac7299103221705e4327805701b2036c6ce8d592216213c43e881521a206a416b82db04723f54700510b87564204700910982c240ea883c3b30c52011c20d90f988f60f6a275d0f909d5441623c84690b2d43a631690e8a11b14842cb44eb9c6203646ce908d1c8613ac7248e3d0286380429582f90a691f1e3e38596a11b433c8469103a1f238c2846ce2900aa01ec13480d901b607946ce8d59211a39248818653075601540bc90f1047206a440b883310a20fac280880b1c01440e32983ab05ae0be48688e01102e1404419885107d5423606d8d5901b23674046865300aa05e432b8bff17fa432c2ef8e41211a42b40d4910184720332856c0db1ab20eac4078817118620cc422885107820f0c1f5845909fa43fc7e890aca11b0eac02a82d705f24344700880f11862114846813f0086373a2efc3b10c5a10c402383db07ba11e423484db0b2e145c2ef856689d70ecc32b842509d543fe02180d9207e367287ec043015943ee3118e508607015c86042fd85fa0c0c1a450f983be38f287bc2c50ead43d6461888f0be543ce27782c50eb143c604680cc8437010c047821b015543be0a18e48a1db0e9c0b950eb8d061b0a874c41b0cfd439e1d4802d0785439634186e6a1c7195437350e185ae04e2864c3b12191437e84c86bea1bb147c7f250db83fa0d2286cc02d212d435e0bc865105b606aa86ac6590766434e21283f4a193012c86450d182f2194c0d550cf839a38f2866c4c109ce0f0c72050cb804a00b40148dcf1c82139c1d8862d219310c41ee50c78472034a862c84f214a06a2861c043016943061d5864f09fe0faa833c38520cd42fe00380170c6e13941ee47bf851e1efa85ec5ef0f7142ee00380132173139c08450b78bde159285ac51f216717bc2b350b1828a373a857cf99109942b672884cf1b9d42ae0038013215313a4853c2c50219429643e8814a14705e40d5908903520b5c72982390cba3dd430386e4a143181c376509f8a32144c2cb509d847e06a284dc6c12133181c3a950978752188c26383c28a6b058409b45338a66161429a4fbb80ee)) (q (ReplayFast.packedGroup 6 0x1646080048be7224c2f94875912217ca2bcc87b0af121ce43b8578905f21e42bc482d90e615e23eec8750af10ca641783288f8320b4194408b8fba022a002c7c100091f263e480048f9b1f340024e418f3218c484d4e3d80ba446a718c06321a10c3e1d9830e860710141814e29876641ca0dec17d037938060bd906e896b1e2425a41898c4206226e7c0631d9d350e01a8d429b3b171c7f64cf78762401a5fec3b11ff91fb603a87ec914f01bc7fd40f782ae03da396c7890e5908060bf820088af0ed422b41a182f606821ecc3b107b10f7e1d883de8d1f1e2c34743f787660fda154c181055112fe1db84be82d305540b447a38f0e1e8a1edc3b107b50f5e1d883d69137198c895481780ee3e923f7c3b11fad0f762d88f62878311c41ed4123867a0cdc184407980f2390c1e080631c5201746ce83dd0246019c3f7880b025e06bc06747ef87ba01e472183c100ba3674725812288f312cc296407987ba048c03c8e49084e43ca03cc12300f21df43bf8e3d1ca63944295866305f23f4211bc0eb214d048e0918e3c846308c4197823682470f740e5812287e710747e141239c020f7403c8e2902f2017c1e0806b1c7a048c72481dd1c62229c83b88171066226c3f780790782191c1ee83fb083a390430c866f07e611e2453c05f0782048c72482d705b6394c33190b49027102484847ef9f860fce03c86632119048e1ee805f078201ac03c842707ea394c16d907d1026229c3f783f321d203a4091815b11670e947f343f387ba109c03583b309fa0fca406c06b1f85177e01b909089d7041c00c80aa899b197c7e143f5884e0ecc28d830e87830f7403c8e43099a0f041fd840307fe3924720908f1ca21de445943c1899a390c1ee80791c7a0f04724877d0efe394c72881cb05f21c8467b8e28878338f41e08e3103ba0f721e0c4cd1c7a42a46e790dd00f2390c32283ab07ba13ac72987791ca2423c7208037222e38a4262880d1c9e2304421889507820fd433784591c9a1bbc2ef48998d061afa275ce3d099a147c86244cd80f2390c1ee8bfd1c0213ac6e781411c7a392426683fb07fe3904020908f1ca21de472985ef074a159c28b808502e601940b483350656419a266ce3d07ba3fe470084eb1b9e050472490dd1c7a133488a8e2889d713ac71883dd03ba38f2275ce4300f222641fd840307fe13ac72448999c02390c03c91171c52443472984cd0c26185c30c902d1ca2390472484ef0e4242143ac44cd9c8601e48868e530c8a0eac2628e4f0cba1334419881721a204741f5884f10fa22648515117a22a38f287cc63321f13d5e1c18f56a22b072c1ee50ff82c2032286ec3dd00f2185c30c8e51211e3902275ce4109ce13aa851c0790c8a13143378e4f0dde197485184cd216f20cc40b50a987ba00f403c806701d642a472887791ca60be486e50ad807a4062817c45309090ba61748348a05b0f7403c86130c3242b267bc3dd00f23dd47278cf71ff307747184cf782f219141d5823f0352205c419885107d613f43b848c3874a05ca437c0650109212e00480cc908b19743b644cd80f2191444d8cf6898b05e411f86f5205d0fa6816866e878700dc1d58897112a230c460884510960f041e183eb07d2133426285bf089a15e4437850a9c97019c7fc4cf788f219ba1f8c09301990f7667b8079073a103472083b1081e39242038e4307f642dc273804b07ba17d431b8e5107e2146c72550b799ee01e41ce840f1c92101c72183fb216e43ce28e90b2a16f448c67b475d8cc61d72858c88110cf2324433439da1e642c41ce8e49216e33da848c3a90c324242879ce3d216213f41ce8e4919ee01e472183ab0c8a015c1f5884d118621143bf8e51028a373c03c877d1ca62ffc7208619005a154c1e150b19c7a0e747248cf700f21df43bf8e531ca21c848798e290c8e01540a18e0105f23f447ba86631c9e390c8248d9d00da3f9485850838756420a879c66505ee3f42276c3a702e9138627684e0873b38f41ce8e3121df0e8c2f78174a19b0ea41e141ab82f206aa862c2f90ee141260bc911b048643126acc65d21c90c16039817d060a41221ceccf71ab20e7285bc07902863804295908ca16b01e43bf8e5121571c843b74d5980f2050c0a28e3d1c02373c075877f1ca20b1406d8d59213b010c083508d8efa394a841c50107d541ee0bc909c917714242bc886f90de22ec43b4fc18122165a7d3c0711f553d6630c86410dea19ba1cec39d1c91392e3bc8e5297ff1c8431b90f288f301e437786f70dea39347de8e4e873b09a403c866b03de11e470081e919ee0bd40398bff17fa03646ce81611faa3edc7fd825706920e740b648b3a16a394a23cc26900f219ac0f781e919ee04fc6e7847900ee199c7e183fb0832390430c87c70abe146c7298643116619bc3bc86ef0dee394472683a51f8122ce01680790c320ea444b88c3108a0f0422c80db21fe35623e3c0771f4d11e667b813f1b9e014c088826900f219ac0f488b30886139c85b804b076205f45ff8bfd01b2036c6ce8d5900de023487f802308f211a407787c6916701e472184070c8a0eac2f290b309fa0fac427887d113222cc7258025005a420c72083b109ce401c1ee847b0c260fd47264e4b80f2390c32283ab080e13f41f5884d118621140be8bff17fa43342b480d901b6) (ReplayFast.packedGroup 6 0x17b42524ec1800e023442191011d8239e21dfc0051a6e44ec7548f1101b6363c8a68ee7005a452c8958efb09063c9c3258057011a3b0473c823f0352203c40a8f99109e0fac27e80ad08b20efc26085411e4217b42b1514d8c5a10b41e04fd780963f5a1e0c047078120be866901f0b4212c422f8859105d41ee326907aa29744ec75480051a6e03646e251498c5619fa8a3c0751f954516313901ea2571964895514388a21a3a8a0c29d061544fe0369100a27b13248974483800a34dc2418401008e3b9a89dc1df1d9543fe03690fea2730584712513782c244d6036903a80b30164712512b884238a2874c0051a6e04fc76582c11bf1120e0028d3707f610048954059827e37e2002c059000a120c77d806b084e434a241cecb0906191487444839d96120c874c1e31e49120e002803b00b23b2c2418ea921d2004403480651cf237147d2880f10063c4421c81d71cb644d41ff8ee708e20f6405784e7040637e401a887aa26b01642418ea921d201a473c80651b8a3e947888439102a213c02783eb09fa44ca874c0050076021402c84391e210016765805909063aa46c790e91c4a075c0f181cb1cb63c9473c82090062191c02f887b10023ce48168dc500ca44d41fd8427000a3bea89acecb039639e42418ea921d2389402f81e31e4a191c0eb8e5b1b1e00c4104887b10023ce48168dc500ca06a411c884b90960212874cd8f1d96120c75481d703c6072c72d8f251cf2186c323912710023ce47d28dc51e22016421c90e91fea3bea899c5ed0acd44a680f8f8d0cdd449e0188209203543a6031806709063aa40428009004a00fc01d8e5b1b1e082480d90e9100144962f584aaa24717d47e1511b86be3daa86ec8031c9f225c337423790921f3c0c540599e4201647278efb225208dc8918f249e53018c329907a84df132486642379cb609bc11b8eca84df120c7548025008200f401d8ee71bf2363c264820921b908de201864500ce120c7548085039639e4031877f1e5208dc773842f1e2108de13784c1099208dc6fc426f8072186c86e90cd10863e6479c8897035209bc33750e1912a407404384fd07d53b060e68eca9c9f01640338f2109063aa47278025008200fc01e803b1dce396c6fc8d8f09920824760820921ba3f2c79250dd881244ba760c3fb225d393e02c90e12031016602c8efb00d6446c6c7803b21c2021202cce2521ba371488d8d8f1e424494893850100b200ec2418ea9047a194c7278f251d8214041f583fd22573c44773862d0781393e32984031c9e0faa892ce250a02371402c84831d520fec8958f250c8a0fac42890b7224a40b473c512b88763c4286ed11b1b1e38947909133224e0fec895805f011a0194280865307d6214485b90dca267446c6c7912d80ca434a581c655160544a60eb8ecaa237389479091291b8a44b488d5131807e021288dc065223544be313901b1f264332896d1291b8a0fec0328e2509063aa48928e791d96075c0f18e5b1e4a00c4104887b10020014895d0e11df544a624180d71d51449e73c912583963b2a891c1e31d95446e042803d028237e288bc3a31d9544560358fcaa21b17c425550e188463c42244c24f21e1120e0ee8eca823f120c2bf8488810f3ce48808e3100324382002c65300c605e41d58f39203a440471883eb010e047c00251018ca6018c874cf3921bb44040d450d18d6a1c6a862c2591c0b19847dc4e039c06140470250b5870a0c2a271c4bd0e5203da26ec4e309b9420e0309082a15f175c3ee8880a1530a7416550a783fa1842852c0f70045428e27783de9c8f17fc35f4dff9c8e37fa84dc4f10219424e2e8816ea0bf019c82f50918cbe3eaa846c2c509e142162d384f2a103169c2cb50778b5211fa839c10301ed41be31190cca0cf04741f5505989ce441a824ce330a0638ea820c619098940b611e81a8a0170cac188500780823ffe31683da9ffb010403580849c0b141c72b4e039c0613fc7024ffb853e03da7fcc4c91f913fb632b911e9fd342bc1f54fe78b5a13cc2c684809c8f14042818e4681130f6c1ec863709e900be074802f01121f127ebc4ef1e9d3f560358fc49c9701ac7254fd188a602627b8c3831ee13f267b18619006e225c7cc90cc9f4b016c11e8f7f8c8e06a27b1c6190cdd3cae8528e30908b1c844224dcf9c9e373a767c63307b53b0611e8e4e9ca73ddc8094e519ef22112727c8511c9b42dc0d443f78cce0fda725c65907ed39260ac8ffe9c871994820418d82ee0632275c04309d5131632384c491ab192c824481b86ae206a464c06d1fa923060368fe8901701b440548b98f163caa1e0c3b1078122be379912491270ec4849489180c64432444c3ab2101221e076905890fb1de4760487b82ee3f2243cc5c1201521de31688b882bf05440af418782ee061a0c2c1770309062e0bb818a877b0ea41de43bf87520efa1e2c3a9078905760a8815c835b05e40d641a582f206921f5c3ab07d506a60bc81a8834f05e40d3484185023dfa2efc4090bbd20ae420882a8fef21043fb47e990821fa2045c889011521ae444888690c72224435485b9112218a419c88910b51fd644487f48f9b20cc3e647c990fa1f22427c87d109d2166457885890a722bc42947e5915e1f923eec8c90fb91f0646487c090af232442b482d91aa20b2413c8d5104d))) (q (q (ReplayFast.packedGroup 6 0x43ba8b2c36f0f5144262e29108a2c70d543a08792a2c321c4285515f8b8e0dec884515d831e0b2a8adc65b0cfd456636987aaa2af0a7416751558b0e12128a8c633220d3d7e7af8792a27706d418351398b9233b2665c5a30f02332c3c94f51871a3d443ca51278b1a1212892c8290ff5445e31b83daa2231f6445f51098da21eaa877c7610f5143a60c790bb218b1e6411750bb831e0b32837c4b30a5d3c967c48a1295ef1d8c57b4f21889a125a788c06f0045234e46987aa9df70dec3d48ecb9e6e057a760c66320e93aa636d87aa9cf31eac43084969cb70cf41174e4b866e08ba712c5a30e721e4a703c5c519d937e634d8a789b8b1e046c7c7d311b1134643484d09a6f0dfc131450d87c6143267ec7670f5133b61ba8ce78ec61ea2665c7d3119521c643888dc998f198c40648339066233a432c4570b2d135e0258ece891306bc12e421180ea3f12103c2070422018c0308ce68423081c67e805f19d9081e029805500ae381a02cc4291c95001602c8211040e001469b84d71c4a050c24444d790ca135c7544865a276081a26bcdc500da001469b80db2212363a244cf211e221c0c89244658ca606a2194c82d10ca135a108c207042244ec75442119b8a0844036832884230844194ce25040e001469b81431e4210dc7884211800a34dc06d83291b1d081e10382111cb50e6603790c4842337140028d371d823aa406d8d8f1e220114108801300da3894874813f020e37e2108cdc5011a01146658cc92222032c712846521d237e41cc80ef020d081e6e280050306081c03781eb03d237140368e25000a34dc0a190ef1e41081e0028d371e4a084477d84070c8a015c6e284891b1e036c6638e79040e200479c901d1c620fac27e811d010e3892663c0051a6e036c8a84489800a060c6e2848900b108460c18dc500b2001403882111b1e1226046848903d209640664329a2123712108c0051a6e036c02c8dc520b2001469b8ea9049e033c78881611d95081e79280051a6e00ac43d82070422080c30d818b00b23714754824f030602dc3658cc70346191c0f583291e72225433786ef07420a52194c64700aa3dfc0d5829906e2091c40f8328a0b301c4266413d82c204f27f1c4cf20dd3f6e31d842b0781371678885f1000a34dc6e280d91d52445c0ba4fcf8052102c1374fc99f9e062a793c5ed02e9086e31d821a9dcf0d24724c72505511a2e20c90588a2b186c89344738c7601341ef43f78d1608021e1c61b0c821bd486e9126877f1bbc25441158a3a10641fb4059822a38940028d3700b2363c06a80db1e22371475481611fc504560028d3700b2363c08a8e5b01b642ea10dc04d220d04561df8f251e4e0f0c30d8641000a34dc02c8d8f1e22086c77d81150cde1bd475486ef02863c842f683a70f7904561d5817700a6009c44b88951006407443d83eb022a02743e2421b800a34dc23983bf1e4a186c1e180051a6e01646c780271e4e190420f821b1dce17b425584a50dde116489443c38a2a0f0c7124515877e3c940028d371e22101c77d840f1c910f0e1fd83bf1e4a001469b8f11080e3bec2078f21081a3b9c6658cc9027e37e427385ed19ee158c230846d057b145428785968437001469b8ccb199203546e280710bda3f147ed84a50a2a143c230859680b30efc79280051a6e086c1fd8407081e10347888efb1e423b9c023847109da0f642fa84e70fda016210dc21b000a34dc027805300a238948848dc484370efc792821b1cb6186c1e18efb1e4e001469b82bd1d5203642628dc51e2239e404680710cce44447e18ecb9c4a107c239c1431e410af678883bf1e4a086c72d861b1f920f0c77d80051a6e11cc71282bd09da3b9c11b8df9028a39267fa8f20846f010c861875709820aac11b90cc88e7001469b81431e423b2c2f683a102e90af62fa85fd0766001469b8ccb00ea1fb479081451bf23b2c02180eb0742041c011816d057a058c724421b800a34dc10d8dc501b242ea10dc21b1bf20f0c77d8071207611960028d37027e44e210dc3c31df6086c6e28045076605ec038808d004603bc6658cc91e2240ec1ccc08d015a059c239846484370e6410d8ea88733001406c8d368437332c6648221043613ac16382b721d20d24712839902c605b28a9c2431efd3f261e18efb000a34dc015802d1cb63b9c31d8f1109db105c1e043c3800a34dc02b8f27077e3c943208cc709da0094023804500863b9c72d8df90c32454c3378fc9099204fc1e15153877e3c940028d3700ae186478886ef22a6211c0a2901f1e4211642f684a8a2a70efc7928f270dea3aa43778815101221ec765820307460a540e382391efe39e2276c0051a6e015c79384ed1b8a235473c80d922a33aa40e38eca905f1864417514b89ce33da276c08d000a34dc276802d229513b604684ed22973b9c7888471015942ee7548ec183a23b2a276c08d1e4e0efc79286410c323b0479090bb1f32225c33786f51e223aa42f684eca17702341df8f250c3242ea760c3bf1e4a18647938641000a34dc76090bba176407a760c057108640742a583ea877f001469b913b1d52452c06d8f111b1e02341df84371e42050c712848380da44421dfc0051a6e44ec7548f1101b6363c8a68ee7005a452c8958efb09060efc02280431cb637e43138ec104de407c7908459229f) (ReplayFast.packedGroup 6 0x204c5be8b81087213345bc83ff0c8a19ba552c0db16f9256606d8f8b01b22d6a43bc70310ed251e22e840d203d034e5d680d3182524e60ac815501a7096406948a19142211c80f471d8e3a1f0a452c8a5009a010459448a5966e00fc5fb411586860ce408a8f8b04c5208e5ef8c5105ea41e208ac115104605640aa80d7114a032459148a581b60452326c1551fc104564118331068608cc061864d114a46ec0128b651642188480d88011e7204545b4893780aa41ea08ac6f316ca1884012901b1006225c08a91c517090456320866f081a101c2078b7716f22e04025811516be04fc5b1482386620d0c11980c30c9a22948dd893716ca1884379802502aa406c402882312a62d6c120910304fd24de2c18595018601042438331068608cc32688a5237605640aa89370312201444f88af01ae03245d44937808205640aa8bf708ba2a9412080c9173122968dd8b8d114a010406d8b4e914b2e342ca8583090e1b7463d464d86620d0c119859502ae160c0ac8fdf090e193463d8811171919362c1859502b2055c7ef848701860cc41a18233007e05640ab8fdf0c9a470c408c20f0dbb11744f5464d8de61a04024803f02b2055c7ef8b7716422d7c30f864d23722da2326c15902aa08fc32680550352203c4088f99114a3f3c36e8b8101a62d6c2488b79027e2df47fa8b6281870cc41a1823302ae0ce40ac80c3126e05ec0c18fdf2382008c1d98939128e083c8df8b8d16ee2de45b491bd04be1bcc11f8b8512fa076c33e8b21080225b24a3c34306722e2465f894704be307411f88ee928f070c8e3493986620d0c119893702b2055c0bd88e9004524de0618331068608cc0ab833902b224dc4ac893904be05f401191bb11d124e68dd815902aa251c49c8cbf048203245de4939928e05640aa80d302ae0564610817d00460ec449c51bba39646ec5c44959926e030c1988343046616540ab83390b06056424383b1004605f412f89531842251c8e589591711472e104820f180130868e58241047a30828e5c5950b16160c2c88b9d047e2efa4a9c15902aa034a49bc0c306620d0c119859502ae0ce42c1815902aa31045b68c4517e2254c10984870762008c0be825f1816251c121845b81a62e82061c331068608cc2ca81570b0605640aa845b18822db48e08bf10426254c24383b1004605f430289371816472c0c48c311002194c0318f39035208e4069895701862e824a9cbf10426055c0ac895308ba30d461683b1004605f42fe91cd07b547065b68c410b2a055c2c1815902f63f7c0118487185a1174485495996d22d6c5b2823d0416251a22dc45b06620d0c11991c102ae05644ac820b041e2d940bd802316fa3e2c304860306860ce412e91d092b30cc41a182332382116c8e985830b2a121c7c58958a3af0db41c7495382ae05644a98955004547565be845d18d925661a18157067205640aa825d128e24e40118957126e47544a9493982aa25644aa893923ab030c5d4845d16b5474e19883430466055c0ac83b111ce008a8e8c7050dcd473e7c5825c88b7055c0ac8b8908b6008c0bd8c0104120cc41a1823311cd4736216842f03d1472e7e190c7883a106c0f4445b86620d0c11991c1183a2e24365815902aa0ec41d98c77191a00cc329806308b6300410486272036431c400445b88b632ec0ed91c781b62d2a863cf39205a431a22dcc1d076632340318653076231dc0198343029e0ce41ff8619238e211c42790cd203e22c41f585a108b612c42df87dd10be125c05b823d04ba23ba8e3c0630ca605640aa88151f4a431e0d490c7177947060ab815902fa008c8e08b89238e30040e08c5ea38f082447451c18b0616541d88487076646fc105862112aa47045bb8b790072471c5c286f70c8a0ffc8e4d0dd10f5471e2c185950762121c1058955238247160e68b72a3830ec422e8c6d238231d40e791c381b62cda8e0c20b0dee1c144b151bfa37e083c47451bfa3722d928decb8d17121854198834304662db40ab833902b22da412f823f128e082c5b2817b1fbe008c5bb83b316f2018c1ff84c4928f055c0ac8947128a008a8ddc20b16c946e60e08b72a36f1a8c3568610a36b18cc31884f0a3673d843ca42dd86d20b741c78829107146c63c586890b2d46be0bf817d04b946b624f83cb089146ae093812d004546a62998537096615a28d3c4b30aba13ca8d2c1b703d109961648264a34707ec13151a187620ed423f519f8b3a45b28cec7470e9a18428cdc5bb19ce40042eb4f4b83e603047a551998c0217d43ac51978892110432c8faa9e9709b41bc86db1e95339e1ba8ce68ff302fc0af87f90bb51fa63f4888aa32b19c41f6843ea32716342c38530a3231fe42eb518d851246328c7ced91a46100477550eb8dfe43aa8c6c1af04c1462e2fa85ff0d8e1c6a8c4c68508ad099631c81a084c3099419b8260a01316743e89008a30f1ac423f5185835e0c328c1c1af2303048c12f42478db6091a1c6c38d22ff3cbc3d44b118e761cfc588517d8b3e3e22465c4bb01ed21a643488caa2f70dec2e487aaa2f316943ca51778f02363c3d451759e6a33b28b9c8d9119633b42b58794a2e31b4c3d34ce78b76339a3cbc69b0b4a1e5a8b7c5a5201145b6226845e91a71714469486990d2134a8b5c1b920c545a635786a50c21459e1b790ef8b82)) (q (ReplayFast.packedGroup 6 0x32ec1d08c7702e210244ac417182e22e247c58bbd0c9a03545a5464d8c9a0e8463b8583194616445c6803d196613cc5ea84c9148d19367c58bbd02e22e2406a808516950e861d08b4b0c9a02125b4c0d51711204e4528cb28c9b01045a583a1902205c685c8cbb194605548e88c770c322da464684cd197e322c012803b00862d2c5ea840d0742407c4098459196602c48e685ed095a0a440b843a19946474463b8f99112e3d6462f8c4107421932645d0b91976328c5b48c8d099a32fc32083b323a231dc30c815702b206240559087004638a41018c1d02f62ef4600805b048600e46454f4d9e9a406a5b4d0b91976328c8e88c770c32056488191d3229e11645b480ab0406088460091d58072451442487cf20352da665181550076010c5a58bd5028a2da4659514f99460564056803b00862d2c5ea8145229e32ca8e8c04723a1474e651840707fe2d2c63b803b23a311c481e51039882440c8698b4aa39b0d0c1988159015a02c4022822ea17342e45a58f8b177a44e48e5c0d9188120465c48f8b102144e60ef8c5ea2073e2c875c0d9177942e61a1833102b2076c0f080c3045e00ec055508782ae05640be80770045418601d80ac995f05548438c5e916705544594c8ba206406a638d0c9027e2f52610c14317d12f662e4815e96f318543374b6d986a329c83d8c1696c73cf41c74b5f881a103c6384b5b82ae42e2590c15502d92afe2e491391e6e0dca552c2db15a12a6e33090ea95132a6c5448aa501ae03645904aa595122a6c0618abf16422d6c552806d16c605540a18b6917012afe5448a9b02aa036c55f8b3e95132a6c061806700d601945af8b6d171a2a245bc80d717592db65d880d716f92d7e5b180d7172d2a2654d80c300ca2d7c033858b0b2201ac297815502de05b419c834300d2097419f850116da0c1c3d986e918422a2408b8ad096db05548e34b5fa0c22e0254dc0c30686162c19c859102aa2db45af8ba101aa2cbc61a806700d201ac5c68bd904ba30c461c852f0a02322c54480c11535322e05e8a0696bf01940368b2f17b22d7c0a18c38990f064404240c38186055455f4c7598ea322c1ff8409190d31d66348c75080631c2645ccaf19151fb63198041085e1fb2657c3fd195d471e1d2816c9f273e4c80f51c5883a41624a9c3430672254a061cb7d0186035c7c58bb0a3871e645a951c18c52404e37d9012a37f3e2c5df51bd9936102c63651b9845a1b128d2c1890cfd254e12f8952a25705540b7510f8c521b0c2ff867e9667073459951039e9a06a287dd0fb080a100463850fb98d2102c6434b658056009c5b2426580920992875c6ff21c943761fd84cd21ba103c20684071fe9437659d83ff166d423659f840d18d9418606b8bb49feb31c43818c6898f718cc63d4c139f162e625efcbcf182604fc5ef4fe18c0e1b1a7e7c6fd0cba3ef263dc46f21d5314617c8132989b015c1f54c498d0640c2061c0c318512afe2f8816e81872afc0618c3d02ae0554624813305f21df46264c49957e2f646288c490a7231ec0ab85830b220424846810698932f640618c3d157e1df4626814117922ffc3bf8c4898a32afc5ec8c51007a31ee0a08bc898a32f640a18b2e9827055c0aa851d02692e1630c861b185a01345f84b5f82aa2da461a4abf986a2e3461c48b982ae0564306906090ef18cc21587ed88de0f6a38ec70b0d8505de31481768313055c0ac910e822b17fc36340c3986a030c0c48b2f16da045461c81570b1616440aa80d51742050c8958c2917b243ec7da82f90a5904560618c3903122cbc0a28bc881872db41a183390186195432d825f022a062459740c3818630d422dc6290e1a10dc33f418983c630a20bbc70b0cfd04560ac815501aa116a061c331068608cc061811518822db455f8c2d16be01340258bc9008205dc61a8c3d17e2084c597842b03121c74618840713d11c763f68b8483132cbc0ab8155027e46940998bd882ef01345f88c4116da06244008f3900962f240208b2f001a003c0aa8c35182605dc618865b181638c409f82d720f22f620bbc62d17e231040c488010c4205dc5e48c13186221dc1d58c410b2a162c2c185911172311430886810c961c72609c88f170b04fc5ec4b5f80822cbc0258b7717912afe08a8b6d1882030c30f845d16be084c5f8803f00922cbc5e48abf16ef051461c4abf807e2cbc0128abf203e210c79c8049179200fc597815702aa04fc5ec8c2920f204d40e082d70a3a302c7188c30957f0fec2068401157e30f25afc5830b2a0ee4243811516da310422e8331068608cc4f54abf9f9630c24accb8d1965045608a8b8901ae3e2c5de48a5971a328a408c0d517791c0e20f84cc8dbb0514659411581860cc41a182330b2a160c08a895916be2ddc5c28041090e1b7440888a518e231b421d842318ea304c63446dd8b0601042ca848716be083c36e85910b06010401e84f3041e2294638870323aa2ae42a88abe8e0713346348c1318ea1c0c2534c138c421bdc322840321ba06225c2c0c3022a25645c24b7786620d0c11980c3022a25645bb8b8596be3e2c06b8b2296ef2d7c5bb8b85171b05545b44b85808231b25bbc5830b2a0104243881096d317b40b74b5f804a2c84020803f007a2ddc8dd8b6516be2da45c281e316e52da630f86f710f620244018847112e) (ReplayFast.packedGroup 6 0xe725adc1711512116c0ac80ad12a71af40554939802e40da247c48f1869165611b8a88891f05c424784751511123e247845b805205c400380c3008e165461689390802102c6188c351872196422d49398b2a24e4618802902e2053c61a4939800e16540b8802900ae30a40e68b5f181631144a988d51741165601485951272073406c8ba49273001c411c7cf018516562ca817100522d7c003895301b22e722cac007005205c40d18b69104624e44a980070186010c06c8595028a2ed249cc70d16b5208e00380c3008e208c5b48171005218a403d89390882404a5b4c171005220bc49c8b5f8df62d6e32a8fbc9697194c6e749398346001c4a98848905f001c06184370e1a11d42534823800e030c0148171029e43540218bd3028a326a0a7c6590c521c34210867e805301ec0b88a8900520fec87c814f080e10348468b5f18d22a84003804317bd160e0bd8045004500a6014814f951230f40aa814f000e036481d8bb8829f05c411b8c9e8167011c028c47b207900a6544807b02e2056402883b30b060094016802b0052421c56d814f01662a4c115839c8b0701445448583105e208c5a5882f07660f848438047008631b45e781451fe9208e54480510b060ecc49c9087008e010c4114939951201442c1882f02e2055c0ac8b5b1fbe2a4c03c8ca7186a305c30d893896b73e2c61680d917512a4e31984ec905f05c456d80072079160e0288a8902e2160c0038071046e2a4a2c1c82f00a2160c5a5cb4b16b63e2c4244b5b82e2204e1a1833910252d2e0b88343067230d4409d1cf1025160e4178619151201ec2c18c35154201140f44aa1846e05c22c1cf8b01b22e742c1893980aa1312417c05107662a248438045105e01dc03d8343067205547c58263102e07bc18b816c905f0ecc8438045008601dc49c8595105e2a4e61a884981b22ec2417c17108ea1c0c0588203105e03645bb482f973244f45da4595979203645ca45838b2a162c2c18591237d208e0aa8bcf027e208a3e7c1552075123e81e8a88829f2fdc5e786350456068416081ec80a32a24247814f00a200940168b4b02e1014603d817102b201440568237015620bc101822b10921f3c1ce482f88b220ba069c22b015501460b880070086034c058845900a23e64417c8a515b5034e0228043000e080c028880310f60364609405180a2055c0aa884d01b2034c32283eb09fa3e2c09a8b95027e2e5a069cf8b175901460ac815500ae015402880d2829f30c402b817102b22a840b8814f16b51f3e3e7887a829f191404d814f008e01145c28c2d17e22a4c058820310f62004404901d108e22c41f5901f089a16fc4174a9382e211d461a448f951205c45498c31188a015c5ad8025091d2d6e11b8c34891f191404d8171029e011c0228c2d17e230d423a80b1040621ec4008809203a211c2474a9382e216542c585830b2203645ad8b69177e329c549823696d319140b886f516d22b6c81e80b1004a011c022820317ee186c8e44b698c8a015c04d814f005a3d6444b88951f324074247c8b107d6123c245882e96b705c46488c8308ea08dc8e880b1004a0114634820317f23d647ec887a969740f456dc47508f631b2550c025005a00ac6168bf108f608ac0594a93800e3e2a4accf39203a419c71848a58c32407a36ec4170db9204e341865f0dfe1b9a408cfa90f291b7623787ee87431e64137c3a30f6d08de23a903c82e305c465182371696108c646843b1976191421c8cb307f6055c0aa826f10864074841877d17d233240338c5118bd09be0b88ca3046e2d2c21c8cb3074231dc36e8c010c4e00e41fd8157219a09bc2608bd50c9b00f4084423782aa08dc659816f0bda328a11bcc21046e2ef40368f8a846f03545c483a118ee1b746008627007205c41fd82370c991b7636e803f1696001c02288108dbb1b7465d81d918bd1b7636e8b4b03ae317a36ec17b02e2328c0ab81590dba32341d9841f004632cc03a8c208dbb05c403d866b07420f8445284448c9b05145ea43a187422f540258ca302e210b465d842b196619343bf8cc28c9b0e845ea815709de04221d0cca302e210bc5a5842b0db905c60b883a118ee19344ac8bbd00e20194036881292b3256460e864d074231dc0b8800719460d0c1988339067e02dc5498be900ce01d45a58c8d080e101465d8cb3229a432485f8bd519862b6c600823505a6317c15681df1882097411e91bb15412b6e864914d06860cc419f81d503b208cc1678e00952719340b88ca3152601ac5c68c8d1966100c65d81e318bd2a4e5a583a118ee05c4003813f02862f545ad8cb292b319341d08c7702e201dc0348073102732345a58be9080e101465d8c711965044e08987c48c9b25645a5817115262ef40368be90286204c3268cb2952725645a583a118ee328c8e88b6892b305540b8804f1946162c2c8806500d201ac0338b8d177a30746468be9196614bc329850121062a4c42880bd1c990e860b883a100d22d2c6578c4100de43aa1d0ccaf02e20e84409cca318822d2c4ac814317d201b487543a1983a32bc62083a102e2328c1a1858b06721644032806b00ce2e345de825d191a2fa4659852f047a140456d464d994605542f690ec87430e845a5840d080232ec646913902e201c48e58bbc874305c40358c8d07fa204a0b8cca32172)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe6150834897ef02f40af4be9879a1d4431e4be386923dbc0fc861085670d7c1594bd5a08e2f54038844697bf3cf41c54bd580ca411a5e9c01902712f3e224843f00d63eaa5e4c3c708fd2efe05f85c702bd0ace11782b306911d2e138874a977b028c8b64b9d8d362e725dcc1f9228520fe3ec838e90370d448b7881b11a20c9441f4bb5870a0d225d8c28f031e231c1654bad8b1a11fa5d4c69522f12e960cb81ee97430f2431e4b9d8146085a5ccc29d21692e5e0c781ee972b0d7c142819d171b07d41174b898dbe1b8430842e587fe0b921d0c71107412de63238b788ff316e43fc4b8586f2456254dc28515352e062e28f4a96fb172477d4b7786be42ea5b9c05522a52db601c912e82a7016c816408b82a6022a599c5c916652cae1ba8b2a96d300e48a2446580c611925b2c5a322c52d7e20590d896b700dc7f1479786ae1e5a345c04b0d151d761d9875c9113018444447438e861de43be8ec28dff18d437f40ed857603b2264c63709912d5e1d9908696a710d48034b4f809a38025a5c37b1e763cd42e48b3302ba1d7c0888530968f06d403281e896670dec3d44b2f835e418a595c5c119f92ca62e0836f0ec22c968bf839296470d3c13b838a962716ec2eb4adb953618443c482a11ea52a6e0d986e11f052a4e5c18b810b2d25ce2e1811902b923562eb90010f5112261c184888af311342d08578918f0cf4196818f045d212612f8263011a3c42411c35f1cb60b32409c3511c491f3e037904a8e1b14143ee46ff808a08ac0d046e788ce11dc2cb45958c623122172c645005a18642a9854b1fd24332171c2e506460b8a076c0ed1c91160e02a8f7e8993012c85144c780ce3f9222dc5590aae152c58943e982ae05642c1439d8a361dc211bc6830313197c371414f8c62437a059c5eb0f69013e0038fc2805f0fa40d440298052013c59f80b3005e00a40278b43151205c41a1833908ea06240a7825d04c60e745a3823716760ecc8438a93004a010c0228b3721ba2c9459480b10992080c89742378052013c1ce8b4702e202cc1a18339029e098c37f802f16862a242018237008e1f3a1cec17101660d0c19c814f04c61bfc341825d031200a40278a8908ea00bc5a18629038a45347e6911d0d7e2ca459b8b3b040600e41fe912f098e470a0a7c029009e053c599814f02fa0624014804f01662c8c0178b43165e2a240b88b47073a2d3c12086f50c82116c59d83b3210e2a4c0218b37164a123e2048ff888b7055c0ac83e1080612444b98ad90046011c222439d829e2a6c0b8414f831200a402780b3164600bc5a18b2f02e22cac11e805b029e2cec2328815109e0e745a3840311aa43045a78b570dfe35621cec029009e05c40178b43031202cc5918b2b00b6053c59d8a890e1a453459b83fd11aa2d3c32a90e4829f2cac5448b2f1526204c59b8b4f073a053c5a3439d8c3210242624189951205c4003823681672a240b88823000e08dc0148b3f009f013c1fd8b4b02e22a242ca903d0dce11ec1ce8078809f2a245a5802f02e2056411b80ab0dce43e410180b30312013c035806900f20e7463a865510910e760ac80ab040640f422c80d318d902ce0b88b4b21f202cc04240d38c4e4752059cb4b207a05c40ac80ab0d56080c22d8237009e01a4032839d109100be059802f00d6109c06940b380522e3459f402f971a00bc0148b3e805f02cc0698b8d19062e340328bb10166123c5c68c3500d2019c0278b4b02e205640178a8921f202ac05686e718da080c22c8ada805f0eac0b883ff18da305c5f18633118e43e40bc8fa509ce2df4407802f17a5123e5c6848f193d034e86980c28167123c059843308722d2c0698c9e9697001c01d80c281a72d2c0b8815901a62a225a5ca8907f6056405684590156080c6368adb8c32475403c4aa180c62d2a459c06311a902ce459848f02e22a2455080b308852a860148a8907f610ac3e7cb3702e211d411b80b1004a010c0228203164a2ca4417912f1012133c4238b530c621e643e748b387f6123c014817111662a845448b2f16762d1c595806315b6474437f8b3720822d3a56dcaa1091e2a240b88443008e116a550ca89154205c2459c171116601a40618aa18076116a459c6ef07f6123c014817115122cec5a38645167e474423a845b166e02c40228f6304062ca444b8803105d123e014848f087a10dc59f47cf8072189c8a290cd08b2130486f448f82e218a4247915b02e2470454487cf000e05644598203015522ce0b887cf000e013c11b90f9109305c40ac80ab045601e4636882f10023ce45b6482f8072189c80d47cf805205c406187cf007620bc59f47cf82e2123c31491a4891f1c2c0b8445b82b202ac028c6b5015900a6544802907f605c487c8051237a22cc62b405182e2116c11b402988b600a45508a88805300a40288c82873b0d0c19c901480a32a2402887cf1092123a028c48f00e22122014c029073a009c0288b6503b22dca028c17108b60e74015802d15b601445fb4adb82e2116c373c15901a50e7622d8171151208dc1ce8a89091e1b9c424815500de40ea373c3430672055412f80cf10910e76544848f02e200a431486830df62d6c35f86c108ea08ac1ce817108ea195437d86830dce08e456d825910912b6e0b8847508b2015c60b8adb08ca3d9c8a2439d80f6) (ReplayFast.packedGroup 6 0x11c8364daf8b9e05a2123c3790182091a6d1c5ad08fd36662e7812f02d13326331876e95ff19943b7424583460912269c57310ce134a57ec0c101c1037606e817495cb07d4140822e95a719540f346718ce21c6a4e0c5530fe605324bbc5c51cf1250e032806904b9208e19e82b9045d1e6e3b1878081bb03741af828d0632063c3cd837f03ea43a47ae822f05421ae435e879905a2422c87e826304ba0074624479b86be03741468319031e1ebc3c38cc910460a745bb82cb21d21d3c3a3874d0f361e641a1817f03f208c4861824b061606dc30889c10eda25dc7ad83790b9e40b44a1482381ba0d7c14683191992063c3d7878722563dbc41186b90d521af43cc8b7718a20b441508f5d0086422c87e8011003a18446658afd2096196c0f7808515ca2b4c57f82750da63a0c21c8e9895cb366457287631d0e3b341208db0904703743c3835f19920a3418c912b1ede063c3d788c7104608c41658caf0e9e1d1c3a6804302120084009861119962bf4825865b1b462b4c57f82750da63a126d1ca751b331d8c7438ec90dea3b32665c1e703ca19d40424cc9870205ba584c3711ecd2c0630186090dc5066e1af819b16112bf633086e495cf1ba474247e38ebe044466540dd8f720e6c06e87b88daf0dec2e48cc922f5037606e816e89f71d8457e40dd86be037414184fb02fa07d40aa818f045e249436b47e19c2a342409f8de08f7f0ffc68d478f86f62c0227dc0dd05063e0c18c818f03ce132638087b484970a741834249874a1ee20dac07f0ab2052a06ec7b9074a03720cec44509490146028822c81bb05bc27d87bf06be063c829817d02aa24945048249053a06dc5bb8caf05961cbc07c80dd03de067430887210e920c2c8618a69025e08c42d18a6f0d2214fc812878e81bb0d7c0be8155124a063c14e8b77036e06d40d1807b039e3fd404280dd049609d453a8ae72072049418581690e42173c3b6424b9b46030453040dd86be055414e8caf124a02dc0b0830b0ebe1c84308863117d208c4117904314d2026c0f880dd04ea29d464686cb06f2092c7a387a681bb03743f087e3103a3d04122831d1c490926504818f034628bc1b884c903de196c7dc806f00e605a42e78a6114de030436d8249023a09d46cc870114e91326504881702fa068c0e780691c0a3ee430085f50992298406086db1b5d13267fa8085141224940c7835f209e2ddc16590a304ea29d4646875320861324274870f087d428e5048a2f06e20924530504f867a0a7c8278f5c833b0d7c0ce5053a0a605ba843c0670265414e3df818f03ca3fd40f3835f02aa421c5bb82cb195e18ac82980170026005408487490f6a42363398610a10f231c833c70b0f69414e042867d0f69411e8079053046541063b18b7ca02b0cf41164ff5831e0d7c01e803b1fe9401e2e78770833b067431582cc9d3f195c3b745c38012032225fc4bf0b2d04862e1837b16560484664437786ee40b271fc37921dd36a615b83489a1f0a7c1a4424984923d1c7004b1580ce04e23dfc28d0f7d2c2601d822c89f7401c58483a509f52c060fa825d1f0602dc365901517b127160ce882289f713ec0b748bf9ad2341c06a8da88d3f3a8c74f86f11d4113ee3da900716120e0434f818f06be0a741658b77051a22fc0f7867d162a13ec03f85591a1522fe4e289c702aa0a74809818f06be0b2c07c8b770e5e01ec01e80850cfa079c0db8ae720720494081830b163a1d7c2a98781117e0532573c22f06921e248b4469f96120a341c0835f02aa063c4e389c50d3e07d411786d78f6a2e543528ada8d3f2c04146818f04060aac57387b50ec6410434f81ef1a1e19f403f8b148d3f3a1c34f8701039e3b3411f8e668d3f38fc37781e71d92381430d8ecd030e1b5c402889f0d3e00143878ebea083063c820903783de40dc0f35041831e19cc385876f0e42208a81bc069209538160348e04a05b1b4c5fb90159e6e45ea809c12b2275401e1c487b8972b1abc5ca4ff9822205a2124c6db04913fd67ae833d05953f9603f855902993f8e2e483728493030412446fb870607d41af818f062a06bc1178f830df6079a7dec369071d3e2e19e82d29eff2e045304f678ec645c27a5c6cb21a13c462e287a89df706cc12f4ec3831e0a3c1184ea9832a0b2a72dc6910f3208540c182cc9c9b1e641684e018b8a3aa26e7c36d177d356641f88de99fb0fbc2994ccb9666332679b815c998715f42c68486997f060461e4cbb88ba3aaa659c57b22a932be3c581f906912fde2e48bf68faf1f5c0714ca785420b2a651c4071d6d057e1bb815e9923055c14f8f52988b031c6224bbd8e72154c6654833a2de20cc5de4c8d893e4342645c3c7234d320e34d80a31ad508d611a8711045931de3a982ce98eb0f1c08f4c719e7a057a5dec5a50d362ef2636c35f067a0adc1164c69823a052262fc3c9179d315e19e832f06863082628c33d065e0b32622c0c500453106150872c93871fd441e49c19382270c3084c3d853e008a61cc35f1ea63dbc1508610986b16b41e38bad09e130c63f9814a985b07ec01141b18362031c13047d78fae20f2100c45108a60802133c1fb04cd30a6023844898433dbc8538348983b0a5c19e82df0346099a60bc04520d9304e1b48f611025206e13b881a917f1fdc45f4c0ba24a0b8a600c18f03d1)) (q (ReplayFast.packedGroup 6 0x1ffc46e8b3322f61d7c3659180a1b30c5c143837b0b922f640ae80b702224356244833d165d0fde13b8392849f093c14a425584aa0fda868c287024706bc091918502c21222822c3750ece411459550c18d9621e285dc62f046131d624f8c74a1730f4c31e50a5895601e282dc4b30ebe14c282ac29911ae236441288290fa60abc17081410f01413e01e8106a02f17d43aa500786ea44227fac62b0ea93e4e211852e9d9b006c00680ac89f71d8c27d4ec78da217143b08f350f49363e6b88d0901aa36aa653c36f22112b1678287791df92b0e3b18dc4824b189c7c940a182ea0e9405040dd800e0422050cecd0142049406e4ab3863a1ea2092c3a7024908166dc8d7f01aa3482092c29d02de04ac1b0837f225615c43c38f6f040a2acc59781af02492ace1b0800f233a1d1e16780490599081614e81bb04960c240b0865d04c103761d380a122563b1c766837f01ba05bc3a38ac3067a0a8414f8ac50f3e081455983610f0e3dbc35b86a71b1e059c6538f5b032a184416881b31d0f00f40f24d8f84ba098c5809030994f059c7ad8c44840b0d840588ca70d6e0812562c3610f4616c40588ab295871d1c0508ecd06fe0d843c380dd069242ec561869114ea405c13d8a2f14c20dd41064ac386c21e8c2d88ab3a0b612a46b8474781421d1c06e8a75156609ec85c8a611d0e1b447ba8e8495672acc56183750ec644246c78ac4840b0a1c348802906fe081485d8fe320da2fe4624825c9fc7007400780aa9f5b17241bd815c9d970d843a785af0f452f661bd8bd89d8f1ebc0504d7987aa04147d64c2d871e3cf47f14125861205840978125185a183c302876c985b35dc3b6860d185a2fe26bbc6030cba099c0114d738ada142a050c0a10f71358e1f6844681430e9c0504d5f816e36ba6a8c6310d8d028605087b898430da479687630b8a45fa5d0c36f0b8a0e3c7978cec81430e940504b7184be09840fd8f3e938f1574259898d878e3eb2095c12b22d5247e31886c0833f067c16848d382fe05f412f4831a2f60dec2e48eca8fb718d436047cd83660982050c0a102e91cc636587a48ae31e2c86d40a18f6a15c405087b4841b1b444694205994e1cc2050ca7706b23b341bf816f02aa028410687db040a1f323edd0550f9b42e4743420da02e0d5c766816f01421f344908925217230ac5de820d14d11f36766816f0362405c1ab837f014242e44908925177a3a1c53487710e4212cc3b781b30ce6097c13081e7067a07ec0b082c9032a42923e5c4b30aba1cde2d683c709e11cc61bf835920da42ec13142e782560494011420d85aa05541bf81b1041a0b9a050c1750f6a02842b8c3591d9a0dfc14e912b02de1cc416782cd009215c43709013035e2cbc1848161025e02d4244876d068a18341734571853a15c2398c1af165e15c4184812f108915c659781612319028605087b485cf0dfc1ac8f6f059e0d240818c2c85371d0c763420d867a0a7c62282628237068c17340a197422a241ac8ecd06fe20c480b80a1131a1c040b78d77023608163b88f750b9e18341508bf9059e0b340fd80490c1e09547fa411b9af21de46b940a18556036c10780d7040a083453b809d0142248c517891f217245cc1ba87f314c217145de8ced11ae1f6c7a086d50db21e443ca87310e6e15c443a85f30f821f2c14d81010f9a046c0a3498d90622e840b78d7714ee3b34544898d06b2271c19e817f18a20b3c0ca8739124a29a40818c44938f42e44e3498d86fe0d648d7826304c2468c19e834518a20b3c02481b10366065c5b8860d131a1dbc3b18d7896e3008c61080eb01de05a4803872c938f2a241ac8d5f1d9920c65d09017217220c438286fd20aa00141078d8890631cbc80b8831041e083453b8791145e298446285c522e920c6766901702de42e45d08a89138e058482781f104a229dc1ab8a2f14c20dd42e28b711ac6354467682d91061413e1ac8d5f86fe2fe412f81b30ede35e24e3cecd06fe405c85c91af04c609840fe81b3138e17e431881970ede00141058d5e938f413c4e386110e4235e2827c357124a2ef4308874914d1405e06e89f297d319ec2554ba181ba02c41ac8ecd06fe2fa4653906d015646bc00e815903f6468c5fc8ba113e609ec53a4ba18e021bf45c481971742405a5fcc78917f1329e021804505a12fa61ac8ecd06fe03744f9827b14ea42e485d904f194e00ec83680ab225646bc13180110032007438287010dfa02145f482a11eea0014105807897d30dfc1ac834905961e240848be9171142ee19e81fb01563aa60218ea8994f02c41ac837f209e07bc0f2870b0ce619e4380817d04c6450c836800f0086329c308504f86fe0d640bd82b90c72065483680ab04c600740ac904f171142e63b18a2e9f273e4c0c54fdd8b5a3f7282dd05b13e50fde04983f69acf34146d380d51acd3fe605b8ff8a16b12cc27c84f50aba43e2438c8710a11429e25d8596a14703e40a64ac58e5e1d3c3c0855315890e461a78390a0a71cbc07c853e8a8317043b38b2b0a8212c408e9160a09f1e241a4502d859618e4167502580ea04e2809c38520252ed614e8bb49feb46ac0b44f7f86ae38927b3c1e703de01a47dc420184020d227a3c5b10d621e8a4b9c8dd0ffe25ca6b5c3a71ad53b3606e89f31efe2822741c38902e939e61b783909b63) (ReplayFast.packedGroup 6 0x4a4c6159283112e3e6479c878b00ba018c94e8bd1183e08fc9488c92983f069c16b88c897a30d143c4833b0472097c0d3865d05ae4a1c3bb8c6b0a3e18648668c890982177c84b8bd11e92325202ec1c303ae4a6400081d318564a0c44b8f99068a0cec94f825f0cba4a1c60888a50cba4a1c6088c1500ba2e7c033878b0f1205ec0b0903b01961b8c5b5801d1712117431a8c1ea53f305402e8fd3173d4a767d28063175d4a6e62a8063181d4a6694c83410676070c0eb830910154a660e181d303ae4a4c6158f39181e3e945d352978cbe1bb294ac77d18b54a4e0eb81d3185622540eb81c303b64a0c62e52918cba1bb2943c78b0f1205ec1d8863b0c214a0e3c58593068e16242c0817b25060ecc948863b0e4e4a1a948c78b181e314c3238f591ec6318c3778188a51733047ac8c78a5074a0c945928d0f0e314c7b186ef18b24a3e2f887b4a51b19143238c14a5171e2c3c4817b076218ec308865d250f4a1c944c77d18cd4a1e62d8c67211e4a163bc8c64a507315463186450dea3d64337861518a61fb663087ed18b12a8611f8aa0a503186430b8c7ea4ff018c017527d8416406a93dc01108ad356e1058d5aa4f318dc7a252778caa19840f4402f8c8e00ba935c36f0b3e49aa457c6d3200920461ab86971021189632986249143117401988a1115d45fe1b785c122fe48a293ac5ad090d49ce2d384f08aff16342bf84f0a4e3172c837526f8b5a13c206ec01301b93d162d3855b1e8949b614c9044a4d70d44589883f907e222a1cac6d1072a49a637c88ad1109499e43592658aae176a931c38f107b477c41e5261871247aa92fc65920e9486690c90eaa4bb1a9c8a1525b869a0e3a434c5b70a86175a3a0cb650e8221a292cc37911a9434618b90d08df70a1437d42e580ae0b92700c3791c010cc61a180290d220cc41195257805601e2043c06d010d212646988489023167c4084acb86ea2b2a8a7c157229d271631589c4a00716ec80185d6a4ab466c519525386ae1e4a928c0190211493e2cf8934a49b0cac185524b9e6a339a77ac62d1de9492648c87391269057e05e815ea48f359c06c80d719a9491600880070155490e33386109a77479c7494cdd86f6401245fc8bf2486337406d8d3aa3cf479c6dc522b9a2a48ac696524381ae036466b52418b1a15fc27a523f86c21e8a91ec019001602ba91dc0ef021148be0bd922ea47311cc221523786de401291ac81703d941ce25b9072829701fc0a552078542481a919c40d1dad2ed60aa8bb4a4631acc7654ef5808e441a771c5bb0bb13b4e7698ee308023bd2917c17f045d48b67698d1524570ffc68e4ed3880e1034769522986a239e2913c69100513e367b18f8d1149489691289e704e22782912c27704da27f278dc74310fa3c6a911cb8301b62d12910c6731f71426631890990d8d487e315862f059948763169106a4370c643dc52199e5e459290bcf970f25218e431883ca42b16742cd8a52a4271d8c516482386be208a908c361233a1e8a46ac5bb11a912fe14f84be9fc317e47f044bf86820a8425f51fd82f647f2907c27704e22512839c29f20e548362fe860b0d8d04562fa8114a40b1fbc902520b8ea20b32904c59f0b3a296a903c7490969481627982c909e1480e8da86c6a40318cc38d4be386be2f8a8ffc59f0b3629b265dccbb1d7147f60be81e4a3f73ba477e84071a4147e631983d6a3ef0cd419582d2a3eb00f416951f3869e0d444fb51918b7a46440ae51f181462752638c36d18e147be31b8752a3db0cf419782d2a3d717440ba51e980da01bc1254c3d9ede30f41a451e781b234828f2c6010bea1d4a7afc3511ebd3d8640983511ec1478e6b482131c652c662cf859d0b362c62816c2cf0e4231de8168c76a3c3383c683813f1bad477e43585daa3bb155c3c14d039d02340c0a28dd28faf1f5c1c94bd380222f4a8c0c36f1e6243ba6b9cd731f112c760aa91dd02d10abe39782ae95e318e43aa4aef95de2c745784aef8e762bba453c8a705f903268c080c90c21170e03285c3010947761a482ff23b9436e01d903e9273002486d40c99272007406451dd81e2476e39482a8a397171406091ca97ef0de45fb47fd8ffa3c828ecc5cf21292bbe39c8aeea3ab12e42cb47278cc61c9a8e9c03f203114fe07f853ea24b17d489251d18b4a3e228e7c4392231472e36d8f20a387180485042af81f20aba4b9c37b12e643ba3f1c383035e0dec2e48b2f0fc60c227c3cf870d0643b28e0cf77113145ae0c8916aa37f1b2c8aa51bd86c60d228ddc193046146be31b8758a11b19e484651a5845a1a0c31a86bea303006c00a80c8a2f3025422b51758032004c06651738bee1d5258ec73f163931a62a58c68a2e31c943aa516b815208b28b1c72b09760aa2616c37b1859456e14081af07061e3a8acc43903d9455614081af07063e0a7b4c36f1ed10b7614c82dca2a7059c2cb514f8f120a9c1a4514d8032002c0565145801640fa89ec34d21d544ee0c98758a27303fc534512f82f605f40f351258bee1bb2742c3a51d0944760c880a904612b9e13a8ae6a20703340b450ed8bea1b92822c11d208943ae1b7838ea1d320d4872cf3521dd1f9e3f38392a1bf1cfc15750dd8cb2184286dc007019936661c28d98a1b31c848cc876e9ee306bc7b847ff870606bc143831721b2))) (q (q (ReplayFast.packedGroup 6 0x197409e8baf192e2dec844808d21fe2f8209ed2870eee191c7d2805520f611bc44a80db09da197480e81ab05ae0004312813d10ee3f6c3b28b9290ef3e9465c9223176e4224046913f17c904f631284fd0c8e420c0a2830317de2f5c09e8bc489db407431d8bc1171e3f6c276808d196e324c880908300da2faa237c05520f64a1c31d804d0eee021c0ec81d100021e2c3c4878715a22a8432e8cc110ee11bc65b86c70efe30045788ccc95432b4402a907b250e2b7432f8aa095bb4a1c33486dd19812b4637b8b7895434a1c2c182390cd21c143744777810e07640008b4903a230fc3bb80d917751dde04381d900022d240e88c3f0eee036c89b8b868eef021c0ec8aa100022d241d2877717cd2a8604381d91941262e1608b4e93130e943ba497d8f160d1419d865f20b2097437648c19fb621dc119477782863c9c6584535a03a189427e8534827b01b4075813c84431e243b6876f09fa0b5c11047138f0e3a7c3da85f1193909963b1898884433cac31241d58f161e241d990dc834f05145e34087834e000419d8341166a303c1328c53250e021c62a82210cb2197c1848c6703da31746318ad1250e197c631865918ba18fc02a877703a9088e3c38779252a319427291e483ab4a1c32c8c5d250a088a043c26518a64a1c0008b3507c2021c62e81d50ce6195c32a8c2b18ce4a4c40a884f06061c2674f8c5a810f099462992870c7e000459a8c0f034e19ac0f688c1010e3162111cb7918c21c444c54087880e1e2c3c3808716f2318411187130fb5021e2038055112a3ce480e81a907d608e427e870918c622cc0438ba691831bbc4c58c610de2318c62c865d18ce1e1c059929484cb303c0008b35034e099462a8653080223040f68c5d12fa318c4598ba7252201b4200865300aa43824bec61900022cd4200805512fa00bc11c870918b125f60008b3505ca316c3c386ef18b217ac3dd82870dd123060008b3504ca31542008c0f068a0cec0bd81d50c5e30ac46086730cea195412f8c63047e2a844b6c6d115b923066158c0f0f160d143c4833b0c22230412f8c63047e2a844b686d10cfa25f2460c701160109963c5878902f60ecc1328c5d0c5e4372132cc0f034e000459a822118ce19441a0833b06120ecc335840d03da099432f8c6311824a467b18ad18dde1bc44c58c60918301543bbc8951e7206a45b98239118109963c5878902f618440cb8ad084431e2429586630ed9069e000878906760d0418381a703aa2cd46078c5d17ba191c1108c6725320994629929112b2315433181430eee146c62d52918f123d8c377898b1eea4a4463049598c8e01544ac426580022cd40ea8c5d2532191c02a878b0b260d1c2c4858102f60ec431d872718aa09944acc95911290996943865d18c601340008b3503aa317494c87890f0e4a6c6328265031e2bc294dc6470c2e1dfc3378c5b18b21bc443b8c6084cb2d3c1998787068209940a18c5b09ca40b294cc40d080e314c62a8663250d08860008b3517ba069c0ea8c5d04421de46328265027e2f32568c7890f0e1de45788c648443069c0ea8c5d181e2f74844880f1f32000459a828f044608846308b75128e314c568928587f6103c10d8c5b09ca4a12568c615181e2f748448f39112a1d7c3238bd10cde2b44948c6f118c5251e0138615128d474e272875293171e2c3c3898a95a31e2c0c449a9991231cc65b865f250d262e11187da834f0d0419d8307000216242c781ed00ba069c32a86590a6e319c1a2833b04be0d041838c2b181e2f7462a8c6305b6141c56841a782f60d0419d8307000207b4317805d0f161e24943861103da26a42c4858f076614dc1a0833b060e474c0d3929113162d6464b84011901262e4c5929785b62f72948cb2d182a100460851d38cfa3a7a4c5c76113153a7e3c385ef0f692f466078bdd18aa224463349a9966a2f740a18c5a834f16242c783b30a6e0d0419d8307131226a43b38c66834306845a28c89080231ca0d0c1a11672101463541a187fa102c59e405d8f123a7a000c1c303a6075c00083fb00ba069c5e88cc70341307e8e98c9c834306841a0833b060e16242c787ed8a5e1dc20d0c3fb007e0ccc1a083f5252218ec10d908f09ce0b3c0d083f525220fec1a283330fda31643488c1ea527303c631929b20f54a0e274875297a3069c0eb81c317a24a0a948cc5507fe314a941c5890b1e14dc633834106760c1c6078bdd18aa0b6c2838a2ca3a710246374ad1847e2b4284dc7870f6d425e25087749e9332141ff8c6e983f0f041194bd1800201ac1fd913097571e2c94b41a780020fec8e94001800201760ed81d718b900069498f3903ae074c3c58c2b0002069c3238bdd00be42240d4907b18c6319c11c92908003070c0e981d718564a0c44b8f99000218fc323805d251900060e981d7252630ac79c8001034e3e940d481ab04720b5c0eb88c191922e9a0d3c1c303ae303a02ec3410676070c0eb805d06120ecc01f878b0f1216042c7817b250e18446088639032e30945ad8bc7098e03ac28e909a80bb226c2118c188003070c0e981d7252630ac94188971f323ce43c585930f120d1c2c4858102f6000494c805d0766198c1fa852b0e4e4a1c3bb863905ae069c60d8c11212e30920d3cfa5034e08e44608bb71756425c5e1405da53200040e181d303ae) (ReplayFast.packedGroup 6 0x21e6378c9d07fa321203bc1790e3e0b6c2f990b703590006043800107f63eec11d40018166021c0e08c55010e07040df8c2b02f6021c1118199032618e411b80010382316403b8087038a02e203bc07718ca08847ac877f18c61c0c62d4237846e021c0e08c52846f02cc04381c102f608da11dc0b3010e070462a42378c763154111c78b0f120ecc9214001810e07040008b348167021c0e08001166a021c0e280b30173070462e40b3810e02cc94386650382088c63340b3880e191404381c1037e02cc6158c5318ca0b9405c8195031e08847b186ef0e25088601688971f32229422c80db01b22dd48288ba6834f147c09e40b98f121e1c57840b3810e07046298087038202cc203802d05ca113c4528b5b098602e444a84070c8a015c80e88b1189a16fc27e813d163e319c2bc88890fee052209ec789011502e63228f630dde1c22059c4070c8a1e24421901d189a1de427e8c67011719943b640878002021c3bb808b165a02e4608840d027a4a3460a82e5183602cc44b8f99034d02ce3c38f6318321bbc05941a781161ddc0008b2d01723044206808709da309422784c1034d04f609e8c1b09da30940e88779184d07463c48220827b0ecc3c58593068e16242c0817b0efa309c39386390279069e5ad8bc70582042a05cc08b0172306209ec77f184902e6045808703a230340008b2d0172306c06d80d916d62e7c238908b034d02e631d8c1908560f0406d8b6a813f1e24664408b813e225479c8001010e07440458b310eee13b45aa87790efe2d645a280b905ae0be483e8b2681731e241ce8f75167a3ca45a8409f8002021c0e8808b0eee1e1c04f8b3909da2d543bf8b45168217ac90d80b8813f000404381d101162cc43bb8647013e2d543bf8b450f121de45ac813d07fe2cf4110c6630a361db209ec7890f0e3d8c7ac86ef16a21edc18b8f74813f13b4043408b810e13b43bb808b1e72225404f8407010e074409e823715a2036c323878b0f0e4a0433786ef04421de45c8823b198908863bb808b1e72225404f84070c8e19bc3778055010e074409e8237098a2b4440a80db109e189427e822108de1dc432e831525161bfc5c7446f8f161e1c0028b93047708ac3ed42218f161b8c1108cce846f101c32384ed046d04f63bb809f080e022c79c88950c8e021c0e884ed027a08de5508c4a827b021c3bb808b102a3ce444a809f080e13b4427862509fa036c568813d0efe2e4443b8236827b021c0e885930b1216042c7823b027a32d437f8a9284774a1c1f08777010e076418a818f10ee1dc43bc8669000a31ec656413d817204f211bc6ff198904f665286ff16fd027e0458f39112a203c7cc8777010e07443c48787013e08ec11b846f0c760ec40bd813c847708ec11bc4ed046e30bc61d8b5f189508de94086470a6a00b420690cd1ec63d6456885530dde32dc6448237196914d663f877f18e5113e30c840d21cd08ee3c4878708de14d411d844f082e30ca29ac6dd192a1dfc644444f84760fec20b8ad1191d08ee31d8345066616042c7821b078213d4119898a813f1ddc04381d102f613b404f83b10c7604f405c842b063208ea09ec78b0b260d1c2c48581190a32ac393902a813f021c276808b1e7222543bb81d12502027c09e8371881a31ba09ec6470cde1bbc02a8c37190a13145688ca9046e329204fc08709da022c79c8895101e3e643bb81d10f161e1c04f83fb083e30cc63580db15a200b44528b7b191e116431a822b0d8d027e940809f081a439c26081138bda15a204fc78718d631fc3bc8c810bd60e7418b87b8811701543bb808703a2022c1fd840f081a101c04f813d06320dc46178c6b20f6044a1b8c055047630dc7d2907b01cd08ee3f79097213504f609e8c2f017230da09ecfa520f6039c05c8c6b022725f463e40b981722d3a073cca9190a41645d940b9809a0d1419988c0813f30ec83d89a88117021c3c4878708de015404381d10eee04f404f907b1f4a191c0d582d70b0608e4073808b199a2f0c5d58c95119225645f6408b810e07443bb813d013e015407380db112e3e6444a92810b0608ec83d8fa50c8e06ac16b837102f21de43bf80b9075200b445290e716b61ccc3e1844f011623743d3408b8fea022c089814881cf4a04323866f04ea160a05cc78919023dd463e409f8c8e01542c18179185e13b46258aa10c3200b41d488971f3222948738b5b08b213045e580490582043407387c50172027c5d1908b16dd13b63c4878708dd04f63bb808703a204f42768647154214d46254aa18f0e185c3bf866f18761bbc3da85eb186d14d631d87890f0e0b0c3ad84ef09ca2f2c0a28c3a89db4a1c323805503560b5c44a901d09da311c32f865d1866313c844830317b630ec29a8ba301aa30dc7ed8b6e89db2dcc5d18895203a18ec1d8864700aa06ac16b858304721e2c2c983470b1216040bd88c917b6422408e8c4f189a1c9c619413d80aa41ec09e8ca9027a1ddc94380870f121e1c32e80db195a13b4568877910ee2a8437f8af117212a863c4878715e2331243bc63b0f161e1c161818f198a2e4423d86c689db1ddc043864700aa06ac09e92870cba13b46568895203a1d9431244eda50e197432f87890f0e325c3bc8c9508df0b0c578413d80aa41ec3bb8fa5250e160c11c864708de225406d84ed0cbe)) (q (ReplayFast.packedGroup 6 0x5a00ec3131fdd005e00b8925003a499443f8f3511de09962dd8b84803b0a4c496400f876a055400e81f50bce22ac141837f06b6005c492915504ca003c3c38348876b005c0b7402186f222ba007c021001e18341548f5d118e1af481f43b186fe0a0c7c143958a9a466a149c017124a00742f387af052609942ab85bb0bae21fc79a89111c0245544774293802e493c4924265a49e155c8cd88fa803b0a4c3d78265002e249400e88e9125a09ec1498fe3076a0ec425489110b62121c34883948527005c4928fe30b7623a449a859f06ae17644408f41052645bc3c9869112162d6c9244603862645022fdc59f24a50ece1d383a503dd099600b89250b3e0ed41d88fe3164e23a449a892d1f2209ec2ab869116aa1b44488401d803a099400b8925076a0ec47f18481023e40342cc85b10d2216ec48c854d0bae2204149cf41052624d200ec265003a2ce2149c79506ae23a200ec90504ca003c1d8801d0156047c452870b166909961d882930bf63b6c1d98eed12a2259c301860d0c12078c18b8d250ede100413280048c130a4c75c85fb92a218242fd871c92a318242fd89510d8e1ebc36149518526259c1d983b11dda3b6c78383ff13462544007801d015e4192149c96713120a4c3d78b7513590a4e4c4895505262d224c4c8e9121626243d7869b126926264b38988935b25444d186991359259e007801d015e18242fd8b8d0d8623a44b380a31215259e4b38d82971b0a4c33e8b4885d309441744b498bce18242fd871b0f5e1b1a596c3790db603044bb4b01800207ba4cbc7d10f29264e0008079041630da4c3c345169124f6654849117651eae1998345000208b22f3c5e70e1b249400bc5ef002d179e58085e70e1a16743d589928e1b179c58086cb0b7648dc80285d9127a264c4c3887f0e1a36647cf80b71e42265a580c5bb0bce2c0436587070dfa1ebc59690050bb20c741bc88811e8223bc596800f003a02b47c789350f2a242c34d88e88f571b2c2dd836f0f562e1e93388dc927b48dc66e893c96f34a0c1654b75914a2cd24ceceb71d560ffc757498786de0dd44c3470d8d9621fc4408f351f3e1eac3d2832706de264c4ce8997089a1c342494b738b761e922f3cb0116e61c142f34b7396e616ec36583b5076224d42cf90050bb20c744408f410f261e543488da324912dce3828b0096d7082c06949c98c3200e489449b78b7217524b3c92d0d32242a4aac9551392259c34c89b696b70ed41d8927496b302ac2434b55a4d2176a37cc27b0df12d26000822e968b0c745d44b4380020d141998283045d2cee7828ee91cde224470f49598506256259cc6090bf60ed41d88fe30902047c2d886c0966b0ecc1d88b35231e0ffc59bc4071a252cd61d983b11da21efc7754b318a8a04648c84b2d8b3e16744db4b278b3a242a2f3c5b10bcd2c7e0a687f310720e3a586c6b3171926d6888878492a70dbc4a947f586b21fd24a9c34d11cb43a487547f5853a0c4c16744a3853a0c4c1be830683430dbc46a40178342128c00b45e7876a0ec48c340178be223942d5800f076a0ec400e80170bce254c24040178c0623943c389b50bf60ecc1d8867f088207843fa8017001e40f40614af19d62140c7094add85063e3a472c92d0f6e05ac47280d112210f0e0008c03197a33045c583c3188526d61d883b3034217c421f41a1834224124b1c5cb0a5925564aa89b50d36258a4aac6950d2e2552177c2ef1d1d2b462e5852e93533a4471782131ac925661bf90288fb711641e245e18c4249f20d0c95903410ede1048d8a83430ec41d981a1076e178438a87da9317477c46747db87620ecc0d0898b076f3b4c202840f08163b520d0c5e103421c541db83b307622b741fe84031a2d17863ed8ad0876f0ecc1d8922a83430ec41d983fb0c0617ec0d0922d0cfe34b20d0c5fb0c060fec1d981a107fa102433f8d1e83430fec1d88d150fb612ac1d883b3034217843ed89a907fa101459b83b695bb34442048d1e935317843ed83b1076606844d48b3b076d26a62f087db07620ecc0d090fb076d17861d883b3034226a456883b7876a0edc2f04ad19a420ecc1d88ed71543100477449a987660ec487d8b428bcf16a48d045e18bce17842cb498b87f6262630185fb0cfd1f6e3ed83b3076226223dfc40d0f7d262668983fd1a351f6e20587da92fb0d7c0c78f8b1eb925661fd88a4918309f41c945558aaa176a452c017001e0212444c8810bb521de142911a902b02fc5ec44a387660ec4251867d087d1fde08384f68feb178c2f48f5a8fb70ecc1d884051da11f1626783c48f7700ec61442ef9d4a141c70742e985de0ba2343c6830d0e098a3bbc61b0cdd1cce1ab86970b3e1e52393c6310f3241aa389c0411e9d1c26279911709e91c0e34190ed0d7d1bfe01c90cc8dbb198c449463b8e324a3a31ac3ed0a5917ce94a9289197115e66498ccf09fe32da29acc33189e13fc61d44ed8bde2622262c5d10f690d1e3c3834689871e1c3da448b8aae49aa238c779000911be65581d18ef21dfc65681d119390f063c5834506761b8c374866104b90e7633086ec868f0e9c3db42e589fe309a11dc48b105908de3c4866505ee1dba110c787074a17c43dd41ad9902001422e8b9283331b6c3698b0c82f31e1c2f687150f6902e65a08405193902ce5a084071909) (q (ReplayFast.packedGroup 6 0x2dc0438b7d13a5039e0cc85f100b2000c0bc805d06820cec184890b025204bc44d865700ce0d14199800101ce08b43c585930b021e1c12f8fd305ca17f411b848516a6021c49f896b0c122692172c00f068a164c04c8333000208b43c58789004618440208629010e30dc11089e88333003c02c800302f201741a0833b0612226c32b875f01ce1e2c1a285930f1216043c387b50e021c2c38a825f090a2d4c04381990cf218420ccc787135626bc4b5859f0769017603385890b1e01748a3852d0272002c042417981ce00042c983330b020d042c781790bde3a7c47485690e160b342428b5309f200f43ab40598006162419d83410b1e016485981cf060e017488a853680b3000c2c4833b0682163c02c805d12160c1c7dd852e80b3073c2c785890a620164001878703320194042804105ca1c5494742e5810e2f420ccc5890b1e14c4001819884df121411bc70b0d81039e2c4833b0682163c01d81cf010a01ac0338065060e039c297805d03330cec1a0830717ba0d1419d825d18ce2e9c62d8c2b181e140c11e8aa481cf162485985ef00ba46a205ccc5d0007000c1d285f10ee9000e000800305ca02e430d8615046e2fcc1d08c028173066400180e701720b941b88c1905ae0004237826f112e2254401901d074a14d42768c088a6b000404f877109fa18945fd84ed80563f22137c6470f0e09bc33743a3874607a2237c76306e3066417280b90006039c29a80010f0e0dc46238c0518460e8c323805503563ce43db88950dde1dda1b8c19905ca02e4001800108de01541b8807888df039c60c43718c8206ac79c88950f0e1ddc137c6ef04de30da0cccb41000606620e8c24300b600ba0ccc1dd186d02e605c8003033230fc27681d08333000c1b88199186d0dc661b81dd08de187c1b88b4088df11bc059461f8f121e1c31b91d28a6b30dc3c383a30e0e1eda11bc0010c36185c60341d1994206660ee8b41081e3272073c003038e30da052cf491941000e05c878b0f0e09a407381d10332010411b863321f23b3c36084590dfa072c5bf8001195201e46508c190a2a20143ef88011e720824018907b0006029211bc0e7033209a40e883450b120cec11b806900ce019460c816904ba2ecc11e8535154e02fc53d423781ce433c0cc40898b02163c044419981ce02e400082370c3e066403c8ca1016618fc44b880310f600ac5a0463f994a321437b86450eed066630f826903a21e2c3c3863321f21b0436386fd1942003c0cc86ef04d200043c480b3129e2aec8db81e90c7e06cc3bb8aa3112e1b6c4018515171d187e000861f21f201e41048b7e8c3f09a429a45838f1615e633082590dd908de05c82368a6b264c652423784d200047dd81e88443000411b8221180508de1058209171507460008345066608b487c898681cf02e465080e704d200043c5878700f231bc01c8627046e32a432086f50a6a07447ac89c9112e11647cc88030d8e1bfc0c5863109822c4465541d184d2000403c8237195214d46378f49081a2d0403581d10a2a434c5bf41d1800201e431380390f161e243c38809108e074465586310ea61b1c26087da8a6b000403c8c6f007209a41a28333040608b443d8803112e3d647a4840d11f62d0211bcc6f000201e43c587870dfa14d45a0840d0af2080c3628f87123e116411c8cab16d2210c79c8583046d15e620686fd000201e401c878b0f0e034c43d845910021c0c35f8f39047218c42c18cab046f1de411b45358a6a00041a28593066616043c38481237114d686980650781039e6378ca505ca039c3218647046f32b411b8c1885cb02e465040e78c3e16042c9847f00020d141348333045e1bdc17283ff081a01e44c98b41007221ec40088051e72227c073845d16fe41fc5d9815303963062073c26913261a840e580e702a63062172c00100f21bdc30f80390416472205cc1cd017108861078b668333000403c40b98f160d1419d878701720b940cc822085cb196482c87010dca1edc143825c844300041a2833306761e1c0ef892504be08bc1728ca9000201e460c8ca5041608fc3798aab128a0882172c1df186d088633c81d4817313b43c380b90e0224620ccc715044102e6488892d03c6077c3c38589068a24942bc833b04be163c29680b90f6e066429a831706320b922bcc001068a0ccc117858f0b1214b46238b51196e15e449a8405157914d629a86db0da22b8a29acae10da62c6a172c53507c6254411f82e518352546566926d159106660cc896d15b102e6007858f0b1214b43c587890e2a19cc33c80b90c22269c4d2896b0db615e249ac001180a082c660492d9222305464b865100022fec3c5878703c6077c59e8c33005601544928c8f0c42082c80d88011e7206a483d823919261c0487149258e1624661d287b6922316242c7805d12160be4276852e92171e2432b876c920b1d8c55748fb80d6434a477c041203123a6000878906661e1c1a0862b16f23fd2457c4b30ab613c2452c74b1e7a2fda38ec00f046608bc0468fb08e1b0cf419782ca87d3003c1f480c28c1b27cc34c8a748c13380479b8d9c89631d848b2423b8b8212c42cd85d310fe3cd443687a90f4a1424193823a801f003c38646038ba21ef2007c5d1001e05d22f3cec710fd0ed62ab9258852721fc79a8f72802f0df4301400f801e) (ReplayFast.packedGroup 6 0xd224b0c6bd06c648ba4aac38106ba3dba028c35b001a05fc0bd801b05220144917495184ee09f44b0494f92c226ec5c08978928b056c0b64943810a07a2468c36f11a22d9249fc0ff11e524b67018dff1c89234646887d924b522861428b0c8eb7181400a8fc30a651a1e4a4873b12c91a0e4d88b291321187e63883928be719647d3458b9dae2cec5508d208a2b06bc7f744e99ace491c66d80db1a71066e0cd8359067e13a48ae43c38b16164429685ef2255066e1e1837f1ea6231c28a837f07860d647b784e904560b44318819b0d4a16520cdc4e90a2a08ac1688799098a066a29ac2630a6a09720cdc51509d2066c2f9822b1c9917ce1bf83c3118e3d4a0cdc37f07863d4c463851506fe07d41ac83c309d2324411582d10c62066c05380a90d5618ec2f9861f128649da0cdc4e90a2a08ac16886310eb60dfc1e18f53052e3d5c0fa835917f2324435f85ff0d061a1c2f980b70336011c5cb91490ea602840b585e9234e22848208973145922864ed9045139d1d6e3d980a08a2b07d47ae44ef8d7a1ed2274c1f507860d641bf84e918da0cc41a444e983ea13a40c78f3289d313a41bf81f500860f0c64885f30dfa3dda274c37f07861a4401481f506b22fe40218c910be608ac341861f07422b4a1e1c35906821e1c3c48001059a0f0c4c386310ea60d641a0800105960dfc1a283c3045a3aa416689870c62000c3c587890f0e13a427781030be624941d087b502d617c428a878f11c11456110875b0caa10fa1e1c3c30be231621e1c3590682000416582cd0f160d142c987890b021e1c1bf83c300b202c4131825d0742145431b847f0e0a1ed21e1c7870f6a0d641a0800105960b343c48787078600f40828753243e07ba1e1c37f06b20d0400082cb00060fec16687890b121e1c450810301d605bc3a981690c2618dc90f863103ce09641e148a186fe0d14450816f125a234e13188d30c4922861ac834100020b2c166875102110f0e38d83c3174a10e445089358aae0282450cc3b170631cc4508cb6925b00043c5878907421c040f3492580020d144c3822d0dfa17ca48fc011000e02b20aecb6302b924662d383c71f4615842c684f29223168c3ee415f86da09c45ef815e921707f492e4905895e13e2474c62b1f3921ee25d81270a61212658a800b20311fb61a88f508fbf16ec2cd87d116c9104e2838412835700ac02a8f4d0355087e10f822906911f6e32b872904411dde3a790b51d951dd60388fc48eb71a0c32f82208e8b404426f875a8e83166c2eb471986a2304a23cc5cb08f11c0e31b87a28dcb1a140488456801f003c5f146c7801e484231fc00f197d18ee0078c3c85cf003c1734625801e311230fc00f187118460078c568be7003c4244595801e2b6a29ac00f18911456007859489db003c8b44487801e2e22237c00f23550fce00791b68783003c8ce43b5801e40e21d0c00f20610e7600787448443003c3084023801e008a0d6cfc30bfe115a0d3c06b07e502ce4bc896912ea029613e8b288113167c2dd88d50bae0c7490b40698b3e16ec4cb4059808641b2001c00300b201a433580010166079a034c0b300b219ac001800103de01a405980a5035a000c02c80890b120cec0d385ef010a05bc0049102834f0e740d380691f7608841b8c1610b8508861108c2b18c6000437a83a1112e0dc44018bfb0a2a434c5bd43a180021ddc5fa43718002225c44a8803203a38f45cd851521a62d72059c3710111029602c8fbb0f0e02940e4863b0165029602c80890b2616041d080691d3e02942f5870f21a60214020848709490e763c5839c8743000c02c866b160106b60018059011219ac000837103de01640448fbb06e20e8405280690bde434c2b4800f068a0ccc000822d00d205f43c585930f1216042c79119010a06cc0d780410c221dbc24084f90c62017448281ad15710e8674f83450f12162419d858f0bd61c141318567036606bc3b7816f02c214da052c0691f7619ac86780a486e317bc1d38774868f168c3a042e580820f62110c6430c82333a0e8cf351c0102260448059000607443c485890b1e390c2f941d19f760222073c5f11955022602c866b000600040f5800105ca088438c807905ca08840e8800300b20d1c0329119225a303c32386ef0c361ddc44b88030b02164c38c8711090a00041a0833305960224012818b0332039a044c5810b1e00041a0833305960cec3c380892032350c1838a2503164a5c07380b918cd0746001805905ca08841a387070e221bbc607800106e230146018b9b0c2a07421b8cba70c36074463143478e32307c020901906760d041b8422180060004110805885cb0164001834705c90dc618385f30b12163c04f87ec85cb0004110c66b03cd06663c485810f0e163c3aa86c90c6e13ca05cc6c920d213ca02cc0b900b21c5c1a340598172000c3c5878900b2066474f800f23fa42320ccc7870f12000c1108ff500020d142c983330b02163c0cc862d0c5213c411786790f6a17c423f810b0162039c02e89e28333003c000878b0f120662110c00f00021e2c3c483330682487c0ccd1fd0c2205e632d81e481cf00045fa8c65055a2f32043c629046d0176000822117e62dbc1098c4280b302e40e7800300b205e419d834100ba0c243af889b121604bc0cc85f101ce1c0458183c10c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7c083817b127e25d46e880d31bd9039e498817f02f6442c07347ed8b4a1fb2498c931051224d249dc0f909e924d61d3848b0f6d187e05f85c70c3d24c61d3848b0f6e0a3c49883a7129a25a45c089949263122c06149298966156c29849218b96416a48dc3870f2d24660c98ae4860307b401f81e685f70c0417d8348922b1c3c0a7c799029d243615188ca920f0a147b54901893a368a26dc46d08c2136c2cb48f78016001c09c45eb8bd610dc2b347c59bc604fc68542378b5a08da10fc001043d1dde2d78776896316ec2584037806e1f123edc1810fb511e62ad847890f7173c43d401d86fa0072457c5a7115d23ce021875691d718ac8354611866e1842372c46b0dc9239e1998986844705f411148e18d562ee2450c00117e516565ca8594907f19946bb44bf866a307219fc33f097d0b761a682dc8f3b0d5c5ce472d8c522712308c3450c211ace152872c8c4f20fc2eb45158c4e145435988eb00a209d449446b38c4e09a4359922f06c61b0606188fc8d67145431388fd0d6609c436089788f2f1e1c8de46b38d221acc35a879704e225ba3cbc36f04e225fc3b9c3510b4a46ca28ac6270c1618140be851507620144371451591fa189c1c4817b01860d8c45085148eb7259c073474186c6228237fc6ff018202fc49d46ff92e202f44a046c184fa09d44b4462784d20052245c6c10c4e122c0b746c18c4e05d2343c2c506351a0e1b08bb48a2b003400d82690a2a23cc4b080ac8c4f1ec43d6800d00361a0c05580ad12c209a431346838f5a1ec428a862791fa24a448686eb194d14560bf817b04d214544798363045914560bf817b06ba08b4073448b82aa1e1c4aa4339825e4762169c3150a29030e498835106de030c472891a81870dbc169893106a2172c061855b09660e3c41a8f351696238419c812f23b21d7c3d485c512190ce6498835106de0e3c41a8f3511ee381c48640c386de030a169c9310916248215fcf9710d109062ab919a82e7152c3b28780818724547b089308167090c1208e60802b189c07380b312921e7400a816d02e6030c302800d003e183c00d876f0156042447388f704ee0d3c2d382c502fe1d8c8c08d6f189e028c15a85f10bde246c483833902c6464c242417381ce05d2057c54f0e81005605988f7018600543c3894906c23dbc0c0817b05a61cbc057879d01ce05cc3b182be82e7483c47983870f5a05ca15fc78122220e4a00ac931016623dc3ce80b30d061e741a88fbd10721fcc41b8f4106d202bc073817d001a00540bd801b02ea02ac473827722de241c48c8085120207a403f814b0cd61bfc67d40af8f3a252405980af126a0afc3d68683922a23dc38c8930857f252405782bf018624d40c0817b0d061e1c1b082d31ede17c43cc860b0c0a1b8c07388f30c4e003400d80ab02da05941c384e9129e078c826468381ce23cc30585fd001a183c0bd801b0ea61b04055868712be132c48a42bf8aa6256a137c6050bfa05f4006801502f6021433f81e8815f252449a85390f3a2524006818102f6006c2d380af05a6490427b8f4506c2254415f80ab04ee09bc1e3920d1906152c4d8426f8c1618142fe817d001a00540bd808507b607a433f84a104dd02be2d385390166030c30285fd02fa003400a801f0c1e05ec057808503d219fc34185cb096613cc1ed84a100061dbc882875b09d2058409946838a9615644d342bf8a9626fa057c9490e9e189c15f872f0b4e14e43ce80b30186039c006801b1296254413b80af0b1e3dbc1b38b23106e3d0405589190d061e5c49840af8f3a09dc059801f1292005409c86050c1e1dcc1fd874f01ce05f4006817b003613cc4c690c7015e48344d48683014635846a788911add25462a5895c9297169c302817d0c1e05ec8d390c70ede11e24a4c0b30c4e039c18d40b381661e7607388fc8d0f261475340b392a2189c18a88e712961a1c1c28949072620ec3f280c301ce00340bf801f030205ec00d87bd0f6e17bc2f885e90f0e02ac08383490f3a1e844af893f1e8a490405984850d06028c57e890c92bf373469f82131bb524fe49f89148d0f252c1c289490186039c2fe800d003e183c0ba87ad0bde17a4083875506ca3dbc2c78687189613d44b649518c4e0c544a5838502fa05fc0c0848904be058436583110ebe25244a849578aae167c4db495186de0e4c79787a6929305f40bf920f04ee097c4a486cb12ae0d342e28f689297039c0b646ff85b6252a313c95123fa44bc073817d001a00540bd80850cfa10f421a842911e639ec73e8e2b1cba3a04313865300c6154c2a58fe90dfd25468fe800d002a44824a5c38f22221e0a479c951133e09ec4a640e78736039a19cc5ad06760ce425988af0b961b9a11bc49f1791039e4c0823701ce17f430787870eaa182c006801b000602ac02e86c1241a127c479896b19551a1e3c3893081cf08dc2fe860f13021e1c3aa868701ce08dc4c0878712ca000c4a4895f0f6a167c2dd867d1f1244bc46283171e6a33b44a54237932626043c3860b0bfa08dc4c4805d11cd264e18c912e932310bc21c84f693030e7c4c04985930a084c1078e389313003400d80aa930b35741058d6c930305fc0c080c3069125d64b689850e7e26f24b6c73b0e7226024b5c73b1261030e0068015003602ac061496782fe06041ad922f244e) (ReplayFast.packedGroup 6 0x228e92290d290ef1564430c66d0f05216624387b314e221644ed80d114bd21660b5848690ab0e1c0b4479d84da07cc3ce475b870e055435a835f03ea0a145ca887717f2239c054817d1922234a2d2c6950b4a45b442a88591e6a23345a29108871710fc3318bce86d70d441b582710716074441a469385460882327c6d90f4a193c249448782ea121c53745fba39621847004487890e29cc0b7875b0d260a0c2fd46938d2627c23adc48714e605bc14585fb8b3e297c2dd855712ae1d6c8cd888106b228b47a0829d062604ac0cd89f106ae17ec431872f14ce1fd43a382cd0206000401181fb17691e4e1e385672481121e2438a728eb7167c7d488ec890f281c2cf84868d2716ec47a4487890e297a324c75b0f2518760a8835706f6167c2ec900510fe220479d8f351e82205459992530f2a1c7c324861d0d26228a47ac81114e123b67c48a1a91cb1d8c54848e38aae167c3e848cf82fe183a42ec1f522aa122436580b71e4103c6078885c84d70dbc1a78e0104d63cc23e8c7d11f11218e7128f97015d217603981388fc70a7418a87e28daf0d446768f2f1f79168e1e59196879f18dc1eb43af83f60b9a1d6c74705cd05460a888628757173c0bd8168875307e40fb886482a3155c0a84329869a1cfc1d4838e82a3243c194892302a2167c49983ab11fe1ebc495885d0b450eae194892302a2167c499859b122e167448483cf0bb624ac44586b10fb23b2c89e88f482a30ca449185bb0dae0ebc1d690af0bae21fc79a8f9f123a0544471890f0652248c2dd83ab016e366467688f88937218424d485d90ba176a1d5c3ab075a16e424a46d790c60eac36b85091f2a220c93242bf8b3e0afc7c448bb8ec21e02431c329124516661a685988daf218c19386d690c70ebc1d583ad0b821d8445d44d588a201421d1c3a303d50ea643184d486530ea4194890287530ca42ac807f0bde17c41d448938b9624a2438c74f07b90ea61d483ab10e121ce001859690e334847748ffd1dad20fe83a8fc50bea001c1ed482d87b622ba409c6631c511fde1ec83d7000e448a3f6c7d911811cde1c989c30369166607f8b1e879f0dbc1e74329865224cc2cc87ad12560dbc1e7890e8e3b077c0ee84488daf0ebc1d585c10ec221c48774329865214e42b085990e3a245a1e7d10910c2168a194c3290b320dbc1a888e4865324742cc836f065216647b089168653172c2cc836f06a20f3c2b5838f106a3cd467691650ebe425436b832911c50f3e2cc836f06a20ca41c78835106e3cd47cf8f410f261cbc7c488e3115e0f3c7a284b309821cdc47a81030fda366447c8e07121d1fb6110890f239623b23adc72f0f2a1a4461a45998b3223fa36bc12f11f1168e2e283ab075a1b442494599865205ac471432986521eb43d8837b075a243c05f84d1134218245df8b7d12f63cec3af8763106a263c89e838305a6260a268c6d112ed0ca649985c9128a1ecc26881510652245c49585ef0b3225cc088891d0b9642543af875b1665134626885a311fe0d440aec36d02b9168e26887b31256166636b86d1121d13462f78141027e168c1d285ef0282046408880f902a216644cd87ed09a226623f6c5cb1e8a12cc84a872f16961d7c45a87808b3317bc0a883af075a0d448eb8835106e3cd441689110b3216943fb87ed191624723fbcf3b102a26e23f6c9b3124245922d1c3a907563ac4756841d1a150f0613e83c086530ea41d783ad0b461ce4194475b91b61f543ad890e8e6f242439b89168eb70eac1d680bf09291c761d483af0e72168c81388128dff1cbc3e544d18b460ea41d783ad0e72134443946dd8b9e41ba26cc3592069135626a856d09b10b6e33181a683570b6c0d546c7851e064c33c81ee8bab125c2b785d48d8308840b44625862a455a307c1f5065a0a8c1178907008a008a305c4870c0b15bc5964573851e063c81b45098ada15ac3b085088a9f1a9c02843478a9e2d941a388cf0ae621ac05745fd8b561e8a2cac65705f242aa28ac281091113b61c18287062e460a245c37d050e2cbc8c281af067a1d7c398825e890f0de436d900488df167477143f381422bb21e0c6950fd9016e11e805b03490036006871c873b003436e41d5801a07521cbc00d0d8d0b9e00682e684df003441f4221801a18920c0c00d0b2905fe00684ec82fb0034243417b801a11ba073c00d07e5034e00683c08193003444940c3801a0e72028c00d0441008e0068022803f017c86b401b8282382a00ac141028a33a2006c00d126200540be817f030205ec00d835b245e1a44014839b074a1e5c83381e6803705d4006c48b1262005400680510d8100364988015040618142fe817d001a007c307817b01a603240f281e90cfe0fec06187550035030e0be817b126203240f280c304dd032606180c901ce09be18c88fc81cf17f430787551262034c13783fb01920054101800d003e006e00d80ad0186041c22c85a911fa0d6c1cb922f0eb611ec2c784f91269032649886050bfa05f40bd81e70cfe10f421a80c901a7039c36040c98c0a17f4498817d02f6079c33f83fb01923b342fe860f0eaa24c400a8203001a007c22c87f71269032630285fd126205f40bd81e70cfe0fec28a80150406182c0bf860f1e661afc22c80c311fa05ac0cd80c90dfe366c0698da4926b17f43078755001a)) (q (ReplayFast.packedGroup 6 0x205c4cf419da3d62b0c3d7814f0e2a26f414685d1076607b45cb8473102e067410ec53904392b0e2e884a9029d2af609383b515712a9e1d981e50cea3ee20a7d1eb0ba22a9c55e814e95830a343da83dd0b621af47a7847f0bba16342c389650a6e1da43b580512292064c1d94aa3902e2a8a55ec28d0ad226cc2748433023e1ad414684e9086613bc08f48b3884a22ca4b7c96f149d25de186830b0cb6071419e82a50e6e08ba4b7cf411e4925967dd8aa2829f1744557814e918f0c3418581c312c9053e2e891eb029e26e2459c4272469146658c875f0ae60d1a0a7caa70ba215a40a7867d23d61ebc29c89bd06b61464289851d10b2020c45990c3150a0d0400082cb043922ce55385d10ad247ac0a7867d0a3a216404187af0a720a344d881f71eba087658c85db11023d044b7917d24a9053e2e88aaf0ba247ac4dc814f154e47ac1468e9f0ba215a41fd912b0a720e6c1ad85190a2614740b7891f024e087401d9061150a0ed404883490b2e1e7c82188c7038622ca10ec5d123d626f4553912b029e05bc093891f0a3a0a3474f856907f614e41cd835b10b219d47dc81e5043a0d240c788b38bb621fc79a86e91c9225bc4bb873f1b7e3bc478988b31ce525de4bb897892df48548cd8ae915d617ec5634859a4720eca0a7c5d123d626e455385d10ad247ac14684e9010610cc21e8539137a0d6c28f89b1016a07dc119814f0bb621fc79a902312de216406b8daa95770d6c11981f713612ae658e89a10a592ac61cd828d06b626c40b781f70132173c7ae8593163a43da557cd9902dd2ab6094890c954f26f42ab8eb4954b3ee44b34aa392ce19640f646b38ed21aca4b3c1ed12ce0792550c1ed03ca18bc5814a99876a003205cc0b909e92a462058b6c92df16ec4b74a8b8a6612e47ba4a858b6602b481e8fc0868f49641a3496195ba25841174a7f9a4235fc06d8e9294e71e2435588e694e3132c6714a6fa28e14b252fc06f00ca07b251ec5cf02d204b404283ab012213a24edc0090322115c2ff8f66939300041d949c5908207d40f681ef04b206cc0c888d311c2453c02849c38bea391a4dfc16102dd26f61d291ea937741344dd8f070dea3c3a4ddc6f30dee3c224dcc16f073636ba4dbc1571f8d26ce05480a7136305bc1cd83aa935f063c6288f5c935b05bc0b091d89357205c82585329353247c869484b8b9e05a4096884b03da267e64381e69097173c1828fbb0a5916f6032884a8183030454c43478bb621fc79d899f0b7a0dcc5638acf068e2b524cfc99f150d269e6ea80d91b2526966f78d21027e387a4d1cfb7195d26862c791630691267e54583471509266e25c9163133332bc0284997881e10246894995824e0aa24c9c70f232a05fa4c7c1090fc1262621f8041088d261e2be8bac930b2fe4028498386be2ec24c0c6630cae111a4bfc6fd0e0e133448f823292f7040c4c649238ea2248a4bccce715f525de3058a0492eb09c45054971831e2b924b7ca6b170a28124b6c5b1072d15362a68a5c92d7166c51d496987aa02a408f49678c5e19fa48dc1f51235259619e823492c3011481f495f80823b3a4aec157214d248649080a700450db61b6925a927f24e449f844092b708cc11880490769255e0368fb4817b02f405f8ade92ab362469580d51b810a9e15388ca92a31a248bc494f826204a4011494d831e0a3c799494b853a0c42355c6bb0d560142490c921004525260fa8281045925163b5866892830ed40388532927f0f7c239862d0c662f5249ac3ed0cea10fa499c0011b511efe8c787bf166e3b42498c36f06f22b2a360c3870d810d1e07f8346925706b42cb4929a3622382491c3d324dd24861da8fd0923b3eec82c8f829223173c06289110441245e1518306922312ec4324741831e1d02487c1f5050a08b2484cac319cd241e038802292071bac04d87b10e6329bc375809b0f5e240c48385bb24ca21fc79a81af050e1ffc18b848b13b6048c0b0875f0e620982483ca7111da281a481ca2d170e339a47fc18f0e1a431416848f9831e3d74118879918a123b69328265a0020992466c1b303d104360098007021922366bf8e9301ae36e242ccd871af6133c6a246eb813605d43d686ea8ffb12741e3856108811f2639f87848dd729c451e827d0dd623fa2e3c0bf0b8e205436887fc81e303c412e43298aa603fc194421781461a6410b474b8b3a295239bc6b90d5201422f5c5eb22b115fe3b18af487231f2443a41518b3e17647cb916e813729cc3a5815110b2026c1b7857f04ee0e4441a8f3b11f115fe1a88907121220d479d88cc87ef12742b08c348137121c47685a90e96054442c83510b9a0e1c4f8827707ee20d441b883b1e6a3d043f2836f1206128452f888d184238945168a670136158452480e31ff21cda04dc3511c4a299c48780b7018e038c52483c7232e01ec072809b18ea1204348857f0e5e4082487c6cb231923b63a588ed10b124261b7922924b609dc55687e314fd23364668a7e920f2ac46168a7e911b223452f490394e223fe6538a5e91fb1e247f948f993b62efc52f474b82a221641a88a5f0b8a1b5c7b491bf1459054642c8a070e9620d479a8e0114bd038e03f80e280ef054403b487582a221d247ac15121e91f0e0a887c28f9305443e448ed94aa206c4f8485990b228f2466c8151581) (ReplayFast.packedGroup 6 0x205c7e581ec829f07e4067912b09660a341ad85cf02c2053c2ae87cb135a14bc390866322ea24e403886ab1531053e0a7817912ca46a20fcc0cf225612cc1cd828d06b6173c0b0821d0aba14bc4d6807122ea24e454c83b5207e08b47ae821f020e1c9c8ed84f7083607e210ec1610b9e44ac1cd828d06b6053c0fc817912ee1ed20bcc00302f21ed20fcc16107360a341ad83b303da06440c981b7207e08ca0a7caa3029e46a2036c0ed23d626f42e8821d051a0d6c89581f90d6a239c88e839900da05bc3e7867d14be2e5c54c810b12191f3e1ad828d03f21ad4473912b073201b488e86c722ea2a640378a5f20262a8418688e10fb50e660fc828d0f9e15a433e8c8d073207b23e7c8c9051a07e435a911d06b6033c2e79175153201c452f86bb8a6614bc33985b389721dba256c10b09c507e606784ad03f20a341ad812f22ea24e43da86e90d7a238454c806f14be404c186867b0fb512b60fc816f051a04bc3da86bd223a12ac56041f9819e0a340fc8ac9119244ac1cd835b0b9e45d408484ad11661ed41ee88ff1c92466485587970a6e0ed44cd867b14bd12b63da83dd11fe43644a089a283f315a40fc421d895a03b48f5839b137a0a341ad85d1225616cc363867d14be0ecc0f68001043a01b40db86b311fa0d240bf82a3001908768f584ad0b6619f44de828d172e07b40768a5f0f5e232410e89aa8b67174425680ed23d626f435d80cf22560e6c146835b0b9e04bc2548939207e1f3c74f85b30cea19ec119c6b311fa1cb411945b3927245d41cd828d06b6297c42c80cd076a143c1f68095001a23f42cb87370b651f3e49c9175095224fc03883ed076a003447e872d8e6e1ed235dd1eb137a12b456480ed1192174425486ba895b000c07689bd23d6174489584ad0e5a1b1c1ad828d00da24e41cd903f22ea0bee17d8a5f03da0ed40db800d11fa05fa17dc70b0ce61acc119406d80da0584807904705f61c2c0f6472da3d612b42e880ed137a23240ce84a50d7745d44c744ad8ba215a407689bd23d60a341ad84ad03f23f4c35d816f207e173c3da88f912ca14cc29787690ed615f439b87a32276410a35dc28d03220ecc0f2865b0cfe1cb408587e083f32a8c4648533029f1f3c0f6865712cd03b68f585d101da07e40a780810106248400c89b0829f47ac14681f9029e1ad488e80ed0ba2267a0a7c5d1155e07e4076814f137a47ac2e880030b5a12cc146835b225626cc255884b0b2e114c4dc89b1215a06444b4916b07aa13e435e86bb0e1a3df43aa86011ecd0c16259830502960212425c4ef19650f0e1f6894483f307e48f585d1078626e22b9d0ab20d619cc2b943c3829e17448f589bd01da0f0c425853900f604444adc5db1862220a479c6632155212e47989b9051a12cc425867d13b6020c895839b06b605bc4d8812703ee1d5c4d1895a93b7063c2b981e7102e14b24d1c1991dcd256e33e84b309ea13dc2c0841d157215cc296484b87360a344cf84b3032200ec0b782310e16212a1e1c0ed029e26f48f585d1098a0f0c479855d225616bc3c384b3051a165c4ad899fa03226e24adc009008200f44ed845709f217fc8a443c3a3d613142e8814f01da0f0c479c5cf02dd13ce0fb8098878712cc2d78305029602141e1853120de198c20e90ab09e10f0e89585af09661e1c2cb814b060a0e6c1ad83c301220eac4d18456878712cc2d78305010a0a341ad83c3083a2ac21e1c5af0966469c27880eb0f32256a182c041007a13ca0a5c06700d641ba076c5d1155e052c8f585d11366052c2e891eb137a053c076828d0d6a067455d40ed89660e6c146835b136613a454484ab0aba1f2c1e3898d01da32bc3da80c307da19d4222414b8ba22abc0a541f98ba22aba0bcc5af0ed21dac39b89670f460bf40fc80c28297053c25991eb073626f4146835b0ba2052c2ae8ac902f21ebc363867d076607b45cb8001102e0c148378533135615ec835801109ea43f45614305902e12cc1828073078614b47dc8abd0af618047da875509e905e6564839b051a0d6c25484e9207a1ed43c385af0dd205e487e891f154e00640fb818f04560d2472487a282f316bc2ae84b309ea13cc3cc8179088e19d406190ab03f243dc3474179902e432c0f6414b8ba212948f585d1137247ac14684e9137a05e40ce903d0d8e0f6c3d78003029e0e6c1ad80ad03ee0d240a58b970e1625320a5d209022223cc8b884f70a72176c44088830fe6052c4b7419d851a001c0c883b3244207920bcc14f23d60e6c4de828d0ba205e489584ad000612cc3da85af02de173c51e859682f30a340038191154a05e41d9414f8ba22abc0ce814f23d61744563899f0872108c04189b31561267e563819d029e47ac4de85d1051a26cc2b484ab0d6a1c5488e899f15612b26146800703222a9a563c19d029e2b1c24f91eb0ba226cc564842b086e0ecc0c887b50d7a3e4422989b0959317448f5819d13660a345614ac7833a47ac14691eb0ba226cc2b48ac38aae22fa4c1ca0d1f1227e20cec5d1155e0672359c33d03f20c2c28cc76900a10d1e25c86b2833b053c2e8819d068e10e42b44347a3d60a344de814f15861c540ce899f0e1e239c3d785d122560e6c1ad84a50102020c4dc83471d86430c4c1434796321b2455e85570a323c6c1a34abd8b9e2af24cfc42300d6))) (q (q (ReplayFast.packedGroup 6 0x3e7c79a888111da00841938a0291db16ec2a285d310fe3cd471f8a0a91c328c401089fa88df1314148c7af0a0a16ec2a2859d0ba621fc79a8b2b0522424c1c080e111c211bc51981f521de21e418e86cb00d2098c34886b288df16ec2a2859d0ba621fc79a859d08dd23861ad909302aa23840fa81c511da1abc0bf817d03760ec2476c6b30a292386282859d0b7615142e9888110fe3cd47a083a50ec238fc4c18a0d053a02243eec72f16ed14160708902892728a4193c44d0da23dcc88484930a0a0c9c3ee48d3946605444f2477786f62cc2237d19b13f638fc51640e181c247aa10bc34f13d5038610b909301c216ec932887f1e6a339c4678a2681c349843bb85d111a605d4849821701461674237887f1102221479a88570fca238434c827b233e038405b8d99048228a2470c5bb0482233c51848d38ba205d4036821721261674237887f1e6a16ec2ab884b119f04bc24548c982aa3664097885989b2094425143e981460fa453c827b1ad51dde42c88c90b3a1ebc3bb4859919201b42dd859d10b205441208a3290b3155c42c46db92a21b6c22b48c9a12617440ba8217025e16742dd85d9118f21fc79a848b862e122a3e6c2890dc21f3234dca810d362a7a0c1c183076522ce05189e48db707f412f41b9800206e21f4c6991bf1085e10b8a01042e0fa44768a5887d347ac10b86db0b3e182c1f4473393161cca444c75f10cb04bc00b484f909e21d236dc2170aae0de480186db14a10fa63d78b16842f0fa410b806d140627844198a0c90b31674425d19b13c91e7605189ca842f0fa42ab85db00da085c0e8c1d10bb508fe0e88217910220644f6879d14c902ce10b80b31b4e08fc6d0468d8d1a115a0cfc751020a067a420c6950d322a0a3f4c103020a008a254c0d318810fa62e891eb0f5e12a4374806d0162155c2ed887f1f3e1fa45058a030da20e9c74c8d8501ae0fa450147e990fe3cd42ce8e010042298a3edce0114c51a363468348847b298c36d8a0a842f3a64738823d1b7901de13d821680bf017c03b42c7858e24ca26cc37d09b11f3e1e389008f7f01b44814623883a3ff228ac1f50a290b4e1c182d283370a0c0cd40378c4600da3a2c3190d9114ee31b874486770cec492423b8a7608ea03bc65100ed0ace47382b283030a240c0479f870e234a3cbc55724c507460e8887e8eef0904511472d84fa09c413b8aaa8e4f079c89881ec837307d40dc46c78aba4252349c2b50eed198632c852c8b6701041ef41ab8ca206aa2b9d069234d0a363b4876b051913be2d9853287d316e479043998cf20142115cdeb027e386a111cf750cba42820e2c37d11f906e60dc839907d20d22036d1eb00da174411184ef15ba2d0c0e280a906fe07d41ad912b136605bc3498348838b088c8f5806d0ba213bc56e828303ea0d6c117837f074a26cc0b7822b038607144e2422b844647ac036828303ea1744277837f06b608bc56e80a9074a44ac4d9819b02de031c0b085cf13422d0c11089b7229e08ac1d8884102f908ae3da83dd0b6218e43ac8929138e014448e808523523e040d981ec844717448f5806d04460a0c20d81f506b60dfc47e816f074a366409786b3033a05fc396419d83760672111c5d102de47ac1ad806d0506106c0fa837f074a066c4d085d10b9e15cc45583b1018a058411183410d6619843da86af0d4a1c2c363906104560eca363c37f03ea0d6c48781910442453c54d80508d670a0c0fa835b12c119863cf86a910c9088e1bf81f506b61e5c1a487b50f122d0c3578aff044614da2b9d1eb0b9e0d6c0368283083607d41bf83a5033626842e8866112a21acc1a085970ae61bf44b045738f6a3de43cf85728d670dfc0fa87970d661b843da4661a3d6173c1ad806d0506106c0fa837f074a066c4d085d112b205a433081270d660d041548e490bf23de43d786fd0e0a1c0456e822f008a2a14363855d20ad1b1e8f5806d12b20a0c1ad81f50dfa08bc0e18add008a1ebc90487010e0a173c20d837f12fe0f6c55c87bf0a7225bc44446b386fe07d41ad857106921b8c37e8b428ae70aa48a28adc89df1ad4277441b80522a2434891cc87330a940dd88ce85fb06e44ac42fb8e7e2a72146c2ed133108ce31490ba843f0fb432b8532843b36ac06b8d7083f312e43734179812a46220a7c5f91ef503b66d58e7f01b23422036c0ed019e174489580ed00da01948f5839b137a0a341ad816102f2053c2de808322ea03341da8a99011a23f40bf876b118d037e2ed87e901bd05e6076816123d61744895806d00ca0e6c4de828d06b6053c0bc9175019a0ed454c808d045a23f43da81c30e6e06763b5830c82f3064401d822d04620cf418387b5036e1ae4359414f81da05842e785d1225601b403291eb073626f4146835b0b7a020c8ba80cd076a2a64046822d1eba268410f91db0a6222cc29b406d81da033c2e891eb137a03b4036814f22560a341ad816102f2157433e89ad14be0ecc0f6917512720ed400082fd135505e6076816123d626f42e8806d029e0a341ad81790d6a44748ba8a9900de297c0f28715031e07e20bcc0ed02c247ac4de85d100da053c363912b07360a341ad817922ea24e481f82fa82f347ac2e889bd01da01b40a787af02c2173c363828d033a40fc252917502f246a42b989af03f3041c3f0417980e2) (ReplayFast.packedGroup 6 0x314469b4475855602241c3815513120eac0fd91a317f20ae67ba8fea824b0e1c6d785b10f0e055428e909f0a3e144c229845107560f2c04184430cf619d4254805081b31744255848323d60e9c1d28487055602241c3835908b20fec2ab84ef085a10ec15c8675024a15fc06c84748aff1e643538c510dc6098a06cc2ab01120e1c2418daf022203644ad41259a0e3a2c719802d024913be8f58359055602242418557070e36bc08882b9076601ec4ad44759b8636d45b58d9e857316c43c3838702aa06541d581fb1fa20d2423a82b9247d121e1558089070e120c6d791eb0f0e16c40aa85d1213e114c228846309560eac1cb843708720e940d98f42890747ac3c3848706b20aac04488c9074a0e9c1558089018a120c2e782ab0112031c2e884ab09de03141c381550a22108c2a6c1ed03de09440ca863a8a23173c2978533097212ec57f8301044113be10f8fcd09b313bc2974487855602242e884ab087210dc2d883a5074e07b412c890b090e06cc1cb42b790fe3cd44bc859b056d121e48585d1095610dc20f85b10f0e173c0aa86b708c6165c25c851100a206cc33443e983f63f421cac4b31af10aee3d7809a8043116401042b7945215348cd423b93ca0e544f742018c12298a0f9c9c705761f2a0e8d14300a1038e2cd8a6a8113424c037c1d113f2038c04481d10256155c03785570bb61efc2e881f310e21ed20f9c88110ce0d6450281510b360fa44fd406f80de176c43f88811e6a20641008a0b13c207cc5038ce704f6283487789fb1d960c9418e829d06262382100ca05140e1d8411d8a0280df05541ac84870f0e01b42e7838109b225147ee8103020a114c100802307560e941d382b700ca01bc0f244d982aa121c3c38381140a166c12089fb062613642bf8d98890f01b42ab8a0d03e7282c39989e081c7180c044c1d123d627e409587af141a17443d780e3090e07cc2a281510ec227ec044829d06261f720f9c59f10d2220c3f988811e8215141ac838102aa27840f9835724a60544034872f13f61a4414e87f5040203e411b8fe513fd038e3d7838102aa173c0718a0c83e72784502835703e5038e03683590b3e16ec4f083570aae0904431806913f62814348829d0b5a12cc1008597046e000a06fc0e3041e037a300c601202d0aa639582a883a307443058a16903b494c4f146778cee317a27cc58d09f11e4e18c82ce8ecb04743b2850a8bab065c90544f98b5a1e4c27c457fa3d20fc22a1c7610afd0de62a1893284cb21ac42d85d483e716ec43141d1a4c207440f987af048b155c3058a6304ca176a0f9c1d10ba204ac4a0855703e61bac1bc860b160e1d842cd88d483e71744095894100da155c30583790b762ad458381f304da166c0579259048221fc3af8af3103a0e1414e8d99025e02dc122831083a307443058a3883a322240e8809a9113182c2ab8a650b3e090492c8889145125266768a2883a315140e88379129221a42cf8a649293439443f42018b2608024a0c361128125162d8874f1d9612cc3738fa092831d3c7a387bc927f167c51049338ec22352494c03b20d9249639d8781116a22dc4368f411ae523d636a86d911e9135608f8ff107a6135248ec90d1a412466196900a86cb0d941a4490d932e1672480cd2323f6100c68d48ff80960f6a47cc0eb206500568f080151b8e050c66f48ed800e041a470c3611cb50f961f28fc28f93154c3e4450d8a8e143235cc54b0d71030e22880c291a71d3c3e548ab83fa3e12430c54710c1217635b83968e971adc4b646b98ec2371471f46b3866a0cf415085348cbf11cc863444d889a134227ac5a709e90f9e1f390748ba70d8c35c862b0f45167676c8efd0816348a258c3630d7224621f3c77507cb197c7dd82608723112432c844085230d7c14842c7942a03fc529421787ca0f9c1c841518a8a16ec1ba876702a215b446a412b8a0a04ac0108a590a8a1d842ed887f1e6a3dcc5284151965604740a841a18aae1f42095c02101c204ac0d0874b241248541b782c72462085c6ac84b0858f254c50a41a18256008407081a114a904ae010812b0ba64822095c021212614142e9859d146e21a443f8f350a8a05541c0835914b62cac3b08e3f0112289c500872f0e720a7418987f514a60b34095874702060b1c0fd80228b3b16742e9c7af146d167652d82bf1429092e18a824a89270d7c5da446f862642a21f4c29d062a063c165905316ed0ebe19e832f059d0c9e1d78bb48523063c4a441a18a8a1d840d0423f85022172010c02123d505463b3916080430544282859d0b7615142eb887f1e6a2cac01080b101c208fc45989e50f5e2384518828704f61dc43b08d6e847f16742dd85450bae17443d7823f1102206443f8f3510f238fc87786cb064a0c7403b8a0b050e122c0d789bf04c108fe2ce85bb0a8a175c43f8f9f1e6a0c9c44041518a0a16742dd85450bae21fc79a8b2b11023e7c01080b111a608fc362829102a20c9e4fa832713d90a461f489f6847f1414010823f0b7615142ce85d710fe3cd42e888790d96122c4df918c847f1514148859d0b7608fc2eb42918b7627848048a0c804314142dd85450b3a174c43f8f3516563e7c440846f0522424c0aa80210d66124c51846b383ea0d6c0e290c111560ec435981bb0e6d008628282910b7615142ce85d310fe)) (q (ReplayFast.packedGroup 6 0x16403682ab011200bc27e85d102ea0e1c1d28771240e02ec0b09073044204140cf819502fa1c3412f81b301ce074205dc3590f9a02ec07380e104ba098c36f83a10ea2065c85c40e1867a175430840bb86b21c0469b8261067a07f432d921f00a1016603682ab0112174409280e102c20aac044802f09fa05542e88175074a016414e885920c604f45cc405981c217440ba83a502c200bc02c84fd0ee2155c2e885651c3e3c142838ee90be63faa02cc2ab011200bc036875b01c2031c2e881750f5e0e942db855723fe175c440849f0e2a1c9c05d81c322320b443978058827305f413187cd0c2103862e8806d055602240708125851605d2070c02f01c213f42e881750aae0e942b28eb481c30aac044838701c205a42c3857b0ba205d41d2806d06b21d6c24f870f0e2a1c148d18d37067a06c4092819504362d62092c1ef22320b2a070c02f09fa01b42e88175055602243ad80e101e223dc5e980ab0aae17442b2888c81c300bc27e855700da17440ba8565055602243ad8387093e1c148d180f111ee02ac80c88be81b319d433d805080db04ac2e8806d0f79034e34f80d30de61bd478b40d39e3e1bdc78c406d874e01b407085d10556022418c80d320e6088416a874f0f69034e01784fd0aae17442b2806d055602240b383190336055426180e110b202dc1ac85b7070e1ed43b885b10bb621fc15b8f9f01a62fe41a4833f0896114424b86cb04be06cc42e805081a716c406380b702aa0cf40fe8251024a088483680d3247e0b3c91d85970896118c24a8e6f1c3e3c141f1889081a716c4720874d01a6036407b82c9199503662c68cc3090a441c21780d8824b0654743870c81c30584036c2ab01120e1c036802f06320a1c1ac8125067a03841314125855602241c381690b1215ec2c2802f09fa43543b885d10f6a05542b88349024a06cc1cb84a90d6e1842092c2ab01120984070c6cb0aae176c43f8f3510f101b618c82ab01120a1c1ac802f09fa0e1c2e880f100da03842ea838702aa1ed43b887870e9e0d2416784b50206131c308813901b206cc55081b081e30a1c18c8359053a43440d7848904c207ec42283ac81c300bc27e82ab0112044418c828706b20e1c47b80b500da0aac04485d10f6a03840d982610caa07b403d855712b503861c381550ae2034c16740d9836619d40f6406d867a03c2017d1eb01b20aec01780e10b9e47ac155808901b20a2c1c3815500da0314063826f00063f74228831902c241cc1108105032a0b5438687510e9205f477d805080db038401785ad23d60364155808906b2173c1c38155024a000c7ee845308a20eac08283d51f421d443a487cd00a101667a0925524a6212a017c0d90556022407091eb00da173c14585d106320ae401780c702c201640ce856904a63f2c35d4253818e10920cec2ab011247ac03680d901c2155c3d791ff0ba20ae40178059033a16e42eb887f1f3e058405b831908b2173c14586ef07f619f405d8083044241b425d82530a220f843118efd1afe126476b864100663e32129d1ff0bae22047a0887f1e6a10cc213811f0a6e1a443af825311aa0dd45194253a3fe2acc3ca40bb86320d644e48474805f47ac06c82ab011203841ac8d99033a16e41c38daf025a1f342e882b90632155c3d791ff0b9e0a2c0aa802f0ad23f0c64c8db91dd2123424890af1e0212bc380852d0e4e1dbc1298bf8805f1ebc2dc8d99070e36bc18c806d05161bbc11c83fb0cfa0fa477e8db90b72223469d80bb072a430c397861705a200bc0e18e6e87d319f41c38daf0f5e173c145835902aa1474289843108660f2c1d983ab000244141f444318cfa3664036838702aa110c04183ab03f6468c12e8bf90dbe1bf41d081c30c7a1cbc1cad1ff0bae22047a0925524a608ea15cc3190b9e0a2c1ac8387093e1c543828569000606c446487271f7606cc26c8161024e468c69b8023067a06541659119076506762ab87af23fe0adc58940598f5e0d6414e831310ca04bc464819d0ed240b42c0859301ce016424240d98a0a0364481426f8aba271c1ca82b883e729e413d89f6824b12cc1c38daf024e04b42e781550aba07cc3e58395124615c43a4805104de18d206cc4c523d603642ab8125074a3ad2212c511040f3eec393412582aa173c155808923d6036409280c5018e10942e882070ad110963c387e912890ae60818022840f14e4155808923d61efc06c81250f0e23242d88359070e055411c83fb11a6176c43f8883056e3e7c3f985b905720e941d38483084a10c421e867b0cea081c12c825112162612103c0b703ca081c60b84810896125424b864b07d6214485b81a91cc9120e29c80c7018a11d403d80830c7e008c85188ca88eb031c062838702aa153215cd1eb01b20584092c1550b9e1e1c1558089070e36bc09688c90ba20e941d3812508ea120c2ab8db90bb60adc15c91471dd212447298f0085731c9c7dd82b889071e1c2598fdd0e9e3b2c233926e8573155c6dc85db1dd20adc2488f011ef20ae223acdaf0b621e1c2e78155213e15a42298945020a0eaa092c3a7074a0aac04483871b5e1e1c464835911a604942418475090e073c04181db04ba02d438644878aae0e1c6d7844111f2479c68144838b9e0e9c1d283871b5e16c43c381550a460fb42cb845308a20eac37180d3032a) (q (ReplayFast.packedGroup 6 0x8bc02280ac81fb1a443578029034103ee14091550a2a06bc0fa808d123e453481f9061001a0644071c8990c5207a206fc1f5234a3daa057cee90422387a050c7890f16014204ec28f0d6a4472037c06f151a1ce4547406f8e760bea034c29b0e5e21f43a18ec880c3247421292330b3900de01080a0805f13ec010c02f0b76018401b806f23d61bbc010823911e2278c3d7893f144201a450d83e90bb2273444088851e821f9440e872f06ae1e5409580211efe09042ab8a19141e1f2c6cc8a13016e037a034c02123d600dc3d78a2100c224fc43488811e822074397812b00de285c43f886d1e6a278c1ab854500d21a440a88a0f09fa16ec2e88f7f0ec2286411b8a13036a109a030c02123d600dc03787af127e1efc095877702a21ad44e68a0f168602ba01bc5570042180c2dd806f0ba2176c43f8f3519ce283c14387ff091606bc4e689bf04c2430407d40218aae018404e8021006e28cc0a8809b0256339c48488dd0e5e21ac3e58555149d008601080378b3e16ec3e84021813a47ac2e880e30042026c0b785bb01fa01ba010c02100de05cc3b089f7125e1bbc01b8a650ade176c0f9887f11061cd439e8f351f3e21b43e98879075a14248ee88f507c6393a01bc76106a616ec2eb837910fe22044428883064a3cd440c88530fe61f4c43c88bb23ba190439a873d14ca1b5447a87c3112e227442182450d3a00da071c12b0b7601bc2e887bf036205540718959076202dc365826514c9038e0fa835b038a06ec3558b4301c506c64ef837b03610276030809d23d6085c10c87af03a2492c10a41d180de174451889e5145a09ec0e842198ec21ebc9368a3114520a4c2ed42178f7e1ebc3b085db10fe3cd45958b7314621b44514421590fe176a04ed1eb0f5e01848f582b1013a03ec84940fd825e231c2ed40fb8bb621fc79a85bb00de233c481409d825611641ae85af057e249c4fa83530ec2176c531887f1102221444181f31e6a206442987f30fa61cbc39a873d21de21e48ee87a311ea0c9436a86d90d22225c43a8245108e00de07e80fb055a00dc10a821901b60274337821708210afe2ed88830fa621fc79a84fd00de1d8443c886123ba3dcc37a848314890ac603785d102561e1c35e80e3815e05ba030c06123fe16ec2eb88811e82038c8cd82ce81c716ec03080e311c629b2071c06123fe0afc2dd85d711061fcc43f8f350fbe0b5452040af82aa0e0c0fa835b15ba0d2405480a70546088417e802280c301841a6883d21d5018603080af0b3625ac51587af06ea038c2ed887f04773cd40c1d10914b902be03085bb0bae21fc79a91eb0f5e02bc5158a6b200e2972057c061015e1efc11d835301fe16ec2eb88830fa61fcc44088250f921cfc0a6866b056201ec0c140af8bb621fc79a8b2b015e28aa030c5d11d060184243896b0bb621fc4418f350fe610c2243c0610b76175c43f88831e6a1fcc8f584318b7601bc16a8a670ffe122c09789d885ab03fc2dd806f029206d6088848a80c316ec8f587af05aa166c07189130bb621fc44288831e6a21b442987f30fa615b445d88790ec214240da87350e7a1b3c36686d10a16018442788b085ab04ac27e82d50f5e16ec2eb88830fa613f403780af13de29ac3b0827b10c2120c52342d580de17440fa83dd05064664244911f062e26fc8c24237846e31d427584f8855f271c15787ca81bf01fc06f42459fca19ba0f9c5570ec21e048ef88bc83730a1c18b90d4834307d41c188fd02fa0a140fa838311fa110c0dd81b902fe08ba037c1f3048a424c03781a1141907ce21887bf048a0b543d78a030dd2282c4f086d104f607ca218c24505aa1ebc50185451416179c2ed426584ca237443c42d5a12601bc16a836f069a1e5a16ac24513f90afe1a682d4848b0afc12287af2126182c03781a114c90afe849806f057e4992209cfcb0e350afe43f888b1e6a1f64700913d147106862cf85bb034107ce1d38e8483a30a1c1d28e7f1d0215742554173857e15142ed88830fa61fcc442885310fe21b420985b709fa04ac0f989f7015e06d40e88a4f0b5a0f1c0b98483146505ce0b98c6908621cbc07c890489070a1c18b81af1cfe17ac7404413857e29e20dac07f036a19b420988608903139c2b1447581ce127c24244638ec2484a060c0c1150d04d6033813488870a147c1443d865a4932219c0ff147502be2db80af0b361cfc858853e8863152c3b244278b7e143219dc2850675109629c890c8553055448d40f581ea0aa21f4c5c90c390ede0aa8910851b0bcc14643ad8b8a193a1d0c2850c1d0cee199833a872b22cc513420f872a478c1078d5a872b39541db8ea0867f18c43aa42d58b760dbc31342cf94662d9451542cd942e442450f42c99bde0ab478142b99c1a3a4c2808e8c856f388478285011de509be75c820b1cfd098e308868e84a70dd422641fd853a2cba0e8ca6b102229b20d8c7f914c9067e39c8a3a833b1e748f88a7c833706ec4a54197896e25ea0c0c5f50bee1d2a017c5d1005e05ba092c1f5129a1a940c04105867a0cbc05d40f19a6233c42838d1c81c315f489340bb807e47d2017c02f025502260fe826280db387c2838ee880b3070c166402f8ba2016403682ab011200bc14580e0805f02ec14e802f09fa0aac04485d102ea0e94597816101e103864a087b88177) (ReplayFast.packedGroup 6 0x3ee0e2808902d628d2044c0890f1a3d5490c85c51489022604487631449022604489d302421e340af80fb13fd057e1b58a4481f7071409783851eaa0e240d78a45049617145099219091a1d7c2ad91d8811322944ff808901f609dc5128151a2b627a2044d229106a3cec04441218f1a3d5452485c102a206f44e9815f024227fc8ad8a24837b06f45218151000629242e08a450bf627fc0fa89530dae284c2498a24837b06f45268151149229141b589ff0eb6254c50941bd8f1a3d547b68a4482a329240e882770ec245fa07ec5c106b503ee3c68f55185902266e78a4480e7072c11381cd05ea01cc0a88fb9038e03ec22480890b260d14050863307920f4447380fd02663fdc0f940fd824e05ec11080b1013102268e3821505ea07340e580fb088e085c11385230a52112410c80890f7602b404880fc8113089c07d81cb039a112422385290a460bd410b8215043201cc0a88fb9037a071c11b800902c2022407e423785ea01cc0a881c7044e072c7dc8127044213a210cc3cb0b524414373902f02f5085e0aa907916ad085617a81b08113115c344808883e748f427440fb8396073412980fa83470f6c93c83d881f73eec17a8073044e068c08880fb042a1d7c4e98a250b92302c1b940fb85ea068c088821703e600dc07d41518396089c0e682f500e6068c6b186670cca0fa410a85cf0a5a12cc1d28150842f05ac0e2415182a207ce51a836f144a29140f98379149907ce3d68f55174105460a881f3042e08dc468834d1eda013210ac111026603cc29685b50b96085410c83730ff620a421382e284a73eec1f44247874a0bd418d40fb843207cc16e80fa844f1f1c0e682f5048e072c22382270ee23c140e681cb088e091c2a58a48848f07340e583e8844f1d8457b4139870e04e20d8c22702ea06c40b741bb8b9e157436387cb11e61b720d8c381006e06d419683750532091c12981a10b8a1ea446b88df1e6a415439d8825105622d402682e1036204446af41b183420a641ba82df089a21dc82a81bb038a1cfc15781b084a749b43984247806e06d41908355009a0b7c46c88db1052207c129819304ea091c0d042dfa00e0682129c037036a0d4c0e8835504520aa407a804d0f0e0a641ba832d02aa0b7c0d18959016e068412984d10376112c2d8915288df0d64237435f83ea0d7c0c78281096214d4572434980e242420aec5c902b90cb63b1822685cf171490c42cf870e0eaa026c04d02e9025e04b83488467152c76241238ece411418f9218809b05cc3d7822880930b9c48b8022801b0e9c1c18317035e138c196833d0546097c0b789bf0246197406382211f9e0c0400684c90e023ddc3718f810d12020c0f2804d182e01247c88233059d138e4df8317165d13761428fae898b3efc7e144c38c02447a25ac25d11560982257c4af028a050466944af9a7a050c66844ab8cb2462a24ac495105912a63b18a2280373a0400d8dd2893335a469f81411a9d125e0518a36886710cc5084495915e012c7a2448d949e28d44688a4689170f5c8fc870289130c6416543998ce60e62243cef31e1a0ffc77044839d563abc2008d08886304bc4ca44278ec60862212c4b90b9e05ec01184e30a6d028e05181d088231adc2a743f39c2a34240a18eb487d324048fd840f080a3baa1d8ce6d1cea141c70443ad8b56174a1d4c6370bf90d0e1a183a886f7287c07f8a6a86b71d8490c43398da2068217ec5c10ec2152c49241d185fa272c0e8835b13ce0dbc4f685c506f627dc8f985ef0dae27941c78f61106a27bc79a916722ca27c43af833886f707443d689f513da0d6c4f3836f06f344243f688de86bb156c19c435b85fa272c0b581d086631d8c59242fd85fa27d406889ec83fb0c540fe42fd82b605b43d981d085f705541268d0f04410b560508596859f38646f2813f1a190afe12581bf21510a6e6758e17028a3722119cadd04661ec43658233016e05ac14d8831056321044ea429b90620a4e34d8a96846708cc0dd4287868200041654265865a4052122c4350082441a0cdc3830ed6066a010c021227109060108aee846f00841f9423380421832114c02114ed089e0108a2e8433008457c421780422c3a10ac021152907ce0108b0483a300844f941c58042292a0ddc02114ad06d60108a1c8363008453441a1804229820c9c021141105ce0108a7482a3008458540fb80422bb2071c021145e1eb40108a2f0f62288c1b78a3104fa0e4c41a8f35221228a206fc56109ed01160d791550502011407d815101c6037c1ad8333066207d47ae851512a205cc062822105ce2464095810b01de06460b3908102e9038e0c8808301c505ce0229155050203ec06f835b02d905460229155050203ec0a88655046619fa0a8c04501f6455414080df02a214540d7817304522d1c4a141738502011411887ef032603ec8aa80df02a20d6c19881f51eba14541998951035e05b40ba8167018a0884173891920d604ac08580ef09ba49ca0a8d155008a0a0407d8191238208c2071c0e3046104ae32e84e3155a1db207dd1550dfa0a04022823103220e0c19881f522aa03ec0be88fd06b62a6c050851512a21ee40b682210b9a12f407ec5e90b2d03ee35791ba808b01141ad87b722aa01141138515011a0a040d790610e0207a2022c515011a0a040fa80fb01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2221adc54701110d5629e808886a7101c0444343880a0222196c40301110c86200808886030ffc04442f587fa0222177c40f01110ba63368088844f0d3c1134049870a0122171c34506850b861ac8488825b04b41cb42df8f5a00da143c333050d0916316824485bb04b491f42b1800e168a157c0950db5003e050800e8537004c4764299a12a12cc53742938aa20222145c975147d0a16346859684f317c411b407f80fe0222139c2b105250986600831a84a70d1c3b490112326114c4a741bf81c232cc242853108a214620d3cfbb082e070433381a7037e094c130913701d909867dd84170832070433381a707e5094e7dd84170382199c0d381bf0483090473f42499a0609061578d08840f26d489e42019b2205046ca4139808204e20ddd1991f8506ce505820113b9065614d87c50282050c670418582862a4470d4167934a059c0a0814519dd059e6f78dcb0286338a030c0610892022209ccecf07520f6a096c5ab006d04ae2c684bb09e6008a082c3e3011103c686881af001a12d2017c387050a06bc8aa8515008a031c06281610d6a44741d0831102561b02015c4cd08250086377826100421734129402181e2008423d86b50056022424f8387020a49140179197125205a2082c26100421ac485e40f184c2008423d846b08fa1ac40158089093e05542e7804d232a157c3dc404d8d5a03c407340218056022424f8021020a1f1c096828b009a01c44ac9244825b008408287c70056022424f838704e617340968169018e0d24221906d0bde24a42d1412d870e00bc03a880b21221372082c0210056022424f867d04c20fb41f781750b52157c3dd81050c4611fc2298023015605ec43d875b037612b43b74105805602242af85a9093e05540828449013e11a4293410587da173c0aa85a90abe21ec3dd84490d820f24234852305a9013684886711f5500860158089093e0a2433e871b0dc20084082804d025a0e94103412d8b9e157c0b084d8820b173c01580890cfa0a2424f8155036216a42af843f079211a409c80f181424752026c5cf018a0964180817b044206ec26c84bb0abe14dc01b84ad1ee90086144802b0112127c33e871b004209e402685cd0dc219f4144849f070e05540b485ef01e22f3c33b823714e6441409c84bd162901360158089093e008413c86ef051219f438d89030ee208e412c804d020a13fc28385ef02c2385a082c1610bde2bc2026c0051d92399c30a927f1d65008602682890056022424f867d0e361b8436f802106361d6c4b6921b0b9a03c61c3802f02d209644948c1703d100be5e988f7015500863b8816b0f5e0c643a2802f021609040108dfa809b00ac044849f0cfa1bbc1e3843f0ac201343c68248817707e4073402b836217bc0d88167094205ac1c3831b0f5a1734144812d018e0fec0b0802b01e23f2c7dd8e29098a198c19e832f112621ec8f28221032a02ec0f440f1870e14cc26c906f0a5e1b8432b81b323ca12ec12f83e9020a0882015c12d03620584250816702d60e1c18d87ad055605540928289018e0fec11c8fc501361dc414c81e3039a07643858701125a152407883b105ba0bbc0158db1041e06144008f39126e119477b42dd8ee2162a14cc77107f60fa4042804108c6121a103c0370635059e0b38299051204b406383fb010a434c020811f040e1c2c4ce4167853204b40b081670bde0fca103cfcb040d0abe06d8d7082cf0a640b382798ee200bc75f4167825a031c144829902ce0abc1fd80370dde01343c682dd04f218b40b080c502aa0b7c32d80a109b243242b484b307aa4414373842509a90b7e3168037070e19cc0f284d9169e3f7c8648f83054e05f216ec0c7070e055482c8fcb07ce38a4262871b0cc618041a2846708ee0af403442af87f6120c7e58fbb03d90a6625081b084f334246518eae825b04b41fd827902d61ebc145809b07ce00bc3b881a107f6159c1f1845b1df109e609683fb05120e1c0aa82790636049401b85cd094205a45e988f7015640642744279825a0fec144838704e617342508169109203b2139c6ef04a701343c687b8825b0a241c38daf03621284129812d07f603b4869821d843a39fa129c253063609860b581b084a70e1c6d7812d07f60f9401b825304e60734380826084e712842f783e884a70e1c6d7812d07f600dc250808521a6072c02082610dfa047a11bc44707d20222113c277230108660aa8597012a05a210bc3bb0111085604a890683e704bc6cc86dd102647620afc37502bd071e8a6909c838b0e2407e86ea837b0f540bd415f8ec61e6c8bb88b70ad6134a0a8c6990df104860518a5281f712bc6a34021804206d207ac0f506c902260448a4f038a03ec524812113a605ac51a8953165209c4509827704fa27fc4f487411499048607d8973149103ee0448a4f038a1ec409089d301f629340a88a35072620d479a915f148905460448a4f038a05443d88a3482a32afc51280fb149a09cc13c815113fd04860448a4f038a05ac51a812104fa1eb452641218112293c0908361038a05ac51a836f02aa1e1c1c988351e6a29142e28c211c021ea451289ff0ebe0e140978d9917320ba44a54121838a05ac51a836f1426496c41a8f3501f629346538a4481f7071404487ad149d022607d808913a629340688a448113071404487b31469) (ReplayFast.packedGroup 6 0x7340f1862f0c5a18a433c867b00f200e402d81a50bc2200479c807c80b7016c0a181e30c5a223c074822b1a2503a602d888f01d219ec03f40e980b6050c31781e30c5a00e403c80530c5218ac6928d2919c633bc2f082ad099e03a440387eb0201016e31781e30c5a00e403c8053039a18a433d85f900b60d94690405b830a05cc1bc8e6f1dfe17844008f39126e3c0482c8db900b6054c16b86511eea3c120c2c1731dae3b6c6898e690bc2082c4008f39126e3b7482c8db302a619441498ee1113606120b9c1731dae344c1a18ed082e705cc1bc83211dd105ce68d82f51a41050e0b9862f00f2014c0f1862d007219ec31481a50bc2200479c8142834b0d4c76d414380a607340f1862d0cf219ec03ec1ab0cf619e40f1862d00a6073403e8373126e09b482e82390352069432882d7057a050a1b9ce69064239aa15ec5f9126e3dd4136c26d1db906ae6898d1b19fe0e04232823920b905ce33d85e5111e18bc0f1862d007201e402981cd0cf219ec2fa82bd08b2497c7e1875d06e6184c0b98569098209ec80d8809108e0f146898e691c3606ac77043739126037215ec67b00060af40ef841a857b19ec2fb85f50579014e31681df03c619ec1d980531d263a243158e9b06e6223c70686130cf218a40e68e970bea1d747148e9d1ca60e321d9c67b0cf244321cbc67917d10e3673080b307823a621c4c5271d810af692f8fc324f60af21c0c3811a3633fc7948d2687030c8413689371cd50dce68283211d190d4e77683211a490d3e47f84e1034317d40d080111f85021e0308087023d0ce67a0916f03a1021e7cd8685010d09b61908eee845317bc0304097812e165a01cc07924ae00e468941b98ec60e320daccbb1ae106862fb83d308ad064e1a781d081e303fc4e6403785d20d6c3c1400d874e0c5c00687af02e60ce401b8ae7032500de3d7837d01e1003611481a10326003401b8d99037206d41368730834308a40d08e0111ae3d0401b81b50c0a3e220afc55302bd0c9e14e82d3035e0c9c3a380831fda3d0a181c799130d0bf68e78f9281e703cc84342b78be20182138c5a70ae63d12136c11105f909961328db880db0adc036850309fe3872065c08d019a008406542659b6e14046cb42479afe33541778d80842b035c0bbcd7b1b020dac6bf41439dc23bcc1908d2a827700ec01f82648227044c13b82711551044e55b826d15ad018e2d384b320de08542cb4057947e09d44fe40558cb205da029cd0506f23a22019cd0506863a32016c02d1c66018c67a803305de0d0c1bc8e3500f238bc71686590e2a04ea019c06319ea00b471981451b9a38ac02a8e2f006638ec3be877b060638d471c8851039a0e9485b8e270d0e0b5c718403380aa018c67a802d1c6638ac0a28dcd006638d4222877f022500ce0318cf5005a38cc71581431bfa00cc2ca8e388067014c02a8e2f006600b4719806319ea38ac0e68e270ca60e044268f9916be38b4216807880ab00b4719806319ea050c6fe81451b9a03ac71580551c7614ac17c902480ab00b4719877d1c6a108403c405380c633d40168e3300a6015402b8dfd1c4e38bc71581cd1c6a1df41fc8e3a82272ffc71c406380f238ac2f882470396389c1df8113084638bc031843b1c6a10bc71686190c8a00b471983a1091e22546e68f39203a38c41c082d7023a13f42638dfc848f044c22c843b1c6a10bc71684231c5e072c7138033005a38cc30c877d1c76018c3228381109a21447cc90b7072e177c718877f0982373416b8e39058a4362089c02d1c66091c717832d1c6a01e438a90a5005a38cc1238e2f065a38d417a8e2d16a6091403c846111422fc4187811312050c3e2e58fdc822700b471982471c5e0bd4716804102260faa123c80d00d600b471986591c6a0dac8678e2c822713f4016830f1c6500ce016854b1c6500b6019807908720f9c0168e3b0bde00dc0f481ef07660bdc18d402d8bde00cc03c843919ea10ac716802d07ce38d430c841f1c5e015c3228037022611641c48843203a0e042838246822717bc0198079087233d401b83e70226366c06a8d57038e373409f82479c5637f412381e8822700cc03c843919ea0f9c71a842b1c5a107c71780570c8a044c6fe850707ca0e046ab884d1f32113c4a384c11c6e1de448a8e38822738ac2f78161118500ce1f38e35006633d41a98e2f07d200cc1f38e3519ea01e41b98e2d06a638bc4508bf10226118423682bd027e37342f6848082270f9c71a803319ea0dcc716914b07a900ce71580330396389a019c3e71c6a0fec0198dfd0a3a38bc18083fc806701e408980331c5a423c71c807907f622845f8855b07ea38ec28b84db09490fd61f387791c6900ce1fd83e71c6a01e41808e2f07ea01ac71d90d31aae044c260855b006618641748173003e1c3c4078e371f3211741e243fd91de38b21fdd13300f10fae80c8dfc87d343cc6fe43e79c560f9c0f18cf487cf01e421b807e87cb422c1ea43e3800e441a1eac13f1b990f461a3841086af0d5c0e840af8be217bc05743c18d02017a1deca5114c60f0453243bb94ba3d8453243b19afa35fc2808d528753169c384430f8a0241241878e2e87430fec337439787f60ef21c4c3fb203d0e061fd83ea811310540444379881602221b9c40d01110dae204808886cb1564044407d80fa)) (q (ReplayFast.packedGroup 6 0x9e05e80c0803f0c6c3b48398800b0014156801f06860adc77f4005800a0ab4776401f855a3492002c005055a0adc69283791dfd00160d680310376013c01c81d51f7639dc0b8834f21e61d747118005003e203c401838907ca143c1ea813f220a086c6fa8d8d1cb21a2c01386130bea062c7e182ab02190e261a790f31c460dac273813f1be90d3e1a981711e2e3c1c2308389000a0d3c10889030a06388a1a7c17107ca165c2918e23027e1dec6fa8fd71e45075601c81ad006206ec0b8865924be3f2c7148007243a0c3c230846921961c5c274403980623b9432c81ad00723b6a0d6c031037605c40d18ee51db61c5425341a3907e0f941a781a30012001c7e181ad0bea0f5c26f83fe837732f463c862d03a9013e0188d191a6618b432c81bb009e0f6a0ddc62d169a05c492f8fcb000e441c18784611a4900c60b8807f1a322d340188d2f1a4a06ec69a8fd719ca0ea41a98461071200141ce83e50b2e148c0a08cf2875318dc1e783db0012001c41f81ad08190e261a9846107110e7648182110a0633ca0ddc0310efe34ba018c39d07aa1fdc1ce83d5043633e430d851d19e6146c002850f07ca2d340b8910519b23eec0188d01003e203c401818b05561de469a90bf03750e761b584e51a6a1d74238434f869e33da1b8c3211c510dae7e290750bea0f8a180c2b71bdd079e15b836503530ab47824039873a00e20c6c4b3247504ee40983fc827337ac1b58df080d747dc18d4055856e01541d48629035201ac15683f917fa105a035c05512060d6c0c640558272015415682b7060201ac3cc8055071a0adc4af8fbb101a270c38891e50c0212cc0f79205058a079a09cc055055a0adc7ea830080d7015415682b700d617d4319880d00c101ae02a82ad056e0c040358fbb22620adc156805502720ee41e086fd0e220c047ea830102da203403587272232434c33184ab027625f46cc831a827704ec86983d882770dc42e1808521a604ec0b291190e4e0c444be831a87b3243c19584428273015415682b702720c060b780608273331c02a82ad056e04e2164c4cf1dad04e618086bf0d860d8c09c82c9040d0c062ff880c85930d94562418d855a0adc1d486290e16443c0d4803904063c144e1878d0f323c0c38f830102e634843f791f909ae495c03c84c105920632180cb5306010ea615682b70486257c13742e580fe34820d4c70b1f010686311816f834205bc7e541a185ca20fc00184b307ca0f140d4859703420f6c47f800707510b965fe83d705ca0f642fa804f046d105e20b824288330f941e2830485eb0d6c0828ee884870bd4121441782e60c060f18300865b2a2c20442638fb6282a0bec05102fa098a0c4c3e50b1a1a240c4852e83cb08c40f242f5865a3b6417a8eea865b090c196836b1da110561f2852511d20b4423981591fbd0a66855829887530f141d481a9001224aa209c28f034d05661a981591ec9103e1f280390356198216dc6311f3907be259840683db102c16d83fc834f07b40d381ee83f308dc030878707ca087c1e583ef082222e40fc42ef9b760bbc66d421f843e358a206c3e509bd0c0675a8eab05ea3aba121ced71dd20c0477e400d84860032115c22b00190d761ae800c830f061c00643f787ee003202fc05f00190eb61d6800c810f021c006440ba4e20032057c0af00191026568800c87530ea40064407a10a0032187c30f0019018e031800c84e309c4006413982720032202cf9b0019100e83b800c880313d400641a3834600321ffc4950019037e06f800c87fb224c00643fb8f9e00321fcc47900190fd6457800c87d73d1400643e9a0e200321f3cfa300190f962e5800c87ab156c00643d38ac200321e8c55f00190f162d3800c87831eb400643bf8b9a00321dcc7b300190ece3d8800c82d705ac006439d894200321cbc49d00190e362f4800c8703178c00643738b5600321a9c5a900190d26006894f04550ca64b1800c864317d488342d786321eda15ec78b0f0e3542114c00d0be208a215bc5ef00190ab62f8800c850b097c1a4825c84f30adc006426f801a17bc136c2790019099e3fe800c807300e433f415d86a20572019cd051d260bbc019925f1d2906c60f48817046d05be0038ffe82030404749400d82de00340d84243812a02347d142398c6616ca115c4bb15a1083e694820505de3c2a105c15902ae008a103cf0b1dbe0dac78141e5841e07420e7ce4107a106ae01c8f808353326c64f82ef167d069606e9118830f1214070811f232611441ce8ad0830b154c1b7873f0652166410383b900f619ac0304175814629420a9c13f1aa9050e30d818682033a241b58e9481d30314133400d801a05d2044c4cf0111025e5a992010b6501f604b828480bf16a4817405b9d563ad41bc8d0880730ecc316867b00be3eec0e7803900b5017e1d980390c523ae433c8f7700fa0ecc01c862d0c5619ec2fa861301d2203471491471d563af47328d091d7636ac70a83790d02090c02f8eb50eba3afa074c0390c5a19ec73f81e100b501f631783b300f200e431686290cf219ec2fa826903ca203403e88011e72050c080826900fa200479c80e8828717d4406905d047203a60748e64820308e42de80b281d31194757407d9d5609bc417405b9d563abc1908d0880a70cac7254039807217c41cb803980a6) (ReplayFast.packedGroup 6 0x8dc0ee85bd0e0e0de2008c381055a100c3488028800f004400382ad056e105a008c0130021007e38581e48023004433984c1055a3f2c40691471c52037448f806b0fc1004e00380110ce60ab47e5880d0026047c922828f07720adc0b6837100a6076402d40138e160042003c011098248740038fcb003e0444009810505760d540574013803e13040088ef5077205b40b08245055a004c035c1df09d1004e1c084c100222ff490e801f077205b4097801305be19cc33c80a1164202ec025800700160ab420a82b707ad004e1dc831b0025007e1dc84c100222ff477a801f00670ab422886a304f1007e1c0816d0982004490e804b1dea091410d8673055a0e6400f82a100d60b2c168832b01921c8c0b4853712720adc08282bb051200ca035c01103be13040088bfd243a027477a824504360ab403f8079055a3354682820903a1007e008839902da130477a8245055a004c0ef81cd06360e141528311003e0adc08282bb00670d0c019835501b63472009c4c10022487477a8245055a09046c78289127100461c084c100220694035821b0e26188c0209019220e021443785f50bee0ee4009816d0d8202f4376838523ee0c6c1bc406b898200440d2806b078204e400884c1055a4794406824282730a4c15682b70592081a035c2ad02720c02012c3a103aa125a008c26f1f761304114821b074607ac0b6800316420dac0f48289002217d488389391b320c6c1558047009600940d18459055a1bbc1e087070e220adc00291e500f2091c310818b0426201444f840d0d4236f2008c16d0982086c7e18e290022001c06e8d991e9e01ac1d54327862a0c9a0e7c3c1039d06fe1a981be81eb163c07a40b9878a02e20c3c353030d0dd61e2920283730dd40dc444387a2264a0acc4b302b104ee09d823e83db0f540f64097855a025a015c2ad005511061a9847485630e5c1584379855a0de210fc3d1043d0d2600c834883e70f540f9443b86e6122a21cc3d11ac510de1e88934885b19f4646440b87a246521aec67d235903a61c380e8832f0f4c0cb432587a6263218ec3c523690bee1a985dc857f0ab438d4297804e298a0f7c3d503dd08fe1ea840a844b1ad41f4420d88f6089405840f58b2203d20a8c315057d046e1c382fa821f2e0401340d7855a105a03bc5c50da2171c2fd8f2113a227f405b811b01ae0c941ba8a231b321bac43c88d7103201dc11f81d081af0e0436885c51e42035c52085c713a217ec4fe8387016e05a4088910911b2236c41488ad02a2074415481f5050208fc14b810e82370e042e389d10bf627f41c386d10b8a3c8405b816902220c7418f910911b2236c41488ad02a207440fa8281047e043e12e8a230952046a06bc6d10d2a169406b820d063a043a191ca3910be1f547a088db0da24424191831d17522902191c7871f3e22a40a881d10faa236c42f88251ee644248af85fb10f21d7c254831d064627444fe86eb06ba055451d8f57142210cc86f4201840236b2215c1c909450ffe3b083fe884f3f546904425855a059a210c2ad1df9107e27880df096e413a20cc2b7081f0ab469041378e22069a08ec3590f2504664818137023a04644e741378ee204dc1568e20877f0e841ab8bbd02410dc68a38fcb00e202f2119c2110eea02f20bec58d02f906f6375877108c608ca031c93922ea018c1b84159877e05640de42159d4637740a08e1082030854080440d841e091c10280d514e1102604180810045100625983d500fe0d94174839d081e34b2044c393107620e442987f30fa6154c03f82e9029a02243c2418d831a10221ffc54b1e0900a6014804c86f3009c75783791d7506ee30d81ba847311cc11c823087cb010c92880aa87c712dc20343db855a090e15b8242820b0aec082802687b31d845de43d787f20ca477a80e0879f0adc75a42bb85761baa1ddc3810dcd0ec61a9805108a211d21d4c38102b10e3e05083c9000505ce2208172847b269c671422f8632042a0b8c2ad1d25057610d822e80eb01d411b413f8c0e45ca08bc23d0da21b4c501400f9386003c3624027877228e401383c1120603f41a88a64804f0ee40b6813f004e0adc1c68117027e0f040f98a6506ca0dbc2598351071e20e43e98a290f3601fc397893b163d045e08b813f877228e2013c3c114ca0d441c6838107820dbc1c788371e82045c2598027027e2944348833923a20b8c4a68a16804f0ab415b802706a20dbc1c78837022e3d040b8864904d209dc2b581d10cfa3d2c7b4411786de0f041dd402786a20dbc1c788351e6a3cec7b08381056e057408889d7022e2f645a58b3322f602dc259875f0d962bec7b8802682bb05744eb43a18146296a0bec4b902f90e761ea841882df01840b782368063103c0184389810208da1bcc4911b550ae60588121022612620a2cd09028a3ad2132ca0d13f627f438c8a0482a713a40a9841d0762035c132415389d2107415c40fb895e03ec0a98cd6869f091c4aa820505de140c06a8cee868735fc6be834319a909e61a9848483ab0dbc7b041bb83163f641d04171872620e43f988371e8220d479a836f0f1a0eec1ea84b302e215ac4a487a9035b1d7c1ae41719ebe1924397836500fe428c200413f94a21dcc532410d82b603061d9816c817b0efc0b4404f81e2276201cca2101fe29b2018c3d504f1))) (q (q (ReplayFast.packedGroup 6 0xb4293830d123201cc03081d7045a0ae40128d4d1a921de46a540738cbe0012016c2b7000a19f4156843f005a08da036c2b7000a19f4156843f012e08da035c0050cfa0ab402f84410dfa0f0a01cc3b90866008402d80190012041c04682b70782001415682c70072059c40d802d03a2110c11881d7036901761c080210016016c00c800902ca05841258107011a01341dc8b21056e0e341e080050b2e14bc298878903321eac1f6875f04e211041df82b915262d842658b9080b700ac066404d80560254066400b804200ac0d7805b012a002c026802280170e0402d858d089606bc1c18021016e0adc002867d00160d2409483e107da14c401382af0ebe1da407382bf0d96171424d87a480b70e040d7838300420adc1c680050cfa016c005834912ba0fb41a2800104be431c0f486fd002200fc86d805d03a1016e0d7802100560ee4026822102d9013615b80050cfa0ab4004808300c23f7c0f4404187020ee4590838d02fa0b5201ac38107722c841c68005079a12cc16a402b856e001433e82ad07de0e22010c38107722c8415b80050cfa0ab40b68d9900561eec010823700c2069c18d804103620004160818f009a44142918065002900861c08005077205b415b82ad0cfa00ac3dd8b21071a0f0402d8021016202b48a68091006a0e1c0098041067604942cb853b0a4a01a201ac38100560adc15680050cfa1eec01080ad0122016c20e83b902da009c6cc8b21071a00b425983f90b2e088c49e8c84805b0f7c892809680430014040805b083a0ee40b682b7055a19f401587bb1b320f0401083c708f60afc1968223238638140b1812702f6430c19491ef1242023c07a82ab00d2075c03280050cfa0ab4016806b006a3a5400286ef037619143238e5e80d70adc002867d1bbe375c3be8dd880cb0ee4912405b800a0ee40b682ad0cfa00ac6cc838d0816016c010801108d6114437682be80b70e04002867d056e0ab401587bb07722c841c680b1015a07dc048803f0b2e12e4221894d000a19f415b82ad087e00ac3dd80ad01220ee4590838d016200fc293816d1b320f040e3831b03de014e3648068807f00143c4844311cd00ae1c083b902da36641c68005055a00fc0418081005604ac029822505c63d7418d821c80a70e0400283b902da00fc0408083005604ac15b83c1083a14b4297812712420ed411c8f5d020e02e201fcd99056e0ee4002867d055a08dc03081a7063600fc02681e900e6004c0d8404d85860b041f5847280830adc156838700260eac0399112807f0e0415680050cfa0adc030843907722c841ae8033071e0f2405d8051057e017c16791c280570e041dc816d1b322c8415b838d07820014041802b007e010420e83c700a61bf4233804d23ca0de418d81d700b602d40c6405ba3ee47b404c83aa80a70adc002867d055a0afc13c822321ed01061c0803f006600141dc816d1b3200ac0418081056e0ab420583e70dda3ee42c6845302f614c485587cb00a500fe0158005077205b40408d99056e0f0433e803f057e04547f08fb90ede21ec20480410132163422a837500b5018e1e083b906ae064c520405b855a014e059804787720f04132404187020ee459082b7071a001433e82ad067a0cdc197834503fe02f403e80510a4618cc21f403f870200140418d9907722c8415b838d055a088c43d8409007e026419e832f03fe0cdc1a2807d0dda12cc2fa83df081500fe15b800508aa43dc1f686ec8057001404183b902da0ab41c383ab03f609740e5821c80531e1c341401387022152003c385017900161dc807f056e0ab40038013073a1bac00288fb05ea009a002c39d0dd60d6c15b8005055a22341ce86eb06b60adc00282ad00ca21bc88c8041007e3f9c02a81e4802705b415b8005055a004c274816102761bac1ad8d2080270e040b682b7071a000c5908005055a004c69d835b0dd6366425985970122007c1fa82290ce60a6200fc381008e44140564013856e05b40b0816502760414375835b04663472003c00702da004c0b28161056e0ab40b380dd003e08a41b88172803f00140259151243a00ac137401382da058415b8005055a019443790d3008200fc009824320b20afc02a84050eea331c8c94007870205b415b8005000e0ab400f816906560cdc1c38029034a014c02d82350226375470681411119016e00282ad03b6086c0eb81010401014e00288a3135223ec35a815d01ad00a615b8005055a00a200fc2b7000a0ab400f802986ca34ea00fc2b7000a0ab437781a500ce40648698041007e004c0808243113636ec6c98dc1111a36cc321848e8027434c15b800506ca007a002c3a702da0e0414483a7055a001437582b70e2e004c1ed826f0b7a010480c816900da0e143b840138e2e0adc002828f1faa3f141088ec10eea49141d386eb055a0d3a002c28f000a02c492288a307020e9c59082b70e2e000c1368229220a3f0c02384b3064100161c083a716420a2414782ad002600141e283d509660e741e088730e221c5c01480870b2605640c38063041e081412382ef01aa1dfc6914005800a0a3c00382ad056e1c4438b8177023e0482002c013004e0a241478007055a188c10d8053056e1c4438b8279000a112c03c824704262cb45544053855a0adc0d04029855a0f5438b816e80271c5c15b8289055a) (ReplayFast.packedGroup 6 0xdfc55f878f035e28a2074c0bb0f1a00d205dc10d0175032e1b181d080d71a1403540bb806a0ecc5324093831e0b8202bc05704fa02ea025c39706a6042c0c0804b0822014422882fb012640ca025c3d107da012c21b407985520e1c03c80cb12a20d7c21840e78a460ea40bd40e1824e12ec7fd404b91f2012c0c640db88aa014a06bc12700e9003637582ad001903561a68f6c801b0d6c03f84fd084e003203ac39700ea018411b84390796148c1c783a9004501d6033807480030004200400f8002003a067c00104c5032e00081888193000416b40c380020ef205ec38105f9015e00080568177000414540b98702086203ec38100f902ce00081b2816300041bd40af87020b8a056c00104e5027e0008116813b0004166409980021cb204bc381060902561c0814a81270e044ae409187021b02047c001049d02361c09104810f00047284085870214c203cc0011ef101ce0008f7680db0004371406b80021b0a032c0010d89018e0008a3080bb0004535405b8002287a029c3810b2d01360008a3e808f000453c404580022772020c001052900fe00086e88073000452c403580021eda019c2ad1e0100c61c084b307aa1b1c664852e805f085c15682b71dad00b600084b3073a00c2015c0010355009e2fa862b179d009605480a7004605ec67e4021878e0e5c3c387cb086e030c18740118f0e0e5c1ee83631eae07d447e9199235e1d641d68bce801b0ab417a400b86c20a743c3819b1eae15c40e7812c800b0ab415b8efc8003001400083510015000600680050002240c1e0895314410036002836f0002240c2e0854b01fa1d841139177063e1cbc822800d062a0a745bb81d0801b0f04519400b80020712002c3c10772290400580110d6a0ee4002800d0e5e0fdc0cf400d8002240c35c800c80230004481800d1c7e236c3ea83b9146e472c013400b80160742006c3b913fa002c00089030a9607441448001056e0ee4002867d0dde00343b885431d4a3c7413f882110060044155818f0286395a008c0010ee20adc1dc831b1d8900361c081f50512000415b83c10772001433e82ad070606bc02286fb050a10fc0b683c7021600ba005c02707820ee452083b9106628dc00089030406018c15b80050cfa0ab41ec8035078e0e2c1ff4001801a002c0008289077227f2006c001051e043c0e8400b804e00041348393106a3cd4005828907823804506400b87020d440008005001a009c008800b0d8e1d7c173400b804e09a430f800a802300040138711051200ac1568025002200846cc90f100be016a012c001004e09a41c9883705120a3c19c81d104d62802006c00104d20e4c41b8351051e00340b08d99004e008419c80111742289a010c269072620d479a82891c02011a008c711051e0adc002867d055a0fec63a84530f7602aa006c3b902d9002e0ea89d880030e0400584b3000200841dc8b21000a05b40b0823f0d8e0fb404f90ab0ede06443e5860722f1002e000802100560adc1c683b9000a009c405800b01960094016803307da1074008800d07d2464c20480e70ebe1ca446580f9007200fc511819f02be28ea01fc3c10772290201cc06305cd00ce1c08005005a020c01280210056000440582b707820cb411584d90a66008c8f286650ebe00cc15b80050cfa0ab482b4033804e02dc0198063077224c41e085c51e22486446b8f41006a38945204035877228ea019c1d707720c6c03d802701d22dc41b391f701f22df478889d913822362016c381004a008401580010016032c40583b916420adc002867d055a10e411b8061034e0d741c783c9063602ec1d882bf00be03848e182a104b6095401182b501ed0096005802100560004065803310160adc1dc80050cfa10b41128579065a4714130841280170004010880b00560ee459082b7071a0f04002867d001600d402d9175127226ac0468093005a01cc0848025007e3d74293831b00a5009615b802500ca126201ac3810042002c000880b056e0e341dc80050cfa0ab401a86fd0dc21b7c12c832d008201cc0a780610a62020c2c783b702d900d6000802110160ee459082b7000a19f415682bf00da0fb401a8061026e01cc319831b04a2095c05082b502cd00d6002806d07da19f415f8021001600041e0841d006a3f8484c876f00720134002867d055a3c2c15b82ad0efa3c0a026c2ad1e2900e615b80050cfa00e43bd8779084100e615b80050cfa0ab4786877f1e0900d61c083b916420e340bf803f23a9002e002867d12a205e415f4001806a0084005804d00b60024046805d036e01ac00c802b1fa600b408480010972148401c802502fe2a6411881c10879009615b83c10772009415c40398016008402d8009006a0134046805d036e01ac01680010a4212e400c80cf02123f4c15b80fb03962e6401c8d4080030e04010800b00b6006401a800902123f4c026808d00ba06dc03583b916420adc1c683c10b2e14c41a083330f1200043d582f705960ae401c80251a8100d61c080210016013402d8009011a01740db806b07722c841c680050cfa12cc01a8597007e0fd42c182bd057d01ae1c083b916420adc1c6800504a6110202ec0210016033c010800b00b6024c0468019001201341dc8b21056e0e341e080050cfa0ab40b081650496041c02e858f096612e4364806b0072)) (q (ReplayFast.packedGroup 6 0x3664156800c800f0c740354003855a00241e2800102da12cc05783630f0e055402983d30006001c097800b07e5001e0008009000e00360b6831b028a0fcc6f08161038e363a003cecb0e9e1b940bc8f5d0522363c0ef809f007e3c243bf8f1280070f1425980af06c61e1c1e98155002a3ad41c3800b004a0c6c3498f5c800305b40aa8009000200d401080030002002401a80a901f20f4c0b683c7072e1bac2a5802d029a0524634807b0222038c13383911f4e001a001c00900020f4c01a816d072e05540268a390da20084375854b010e0ffa000c00906ca05b40aa807f0002000c3758b2904fa0a5c15b800c8003002402680010dd61d8401b88b51e6a3dcc51c400b89660f1400583fd05e20bac03e400b85e60bb403e4009806a002c0048011946e013451c832300ed002e00480130072002c0b680110aa60d84011831500c615043758029087600ba014c023062a018c3b1815506c20f440d4814f005209a402b8277070e07440fa82a9031e0a441598bf90d521acc39b80d921b62332014cc21052d00961e882810029008e15683ce802b00fc04f80328027230441c87d3106e215c41a8f3504fa00440448553001605b41b080090f0e0dcc1b78b2922121bac1e88a5102e216840098a290ec62c2419887a70f06280c2ba86f10502028c22f401382aa0e1414e812f1b3201f40fe8151127248ea008c05d06de230411d88348017004400582b70026017402d82ad0309004e00888c1106a3cd4653836f0216297404e80ff014d002e2a9805d14ba035450c400982da0adc004804d1476154c0058171056e0ab4004804d1476154c0b6800b0046004c1b08787004a077400a83dd05ba010438e83cb041a046c1024025855a002451d8553079d008e03f80e8802b0024009872f1476154c02682ad056e05b400a80f9079e077418a81df084a024406b8004802b28ec2a9815f14460c541e740138012004651d8553055a0adc219810b1bdd002e134805704f6074435e83dd055212c439288230eb1002615682b702da00241b2807f001601740c2836f00b6005441c87f300460532005c27d01d1002600480f9055a0adc00580130976008c13e88c1106a0dbc79a910914ba154c008402382da0a5c058836f002a20d479a8f11019e1d7c3b182d301c500561c98b2304d2015c0e886bd07ba208c15440138016002407c8b2102da1e1c1b983a900a6004c4608393016209dc07081d108120092009c00b056e05b441a8f35002a0a5c1b780131e21005641a8f350016002407c82ad056e05b413e836f221229742a98185013a038400840138ebe1d8c8c9812f01c500461e7817103ba10940ef807480171bac00580291069002e37582b7164205b4460839300ba002c2a080e280130ab415b8b2102da0024375854b002203740858013002a008c03d814d005b1fc4014cf3522cd008e3c3837300a611448cb83bb025a0b744c082c5173206f200ac0ef24761934158401381ba02d447c803d232d004600486eb0a960ab4180400b870a015c13b801103a1002615682b7164205b43c380090016008c1c38013018e031400a802906c61af41ee81f50552061c392803b0c7612c43ac402983a2064c02482771cf2375c1b788350aa63cd40c1805c802b05b400982ad056e2c840ca8025043e074413b8015011e242c01681df0e3a07e41e4812d037e0c6a011cb2100ae00fc04f82151bce01040ee802480170ab415b816d022204bc093816101c60da4005807b028e1fcc41c8fbd1e5a230492d834b0326015c02d86bd12e1002e11e807503be3782004c2ad056e2c840b680090016049c47c90c30c9a018402f84e880170adc156816d16420374085800b01c60da40098057013e0e4c41a8f3500520f2c01e8043004601042744029a47602143af87a680131e1c00480dd0216002c071816500510026004923b075100a6085836101ba1e1c066802917f2012a014c369056e07c4128824d03ea07440c98277164606e441b8839184215dc3e087f314ba154c0a482d91cc5002e1c28029025e366400583f081530e5c1e983c7064a0c0c27b4087810e3c02053c2ad1bdd02463b88543056e3c12046c32703f900c620d878706e612cc02980b922f2033430382af035e00c202fc1df1b1d01261c38083010207240ee83d100260244494824d018a08ac43d804907da10743b783e90f42453a016c3e51b621c740ca402586c600841cb80c107a21af41ee878700460f2c016808d24760092016c18700be05ea012c3c907960e5c1e880a7011a05ec25d84b9043e0654012828d0edd008e1cb80c107a21af41ee878707d20bec0b9839100c2029c05483ef01ce04b41d6802302160a9c3ac400380060e741ea84b303e600b468583bb06363b2c064402d87aa00b2059c241207603b204cc0bb017e056c06880b3106241045be86cb00c61d7c04c84ed0099026605d80d1102a3cec41a80bf2082018c41886cb02b602cc8aa809881a3034405d4099872602641b687e300b503a60748d2081eb0adc6f940e9800a0784749400585d2001205dc29701d203d405d81d101ee29747bf88c51e6a17241bb89490ffe280a07bc0bb01ea074434b83570f1a25cc07b809b118a00048b787910dfe294207bcf351e7625cc7d68b33013604443af83fc81eb056c0b6829701ea0ddc50140f58506) (q (ReplayFast.packedGroup 5 0x154c00583b300de03c46f9400b81320034002800f00221c8400180010632002c0098751002e0064081829f032e418404980650029005e25983c50102020c1058409002e014405080da802f0fb43b58133047d004e04c801100163e7431c8001001a000c002800f05b623a40a7846f0bee479403689d90aa6020c1e88007016a10ac069400d80020ecc04c800f000a0f440008011001a180439084b3012a020c00984070ede0c5c1be88eb027e01b419f80030eae221c05e8307039226ec022400f8022003c00584c280270ecc834400f8132001400983d3000200443b8837d0e42000c1d9829d0ea20c4c04584a3026a417c00c8157096e0f8c0cb8093050e003c00f8015833a02b46ba4013800200443b88721001a004c04584a280270004008800d06b21dc4390800305fe417c17c83b318ed00460018001002200241be8013002a04d482f82a3062e0c240e1846f0019005600980010006004400480170019004e1568001000600440048013002e00141e9837d074a0ecc1859171079a009a009c00507a600040018009026a417c1f18317086a10bc7f54011800a00041e8801107f2108c21483a51fd5004600180c10132004400189d90aa600141e880010d92004c299808508521c8c3a983a700e618c4069800680270264000800313b2154c00283d120f2421c03380f31f6e3ed400c832905c2024c79f80ab0846074c44640118002002c3648017003a04a432681c308dd00361d986c880170ecc0004005800600141ce800906ca000418b80228013046404c876111c9001600083b301320d9400180050002273418c8022800f02640018044800b02640d2800313b20aac07f873f0d9237a40f18df705d20112001c16b000300241e2800306ca01fc00086eb07aa025c207400180021d84026800306ca001401581e6800300d4000800300fe0d94594841904d2015c13b89a903a2032c02a8f6a800700040b680090006004400388c1106a3cd41b78ca70185001e023829706a217145d080fd2432018c0d686ea800700040b6878700061bac008800701fa254c59485c10696016c02b8123011a018a003c00100061bac052801080070004004816d0f0e05541e284b300a60f4c008800300f602540418007015e002c1348057070e01e43cf8fb3024e00c2005c7d7016e36641c98835104e3cd41b7800b052e28a43b18b090f4e280c36584bf0551002e6538c2100c5001e0e8819304ee0e4c3eb883b016e1f946cc80e5072a2e840ba4003800200240b680110f0e05541e284b300a60f4c00181d104ee0e4c41a8f35000e3b2c00580a302ea329c01c400b83a209dc0b687e7016e) (ReplayFast.packedGroup 4 0x83a5055a000c0028001074e0adc0ca824901da05ac89a400380060374005400380020e9c15683a5000600140038009001603b44ab8071047d002e00083a7055a0e94001800a800f00041d382ad074a000c1d9800f000e152c04d800b02620fbc11f400780020e6c1d382ad074a0adc0068003000a34ec8f48006801f0ab415b800506ca0b92006c00300020e9415683a70536002e00280b2800f001469d903b14fd001600280070022042a002c0010632001c002800f07a2004404180810016193405a923b045602f42149056800f0264002800f07a2000c00880810002002c006800706b20474312831905a20ebc19a82a11f6e063c0e981db0386006c034827b04ea3dd412f8a7a801f0264001801113b2154c000800b0766003c009806f01ea026400080030016003c0098011009d004e1ac86250011003e00080030022002c82f801302160d6400780088027004411780008023002c002800107a6004406f8991086a0e9482b4011800a020400580030022417c0758fb507ea0d1c1e6841d002e0fe2008c00507a60f140408083041600040058003055a0e6c1d383a5073e00440078107083e006415183c721fa0c2c18381ed1206054c09e88a6802300240f683f4801f0a7402c84a2801b0264000800313b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32328 : (runProg 6 (evenMask 217) (s32328,get4 s32328 0) p32328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h14 h28 h40 h60 h63 h64 h72 h76 h78 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32328 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1091,(R (R Z5106 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1822,Z6382,Z1822,Z1822⟩,⟨(R u113 Z2512 113),(R Z7312 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3759,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1228 84),Z5218,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1972,Z6564,Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z7636 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4150 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1403,Z5700,Z1403,Z1403⟩,⟨Z2198,Z6813,Z2198,Z2198⟩,⟨(R u128 Z2871 128),(R Z7799 u40 40),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4442,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z6074,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2316 109),(R Z7010 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1133,(R (R Z5125 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1850,Z6434,Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z7375 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z259 8),Z3816,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R u93 Z1287 93),Z5418,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2070,(R Z6608 u40 40),Z2070,Z2070⟩,⟨Z2757,Z7668,Z2757,Z2757⟩⟩,⟨⟨Z531,(R (R Z4170 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1470 29),Z5954,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2229,(R Z6856 u40 40),Z2229,Z2229⟩,⟨(R u113 Z2921 113),Z7825,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,Z4539,Z934,Z934⟩,⟨(R u80 Z1649 80),Z6122,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2334 45),(R Z7099 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1158,(R (R Z5146 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1866,Z6474,Z1866,Z1866⟩,⟨(R u49 Z2576 49),(R Z7523 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3866,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1347,(R Z5482 u103 103),Z1347,Z1347⟩,⟨Z2136,Z6676,Z2136,Z2136⟩,⟨Z2782,(R Z7712 u28 28),Z2782,Z2782⟩⟩,⟨⟨(R u12 Z569 12),(R Z4222 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1495 93),(R Z6000 u40 40),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2246 12),(R Z6906 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z2965⟩,⟨⟨(R u84 Z1017 84),Z4694,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1735,Z6156,Z1735,Z1735⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7150 u40 40),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1197,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1197,Z1197⟩,⟨Z1951,(R Z6516 u28 28),Z1951,Z1951⟩,⟨(R u113 Z2614 113),(R Z7570 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R (R Z4122 u14 14) u78 78),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R Z1383 u28 28),(R Z5560 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2171,(R Z6753 u28 28),Z2171,Z2171⟩,⟨Z2820,(R Z7746 u40 40),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z755 80),Z4354,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z6036,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2279,Z6959,Z2279,Z2279⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u84 Z1034 84),(R (R Z5088 u14 14) u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u80 Z2470 80),(R (R Z7240 u28 28) u40 40),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R (R Z5110 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1832,Z6396,Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z7325,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3763,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1234 84),Z5229,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1976,Z6576,Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z7644 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4155 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1408,Z5745,Z1408,Z1408⟩,⟨Z2210,(R (R Z6831 u28 28) u40 40),Z2210,Z2210⟩,⟨Z2876,(R Z7804 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R Z906 u20 20),Z4476,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1606,Z6082,Z1606,Z1606⟩,⟨(R u109 Z2320 109),(R Z7014 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1139,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨Z1854,(R Z6450 u28 28),Z1854,Z1854⟩,⟨(R u113 Z2549 113),(R Z7493 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3826,Z292,Z292⟩,⟨Z1304,Z5424,Z1304,Z1304⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6616 u40 40),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2769,Z7680,Z2769,Z2769⟩⟩,⟨⟨Z554,(R (R Z4174 u14 14) u78 78),Z554,Z554⟩,⟨(R (R u29 Z1483 29) u61 61),Z5974,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2233,(R Z6860 u40 40),Z2233,Z2233⟩,⟨(R u113 Z2934 113),Z7846,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z959 u20 20),Z4568,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6130,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),Z7111,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R (R Z5151 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1870,Z6482,Z1870,Z1870⟩,⟨(R u49 Z2586 49),(R Z7539 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3875,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1353,(R Z5513 u103 103),Z1353,Z1353⟩,⟨Z2151,Z6682,Z2151,Z2151⟩,⟨Z2786,(R Z7721 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4318,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1499 93),Z6008,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2251 12),Z6911,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2982⟩,⟨⟨(R u84 Z1021 84),Z4716,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1750,Z6186,Z1750,Z1750⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7177 u28 28),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R (R Z5173 u14 14) u78 78),Z1201,Z1201⟩,⟨Z1957,Z6534,Z1957,Z1957⟩,⟨Z2626,(R Z7589 u40 40),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4132 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,Z5589,Z1388,Z1388⟩,⟨Z2178,Z6767,Z2178,Z2178⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7769 u40 40),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z776,Z4378,Z776,Z776⟩,⟨(R u29 Z1554 29),Z6050,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6975,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3041⟩,⟨⟨(R u84 Z1038 84),(R (R Z5092 u14 14) u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1788,Z6274,Z1788,Z1788⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z7245 u28 28),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,(R (R Z5116 u14 14) u78 78),Z1112,Z1112⟩,⟨(R Z1840 u40 40),Z6412,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2521 113),Z7339,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1242,Z5252,Z1242,Z1242⟩,⟨Z1996,Z6586,Z1996,Z1996⟩,⟨Z2734,Z7655,Z2734,Z2734⟩⟩,⟨⟨Z512,(R (R (R Z4160 u14 14) u78 78) u103 103),Z512,Z512⟩,⟨Z1412,Z5772,Z1412,Z1412⟩,⟨Z2218,Z6839,Z2218,Z2218⟩,⟨(R u128 Z2881 128),(R Z7810 u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4518,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6092,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2324 109),(R Z7042 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1144,(R (R Z5134 u14 14) u78 78),Z1144,Z1144⟩,⟨Z1858,Z6458,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7504 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3847,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1333 u28 28),Z5448,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2084 45),Z6632,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2774,(R Z7698 u28 28),Z2774,Z2774⟩⟩,⟨⟨Z558,(R (R Z4182 u14 14) u78 78),Z558,Z558⟩,⟨(R u93 Z1487 93),Z5984,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2238,Z6867,Z2238,Z2238⟩,(R u60 Z2947 60)⟩,⟨⟨(R u84 Z968 84),Z4598,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6138 u40 40),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),(R Z7126 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R Z6494 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R Z7543 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3879,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1357,Z5526,Z1357,Z1357⟩,⟨Z2157,Z6714,Z2157,Z2157⟩,⟨(R u63 Z2795 63),(R Z7733 u40 40),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4332,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),Z6016,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u12 Z2257 12),(R Z6921 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z2992⟩,⟨⟨(R u84 Z1026 84),(R (R Z5062 u14 14) u78 78),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1754,Z6200,Z1754,Z1754⟩,⟨Z2435,Z7212,Z2435,Z2435⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1209 8),(R (R Z5179 u14 14) u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1963,Z6542,Z1963,Z1963⟩,⟨Z2660,(R Z7608 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4137 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5645,Z1392,Z1392⟩,⟨Z2183,Z6772,Z2183,Z2183⟩,⟨Z2841,(R Z7773 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4390 u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1564 29),(R Z6057 u28 28),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2301 45),(R (R Z6984 u28 28) u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z1042,(R (R Z5096 u14 14) u78 78),Z1042,Z1042⟩,⟨(R Z1812 u103 103),Z6354,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z7266 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1120,(R (R Z5120 u14 14) u78 78),Z1120,Z1120⟩,⟨Z1846,(R Z6420 u40 40),Z1846,Z1846⟩,⟨(R u49 Z2525 49),(R Z7348 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3799,Z244,Z244⟩,⟨(R u29 Z1255 29),(R Z5285 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2002 u40 40),(R Z6601 u40 40),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2750,(R Z7663 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4164 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u84 Z1450 84),Z5800,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2222,Z6843,Z2222,Z2222⟩,⟨(R u128 Z2886 128),Z7819,(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4527,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1640 80),Z6114,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2329,Z7064,Z2329,Z2329⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1148,Z1148⟩,⟨Z1862,Z6466,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z7509,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3860,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1342,Z5464,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6648,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2778,(R (R Z7707 u28 28) u40 40),Z2778,Z2778⟩⟩,⟨⟨(R Z562 u76 76),Z4196,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z5992,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2242,(R Z6893 u40 40),Z2242,Z2242⟩,(R u60 Z2958 60)⟩,⟨⟨Z979,(R Z4623 u103 103),Z979,Z979⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u45 Z2384 45),(R Z7145 u40 40),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1193,(R (R Z5161 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1924,(R (R Z6504 u28 28) u40 40),Z1924,Z1924⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3883,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1374,(R Z5543 u103 103),Z1374,Z1374⟩,⟨Z2162,Z6726,Z2162,Z2162⟩,⟨(R u63 Z2804 63),(R Z7742 u40 40),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4340 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6951 u40 40),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u84 Z1030 84),(R (R Z5066 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1760,Z6246,Z1760,Z1760⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z7232,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3339⟩⟩,⟨⟨⟨Z139,Z3738,Z139,Z139⟩,⟨Z1216,(R (R Z5188 u14 14) u78 78),Z1216,Z1216⟩,⟨Z1968,Z6552,Z1968,Z1968⟩,⟨(R u84 Z2667 84),Z7625,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z459,(R (R Z4143 u14 14) u78 78),Z459,Z459⟩,⟨Z1396,Z5667,Z1396,Z1396⟩,⟨Z2187,Z6801,Z2187,Z2187⟩,⟨(R (R Z2864 u40 40) u64 64),Z7780,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4406,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6066,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6990 u28 28),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5102 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),Z6366,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2508 113),Z7285,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3489,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1095,Z1095⟩,⟨Z1826,Z6384,Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z7313,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3760,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1229,Z5220,Z1229,Z1229⟩,⟨Z1973,(R Z6570 u40 40),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z7637 u28 28),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,(R (R Z4151 u14 14) u78 78),Z495,Z495⟩,⟨Z1404,Z5711,Z1404,Z1404⟩,⟨Z2199,(R Z6818 u28 28),Z2199,Z2199⟩,⟨Z2872,(R Z7800 u40 40),Z2872,Z2872⟩⟩,⟨⟨Z883,Z4455,Z883,Z883⟩,⟨(R u93 Z1590 93),Z6076,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2317 109),(R Z7011 u40 40),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1134,(R (R Z5127 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1851,Z6436,Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z7383,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3820,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1292 93),Z5421,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2073,(R Z6610 u40 40),Z2073,Z2073⟩,⟨Z2763,Z7669,Z2763,Z2763⟩⟩,⟨⟨Z538,(R (R Z4171 u14 14) u78 78),Z538,Z538⟩,⟨(R u29 Z1473 29),Z5958,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,(R Z6857 u40 40),Z2230,Z2230⟩,⟨(R u113 Z2927 113),Z7834,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨(R u128 Z1650 128),Z6124,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u45 Z2335 45),(R Z7107 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,(R (R Z5148 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1867,Z6476,Z1867,Z1867⟩,⟨(R u49 Z2577 49),(R Z7531 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z320,Z3868,Z320,Z320⟩,⟨Z1348,(R Z5483 u103 103),Z1348,Z1348⟩,⟨Z2144,Z6678,Z2144,Z2144⟩,⟨Z2783,(R Z7715 u28 28),Z2783,Z2783⟩⟩,⟨⟨(R u12 Z574 12),Z4236,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1496 93),Z6002,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2248 60),Z6907,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z2971⟩,⟨⟨(R u84 Z1018 84),Z4696,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1736,Z6160,Z1736,Z1736⟩,⟨(R u45 Z2395 45),Z7153,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1198,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1198,Z1198⟩,⟨Z1953,(R Z6520 u28 28),Z1953,Z1953⟩,⟨(R u113 Z2615 113),Z7571,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z4123 u14 14) u78 78),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R Z1384 u28 28),Z5573,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2175,(R Z6756 u40 40),Z2175,Z2175⟩,⟨(R (R Z2834 u103 103) u127 127),Z7748,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z756 80),Z4356,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),Z6038,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2290 u76 76),(R Z6960 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨(R u84 Z1035 84),(R (R Z5089 u14 14) u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1770,(R Z6262 u40 40),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z7241 u28 28),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5111 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1833,Z6402,Z1833,Z1833⟩,⟨(R u113 Z2517 113),(R Z7332 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z218,Z3764,Z218,Z218⟩,⟨Z1236,Z5233,Z1236,Z1236⟩,⟨Z1989,Z6578,Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z7645,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4156 u14 14) u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1409,(R Z5763 u103 103),Z1409,Z1409⟩,⟨Z2212,(R Z6832 u28 28),Z2212,Z2212⟩,⟨(R u128 Z2877 128),(R Z7805 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z907 u20 20),Z4492,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1627 u16 16) u28 28),Z6084,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2321 109),Z7017,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1140,(R (R Z5131 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1855,(R Z6452 u28 28),Z1855,Z1855⟩,⟨(R u113 Z2550 113),(R Z7501 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3827,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1307,Z5427,Z1307,Z1307⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6620 u40 40),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2770,(R (R Z7689 u28 28) u40 40),Z2770,Z2770⟩⟩,⟨⟨Z555,(R (R Z4175 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5978,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,(R Z6861 u40 40),Z2235,Z2235⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z960 u20 20),Z4570,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6132,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2358 109),(R (R Z7120 u28 28) u40 40),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R (R Z5152 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1871,Z6484,Z1871,Z1871⟩,⟨(R u49 Z2587 49),(R Z7540 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3876,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1354,Z5521,Z1354,Z1354⟩,⟨Z2152,Z6684,Z2152,Z2152⟩,⟨Z2787,(R Z7725 u28 28),Z2787,Z2787⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4322,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1500,Z6010,Z1500,Z1500⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6914,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,Z2989⟩,⟨⟨(R u84 Z1023 84),(R (R Z5058 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1751,Z6188,Z1751,Z1751⟩,⟨(R u109 Z2409 109),(R Z7180 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,(R (R Z5174 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1960,Z6536,Z1960,Z1960⟩,⟨Z2628,(R Z7597 u40 40),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4134 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5590 u103 103),Z1389,Z1389⟩,⟨Z2179,(R Z6768 u28 28),Z2179,Z2179⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7770 u40 40),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z813 80),Z4382,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),Z6052,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),Z6977,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3045⟩,⟨⟨(R u84 Z1039 84),(R (R Z5093 u14 14) u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨(R u128 Z2478 128),(R Z7249 u40 40),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R (R Z5117 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1843 u40 40),Z6414,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2522,(R Z7344 u28 28),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1245 84),Z5271,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1998 u40 40),Z6588,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2743,(R Z7660 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4161 u14 14) u78 78),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1440,Z5774,Z1440,Z1440⟩,⟨Z2219,(R Z6840 u40 40),Z2219,Z2219⟩,⟨Z2882,(R Z7812 u40 40),Z2882,Z2882⟩⟩,⟨⟨(R u84 Z922 84),Z4520,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6096,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2325 109),(R Z7045 u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R (R Z5136 u14 14) u78 78),Z1145,Z1145⟩,⟨Z1859,Z6460,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z7505,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1335,Z5449,Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z6634,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2775,(R Z7703 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4183 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R Z5986 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2239,Z6869,Z2239,Z2239⟩,(R u60 Z2949 60)⟩,⟨⟨(R u84 Z969 84),Z4599,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6140 u40 40),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2381 u78 78),(R Z7129 u40 40),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1187,(R (R Z5158 u14 14) u78 78),Z1187,Z1187⟩,⟨(R u109 Z1906 109),(R Z6496 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z7544 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3880,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,Z5527,Z1358,Z1358⟩,⟨Z2159,Z6715,Z2159,Z2159⟩,⟨(R u63 Z2796 63),Z7734,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4334,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),Z6018,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6924 u40 40),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u84 Z1027 84),(R (R Z5063 u14 14) u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1755,(R Z6202 u40 40),Z1755,Z1755⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7227 u28 28),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1210,(R (R Z5181 u14 14) u78 78),Z1210,Z1210⟩,⟨Z1965,Z6544,Z1965,Z1965⟩,⟨(R u84 Z2661 84),(R Z7609 u40 40),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4138 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R Z5655 u103 103),Z1393,Z1393⟩,⟨Z2184,Z6774,Z2184,Z2184⟩,⟨Z2844,(R Z7774 u40 40),Z2844,Z2844⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4392 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1565 29),(R Z6058 u28 28),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2302 45),(R Z6986 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5097 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z6356,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2505 49),Z7275,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1124,(R (R Z5121 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1847,Z6424,Z1847,Z1847⟩,⟨(R u49 Z2526 49),(R Z7354 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u29 Z1266 29),(R Z5286 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2003,(R Z6602 u40 40),Z2003,Z2003⟩,⟨Z2754,(R Z7664 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4166 u14 14) u78 78),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5824 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2223,(R Z6848 u40 40),Z2223,Z2223⟩,⟨Z2889,Z7820,Z2889,Z2889⟩⟩,⟨⟨Z926,Z4531,Z926,Z926⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6116,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2330 45),Z7083,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1149,(R (R Z5141 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1863,Z6468,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z7510,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z307 8),Z3861,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1343,(R Z5465 u103 103),Z1343,Z1343⟩,⟨(R u109 Z2122 109),Z6654,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2779,(R (R Z7708 u28 28) u40 40),Z2779,Z2779⟩⟩,⟨⟨(R Z563 u76 76),Z4198,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),Z5994,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2243,Z6894,Z2243,Z2243⟩,(R u60 Z2959 60)⟩,⟨⟨Z980,(R Z4634 u103 103),Z980,Z980⟩,⟨Z1723,Z6148,Z1723,Z1723⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7146 u40 40),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,(R u128 (R Z3314 u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1194,(R (R Z5163 u14 14) u78 78),Z1194,Z1194⟩,⟨Z1931,(R Z6508 u28 28),Z1931,Z1931⟩,⟨(R u113 Z2605 113),Z7559,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3884,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1380,Z5545,Z1380,Z1380⟩,⟨Z2164,(R Z6740 u40 40),Z2164,Z2164⟩,⟨(R u63 Z2807 63),(R Z7743 u40 40),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z724,Z4342,Z724,Z724⟩,⟨(R u93 Z1528 93),Z6030,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2269,Z6952,Z2269,Z2269⟩,Z2997⟩,⟨⟨(R u84 Z1031 84),(R (R Z5067 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1761,Z6248,Z1761,Z1761⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7233,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨(R u8 Z1217 8),Z5208,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1969,Z6554,Z1969,Z1969⟩,⟨(R u84 Z2670 84),(R Z7633 u28 28),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4144 u14 14) u78 78),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1400,(R Z5680 u103 103),Z1400,Z1400⟩,⟨Z2188,Z6806,Z2188,Z2188⟩,⟨Z2867,Z7789,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4407,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6068,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2313 109),(R Z6993 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5103 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z6368,Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z7290,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R (R Z5108 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1827,Z6388,Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z7318,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3761,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1231,Z5222,Z1231,Z1231⟩,⟨Z1974,(R Z6572 u40 40),Z1974,Z1974⟩,⟨(R u113 Z2713 113),(R Z7639 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z505,(R (R Z4152 u14 14) u78 78),Z505,Z505⟩,⟨Z1406,Z5712,Z1406,Z1406⟩,⟨Z2203,(R Z6821 u40 40),Z2203,Z2203⟩,⟨(R u128 Z2874 128),(R Z7801 u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R Z904 u20 20),Z4462,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1591 93),Z6078,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2318 109),(R Z7012 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨Z1137,(R (R Z5128 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1852,Z6440,Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z7390,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3821,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u93 Z1293 93),Z5422,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6612 u40 40),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2764,Z7671,Z2764,Z2764⟩⟩,⟨⟨Z550,(R (R Z4172 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1474 29),Z5962,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,(R Z6858 u40 40),Z2231,Z2231⟩,⟨(R u113 Z2928 113),Z7835,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4558 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z6126 u28 28),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2337 45),Z7108,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1169,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1169,Z1169⟩,⟨Z1868,Z6478,Z1868,Z1868⟩,⟨(R u49 Z2578 49),Z7532,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,Z3873,Z340,Z340⟩,⟨Z1349,Z5489,Z1349,Z1349⟩,⟨Z2145,Z6680,Z2145,Z2145⟩,⟨Z2784,(R Z7716 u28 28),Z2784,Z2784⟩⟩,⟨⟨(R u12 Z580 12),Z4314,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1497 93),Z6004,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2249 12),(R Z6909 u40 40),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2978⟩,⟨⟨(R u84 Z1019 84),Z4702,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1737,Z6164,Z1737,Z1737⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7165,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1199,Z1199⟩,⟨Z1954,(R Z6524 u28 28),Z1954,Z1954⟩,⟨(R u113 Z2616 113),(R (R Z7580 u28 28) u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R (R Z4124 u14 14) u78 78),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R Z1385 u28 28),Z5577,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,Z6759,Z2176,Z2176⟩,⟨(R Z2835 u127 127),Z7754,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u80 Z758 80),Z4362,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1552 u78 78),Z6046,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6973,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u84 Z1036 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1782,Z6268,Z1782,Z1782⟩,⟨(R u80 Z2474 80),(R Z7243 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,(R (R Z5113 u14 14) u78 78),Z1109,Z1109⟩,⟨Z1834,Z6404,Z1834,Z1834⟩,⟨(R u113 Z2518 113),(R Z7335 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1238 84),Z5240,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1990,Z6582,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R Z7652 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z509 u76 76),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1410,(R Z5764 u103 103),Z1410,Z1410⟩,⟨Z2214,(R Z6834 u28 28),Z2214,Z2214⟩,⟨Z2878,(R Z7806 u40 40),Z2878,Z2878⟩⟩,⟨⟨Z908,Z4496,Z908,Z908⟩,⟨(R (R Z1628 u28 28) u64 64),Z6086,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2322 109),Z7022,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R (R Z5132 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1856,Z6454,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7502,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3829,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1327,Z5437,Z1327,Z1327⟩,⟨(R Z2082 u72 72),(R Z6624 u40 40),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2772,(R Z7690 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z556,(R (R Z4176 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1485 93),Z5980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2236,Z6863,Z2236,Z2236⟩,Z2942⟩,⟨⟨Z962,Z4576,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6134,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2360 109),(R Z7121 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,(R (R Z5153 u14 14) u78 78),Z1177,Z1177⟩,⟨(R u45 Z1873 45),Z6486,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),(R Z7541 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3877,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1355,(R Z5524 u103 103),Z1355,Z1355⟩,⟨Z2154,Z6692,Z2154,Z2154⟩,⟨(R u63 Z2789 63),(R Z7728 u28 28),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4326,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1501 29),Z6012,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u60 Z2254 60),Z6915,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z2990⟩,⟨⟨(R u84 Z1024 84),(R (R Z5060 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1752,(R Z6192 u28 28),Z1752,Z1752⟩,⟨(R u109 Z2412 109),Z7203,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1204 8),(R (R Z5176 u14 14) u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1961,(R Z6538 u40 40),Z1961,Z1961⟩,⟨(R u60 Z2645 60),Z7598,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4135 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5612,Z1390,Z1390⟩,⟨Z2180,Z6770,Z2180,Z2180⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7771 u40 40),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4384,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1556 29),Z6054,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2298 45),Z6979,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u84 Z1040 84),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1799,Z6284,Z1799,Z1799⟩,⟨(R u80 Z2479 80),Z7254,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1117,(R (R Z5118 u14 14) u78 78),Z1117,Z1117⟩,⟨(R Z1844 u40 40),Z6416,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2523 49),(R (R Z7345 u28 28) u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1251 u72 72),Z5272,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z1999 u40 40),Z6592,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2748,(R Z7661 u40 40),Z2748,Z2748⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4162 u14 14) u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u84 Z1441 84),Z5781,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2220,Z6841,Z2220,Z2220⟩,⟨(R u128 Z2883 128),(R Z7815 u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u84 Z923 84),(R Z4522 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6102,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2326 109),(R Z7057 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z5138 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1860,(R Z6462 u40 40),Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z7506,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3858,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1336,(R Z5456 u103 103),Z1336,Z1336⟩,⟨(R u109 Z2115 109),Z6636,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,(R (R Z7705 u28 28) u40 40),Z2776,Z2776⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4184 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5988 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2240,Z6875,Z2240,Z2240⟩,(R u60 Z2950 60)⟩,⟨⟨(R u84 Z970 84),Z4608,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6142,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z7130,Z2382,Z2382⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,(R (R Z5159 u14 14) u78 78),Z1190,Z1190⟩,⟨(R u109 Z1917 109),(R Z6500 u28 28),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2602 113),Z7547,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3881,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1359,Z5530,Z1359,Z1359⟩,⟨Z2160,(R Z6723 u40 40),Z2160,Z2160⟩,⟨(R u63 Z2801 63),Z7735,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4336,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z6020,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2259 60),Z6925,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u84 Z1028 84),(R (R Z5064 u14 14) u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1756,Z6214,Z1756,Z1756⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7230 u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1211 8),(R (R Z5183 u14 14) u78 78),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,⟨(R u84 Z2664 84),Z7616,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4139 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1394,Z5657,Z1394,Z1394⟩,⟨Z2185,Z6794,Z2185,Z2185⟩,⟨Z2847,Z7776,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4398,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6060 u28 28),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2303 45),(R Z6987 u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),(R Z6360 u28 28),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2506 113),Z7278,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R (R Z5122 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1848,Z6430,Z1848,Z1848⟩,⟨(R u49 Z2527 49),(R Z7362 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3810,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1281 93),Z5296,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,(R Z6604 u40 40),Z2067,Z2067⟩,⟨Z2755,(R Z7665 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4167 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5845,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2224,Z6849,Z2224,Z2224⟩,⟨Z2893,Z7821,Z2893,Z2893⟩⟩,⟨⟨Z927,Z4532,Z927,Z927⟩,⟨(R u80 Z1644 80),Z6118,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2331 45),(R Z7087 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3197 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1154,(R (R Z5142 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1864,Z6470,Z1864,Z1864⟩,⟨Z2574,(R (R Z7514 u28 28) u40 40),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z308 8),Z3863,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1345,Z5467,Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z6656,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2780,(R (R Z7709 u28 28) u40 40),Z2780,Z2780⟩⟩,⟨⟨Z564,Z4212,Z564,Z564⟩,⟨(R u93 Z1493 93),Z5996,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2244,Z6901,Z2244,Z2244⟩,(R u60 Z2961 60)⟩,⟨⟨Z988,Z4666,Z988,Z988⟩,⟨Z1733,Z6150,Z1733,Z1733⟩,⟨(R u45 Z2386 45),(R Z7148 u40 40),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1195,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1195,Z1195⟩,⟨Z1943,(R Z6512 u28 28),Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R Z7567 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3885,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R Z1381 u28 28),Z5547,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2166,Z6741,Z2166,Z2166⟩,⟨Z2810,(R Z7744 u40 40),Z2810,Z2810⟩⟩,⟨⟨(R Z747 u16 16),Z4346,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),Z6032,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2270,Z6956,Z2270,Z2270⟩,(R Z2998 u124 124)⟩,⟨⟨(R u84 Z1032 84),(R (R Z5069 u14 14) u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1762,(R Z6252 u28 28),Z1762,Z1762⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z7234,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3368⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3756,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u8 Z1221 8),Z5213,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1970,Z6556,Z1970,Z1970⟩,⟨(R u84 Z2673 84),(R Z7634 u28 28),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4146 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1401,Z5693,Z1401,Z1401⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨(R u128 Z2868 128),(R Z7797 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4408,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R Z6070 u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2314 109),(R Z7001 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5104 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z6370 u40 40),Z1820,Z1820⟩,⟨(R u113 Z2510 113),Z7308,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z5109 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1828,Z6392,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z7323,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3762,Z194,Z194⟩,⟨(R u84 Z1232 84),Z5228,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1975,Z6574,Z1975,Z1975⟩,⟨(R u113 Z2714 113),(R Z7641 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4154 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1407,(R Z5725 u103 103),Z1407,Z1407⟩,⟨Z2209,Z6822,Z2209,Z2209⟩,⟨(R u128 Z2875 128),(R Z7803 u40 40),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4472,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1593 93),Z6080,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2319 109),(R Z7013 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,(R (R Z5129 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1853,Z6444,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z7489,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z283,Z3823,Z283,Z283⟩,⟨(R u93 Z1299 93),(R Z5423 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6614 u40 40),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2768,Z7679,Z2768,Z2768⟩⟩,⟨⟨Z551,(R (R Z4173 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1475 29),Z5968,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2232,(R Z6859 u40 40),Z2232,Z2232⟩,⟨(R u113 Z2933 113),Z7844,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z958 u20 20),Z4566,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z6128 u28 28),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u109 Z2356 109),(R Z7110 u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1172,(R (R Z5150 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1869,Z6480,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7537,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z343,Z3874,Z343,Z343⟩,⟨Z1350,Z5509,Z1350,Z1350⟩,⟨Z2150,Z6681,Z2150,Z2150⟩,⟨Z2785,(R Z7720 u28 28),Z2785,Z2785⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4316,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1498 93),Z6006,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u60 Z2250 60),Z6910,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z2979⟩,⟨⟨(R u84 Z1020 84),Z4704,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1749,Z6184,Z1749,Z1749⟩,⟨(R u45 Z2397 45),Z7176,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,(R (R Z5172 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1956,(R Z6528 u28 28),Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z7586 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,(R (R Z4130 u14 14) u78 78),Z406,Z406⟩,⟨Z1386,Z5579,Z1386,Z1386⟩,⟨Z2177,Z6766,Z2177,Z2177⟩,⟨(R Z2836 u103 103),Z7761,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z759 80),Z4364,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6974 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u84 Z1037 84),(R (R Z5091 u14 14) u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1783,Z6272,Z1783,Z1783⟩,⟨(R u80 Z2476 80),(R Z7244 u28 28),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1111,(R (R Z5115 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1838,(R Z6408 u28 28),Z1838,Z1838⟩,⟨(R u113 Z2519 113),Z7336,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1240 84),Z5245,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1994,Z6584,Z1994,Z1994⟩,⟨Z2731,Z7653,Z2731,Z2731⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z4159 u14 14) u78 78) u103 103),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1411,Z5769,Z1411,Z1411⟩,⟨Z2217,(R Z6837 u28 28),Z2217,Z2217⟩,⟨(R u128 Z2880 128),(R Z7808 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4499,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6088,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2323 109),Z7029,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1143,(R (R Z5133 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1857,Z6456,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z7503,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3830,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1330 u28 28),Z5444,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2083,Z6630,Z2083,Z2083⟩,⟨Z2773,(R (R Z7697 u28 28) u40 40),Z2773,Z2773⟩⟩,⟨⟨Z557,(R (R Z4181 u14 14) u78 78),Z557,Z557⟩,⟨(R u93 Z1486 93),Z5982,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2237,Z6864,Z2237,Z2237⟩,Z2946⟩,⟨⟨(R u84 Z967 84),Z4582,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6136,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2361 109),(R Z7124 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z1184,(R (R Z5155 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u45 Z1879 45),Z6488,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),(R Z7542 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3878,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1356,Z5525,Z1356,Z1356⟩,⟨Z2156,Z6696,Z2156,Z2156⟩,⟨(R u63 Z2792 63),(R Z7730 u28 28),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z618,Z4330,Z618,Z618⟩,⟨(R u29 Z1502 29),Z6014,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u12 Z2255 12),Z6920,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z2991⟩,⟨⟨(R u84 Z1025 84),(R (R Z5061 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1753,Z6194,Z1753,Z1753⟩,⟨(R u109 Z2421 109),(R Z7207 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1205,(R (R Z5178 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1962,(R Z6540 u40 40),Z1962,Z1962⟩,⟨(R Z2651 u20 20),(R Z7605 u40 40),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4136 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5633,Z1391,Z1391⟩,⟨Z2182,(R Z6771 u40 40),Z2182,Z2182⟩,⟨Z2840,(R Z7772 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4386,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6056,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2299 45),Z6980,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u84 Z1041 84),(R (R Z5095 u14 14) u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1800,Z6288,Z1800,Z1800⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z7265 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1119,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1119,Z1119⟩,⟨Z1845,(R Z6418 u40 40),Z1845,Z1845⟩,⟨(R u49 Z2524 49),(R Z7346 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5281,Z1254,Z1254⟩,⟨(R Z2001 u40 40),Z6596,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2749,(R Z7662 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4163 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u84 Z1444 84),(R Z5794 u103 103),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2221,Z6842,Z2221,Z2221⟩,⟨(R u128 Z2884 128),Z7818,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u84 Z924 84),(R Z4524 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1638 80),Z6106,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2328 109),(R Z7060 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z5139 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1861,(R Z6464 u40 40),Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z7507,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z6640,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2777,(R (R Z7706 u28 28) u40 40),Z2777,Z2777⟩⟩,⟨⟨(R Z561 u76 76),Z4194,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z5990,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2241,Z6876,Z2241,Z2241⟩,(R u60 Z2957 60)⟩,⟨⟨(R u84 Z971 84),Z4616,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6144,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),(R Z7137 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,(R (R Z5160 u14 14) u78 78),Z1191,Z1191⟩,⟨(R Z1920 u103 103),(R (R Z6502 u28 28) u40 40),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z7550,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3882,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1360,Z5535,Z1360,Z1360⟩,⟨Z2161,Z6724,Z2161,Z2161⟩,⟨(R u63 Z2802 63),(R Z7741 u40 40),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4338 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z6022,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6947,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1759,Z6228,Z1759,Z1759⟩,⟨(R (R Z2458 u16 16) u64 64),Z7231,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1215 8),(R (R Z5185 u14 14) u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1967,Z6550,Z1967,Z1967⟩,⟨Z2666,Z7618,Z2666,Z2666⟩⟩,⟨⟨Z455,(R (R Z4142 u14 14) u78 78),Z455,Z455⟩,⟨Z1395,Z5666,Z1395,Z1395⟩,⟨Z2186,(R Z6798 u40 40),Z2186,Z2186⟩,⟨Z2853,Z7778,Z2853,Z2853⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4404,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z6062,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2305 45),(R Z6989 u28 28),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5100 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z6362,Z1815,Z1815⟩,⟨(R u113 Z2507 113),Z7280,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1128,(R (R Z5123 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1849,Z6432,Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z7370 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3813,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1286 93),Z5308,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,(R Z6606 u40 40),Z2068,Z2068⟩,⟨Z2756,Z7667,Z2756,Z2756⟩⟩,⟨⟨Z528,(R (R Z4169 u14 14) u78 78),Z528,Z528⟩,⟨(R u29 Z1469 29),(R Z5910 u28 28),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2225,Z6850,Z2225,Z2225⟩,⟨(R u49 Z2895 49),Z7823,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z929,Z4538,Z929,Z929⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6120,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2332 45),Z7088,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1155,(R (R Z5144 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1865,Z6472,Z1865,Z1865⟩,⟨Z2575,(R Z7520 u28 28),Z2575,Z2575⟩⟩,⟨⟨(R u8 Z309 8),Z3864,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1346,Z5474,Z1346,Z1346⟩,⟨Z2133,Z6674,Z2133,Z2133⟩,⟨Z2781,(R (R Z7710 u28 28) u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z567 12),Z4214,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1494 93),(R Z5998 u40 40),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2245 60),Z6905,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u84 Z1016 84),Z4686,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1734,Z6154,Z1734,Z1734⟩,⟨(R u45 Z2393 45),(R Z7149 u40 40),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1196,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1196,Z1196⟩,⟨(R Z1948 u40 40),(R Z6514 u28 28),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2613 113),Z7569,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3886,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1382 u28 28),(R Z5559 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2170,Z6752,Z2170,Z2170⟩,⟨Z2817,(R Z7745 u40 40),Z2817,Z2817⟩⟩,⟨⟨(R Z748 u16 16),Z4350,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z6034,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2273,Z6957,Z2273,Z2273⟩,Z2999⟩,⟨⟨(R u84 Z1033 84),(R (R Z5071 u14 14) u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1763,Z6254,Z1763,Z1763⟩,⟨(R u80 Z2468 80),Z7236,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3375⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3758,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z1223 u20 20),Z5216,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1971,Z6560,Z1971,Z1971⟩,⟨(R Z2675 u124 124),(R (R Z7635 u28 28) u40 40),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4147 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1402,Z5698,Z1402,Z1402⟩,⟨Z2197,(R Z6810 u40 40),Z2197,Z2197⟩,⟨Z2869,(R Z7798 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4414,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R Z6072 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2315 109),(R Z7009 u40 40),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5105 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1821,(R Z6372 u40 40),Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z7311,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32328 ok32328)
