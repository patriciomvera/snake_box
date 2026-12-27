import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s20344 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918828887084204048) (lf 57349) (lf 57349)) (node (lf 9224227824150015983770) (lf 8265105227498765598796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 882783598196326414) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1155085) (lf 7379481342685233922078) (lf 1155085) (lf 1155085)) (node (lf 98531217821732469624815622) (lf 747687708499165220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 1153012775078117412) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 12819095695) (lf 1008923970718318632) (lf 12819095695) (lf 12819095695)) (node (lf 14027423944) (lf 1130534361642156102) (lf 14027423944) (lf 14027423944)) (node (lf 69826975031351) (lf 135251742343256) (lf 69826975031351) (lf 69826975031351)) (lf 94568939094056)) (node (node (lf 130304007577741) (lf 1135017065582231604) (lf 130304007577741) (lf 130304007577741)) (node (lf 1827027) (lf 1062940778772611080) (lf 1827027) (lf 1827027)) (lf 3285391) (lf 123158389325888))) (node (node (node (lf 1597587) (lf 138546787024912) (lf 1597587) (lf 1597587)) (node (lf 4362592303) (lf 137999849668616) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 114360215437332) (lf 7315693605) (lf 7315693605)) (lf 3342663)) (node (node (lf 1171471) (lf 918821190502973470) (lf 1171471) (lf 1171471)) (node (lf 57730333745221) (lf 96768164585510) (lf 57730333745221) (lf 57730333745221)) (node (lf 1135037413930401964) (lf 1071971071530221604) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 116559171977283)) (node (node (lf 88255274378863047984037892) (lf 1008900880973955116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933972254741) (lf 138004547862616) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023657) (lf 1062957271447437380) (lf 2023657) (lf 2023657)) (lf 918828892922937388)) (node (node (lf 97318524477583) (lf 116553870213174) (lf 97318524477583) (lf 97318524477583)) (node (lf 8389369941) (lf 108857557303304) (lf 8389369941) (lf 8389369941)) (lf 3162383) (lf 954875284275494988))) (node (node (node (lf 1105927) (lf 954873077803057168) (lf 1105927) (lf 1105927)) (node (lf 21475369022) (lf 85221546557452) (lf 21475369022) (lf 21475369022)) (node (lf 7986815079) (lf 96768163627030) (lf 7986815079) (lf 7986815079)) (lf 3211609)) (node (node (lf 95668115988614) (lf 9298113863140357341214) (lf 95668115988614) (lf 95668115988614)) (node (lf 1053954476615417994) (lf 138001998282822) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 1044931881714122790) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 109964249595920)) (node (node (lf 95668720124038) (lf 954858784151732270) (lf 95668720124038) (lf 95668720124038)) (node (lf 48934106488855) (lf 1130537662861443182) (lf 48934106488855) (lf 48934106488855)) (node (lf 141304224719085) (lf 140750776631366) (lf 141304224719085) (lf 141304224719085)) (lf 109964249595956)) (node (node (lf 16308920467) (lf 1008916274136809536) (lf 16308920467) (lf 16308920467)) (node (lf 778327) (lf 1108015258624950280) (lf 778327) (lf 778327)) (lf 3359007) (lf 1144031966183538774))) (node (node (node (lf 40134925950981) (lf 1144037459110920208) (lf 40134925950981) (lf 40134925950981)) (node (lf 125907840344261) (lf 140747891392526) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781927) (lf 140750642249750) (lf 16577781927) (lf 16577781927)) (lf 3228003)) (node (node (lf 30238650327047) (lf 139646432886824) (lf 30238650327047) (lf 30238650327047)) (node (lf 8117504253868195217548) (lf 114362363895876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 1153056755678101542) (lf 2007157) (lf 2007157)) (lf 89620801290270)) (node (node (lf 90068884478223274941366282) (lf 9371900848231422787630) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53332287332425) (lf 108856348950536) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445881521099734106334) (lf 1062977062656868440) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 123156241842230)) (node (node (lf 516139) (lf 1144037459110920256) (lf 516139) (lf 516139)) (node (lf 193520556802136) (lf 1062926485121859596) (lf 193520556802136) (lf 193520556802136)) (lf 3457321) (lf 963857187447488528)))) (node (node (node (node (lf 1106053) (lf 1144008871808172048) (lf 1106053) (lf 1106053)) (node (lf 532541) (lf 9372081008709192351820) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 1071971070053826574) (lf 1990891) (lf 1990891)) (lf 3473729)) (node (node (lf 3020038157) (lf 9297942726354516951070) (lf 3020038157) (lf 3020038157)) (node (lf 1035945575462789314) (lf 882795697320525860) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389500973) (lf 96768029818916) (lf 8389500973) (lf 8389500973)) (lf 3416479)) (node (node (lf 1835166) (lf 94562295382060) (lf 1835166) (lf 1835166)) (node (lf 1728595) (lf 13959913560) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 1108015262517346412) (lf 16577880279) (lf 16577880279)) (lf 112161125400616)) (node (node (lf 8707655931444491223180) (lf 1135019264605519924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728715) (lf 108863462883336) (lf 1728715) (lf 1728715)) (lf 3350935) (lf 139646432993344))) (node (node (node (lf 1409359877) (lf 112155286749200) (lf 1409359877) (lf 1409359877)) (node (lf 4228309023) (lf 138001997414408) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 129749620555796) (lf 15906709733) (lf 15906709733)) (lf 3490125)) (node (node (lf 3154255887) (lf 1144001175226941470) (lf 3154255887) (lf 3154255887)) (node (lf 114912455614661) (lf 138002669289510) (lf 114912455614661) (lf 114912455614661)) (node (lf 909415) (lf 1044925280483475492) (lf 909415) (lf 909415)) (lf 13086556176)) (node (node (lf 125355869642914) (lf 9298059827641410191404) (lf 125355869642914) (lf 125355869642914)) (node (lf 102762974726248130400632852) (lf 17181925464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753999134952) (lf 8707908145663846449220) (lf 140753999134952) (lf 140753999134952)) (lf 1144008874291871788)) (node (node (lf 131403384938639) (lf 139646432968758) (lf 131403384938639) (lf 131403384938639)) (node (lf 1024093) (lf 127557308317704) (lf 1024093) (lf 1024093)) (lf 3490065) (lf 1135019269370642508))) (node (node (node (lf 4764803079) (lf 954875276826345488) (lf 4764803079) (lf 4764803079)) (node (lf 581699) (lf 138002669076492) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1044926379994693654) (lf 7449927719) (lf 7449927719)) (lf 3391835)) (node (node (lf 149534722342920) (lf 9371909846634584522782) (lf 149534722342920) (lf 149534722342920)) (node (lf 12249124504285601153092) (lf 127555161251944) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1144045712696983726) (lf 8707745999584586399782) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117653515821072)) (node (node (lf 1035923583015338118) (lf 1008901980485500974) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 103367511432038939215151174) (lf 140753864188020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345131196) (lf 1153052359779008582) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 117658683621428)) (node (node (lf 64324987297813) (lf 963882476215304256) (lf 64324987297813) (lf 64324987297813)) (node (lf 778271) (lf 140753998102536) (lf 778271) (lf 778271)) (lf 3490079) (lf 1144037461594194016))) (node (node (node (lf 79791760605864921497911300) (lf 86865713889310) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125908377247941) (lf 16846028820) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 129749620555798) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3211625)) (node (node (lf 10256777044238822162438) (lf 123151745286184) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8707854109071898083468) (lf 1130533261996294212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 1044943977013116998) (lf 68727329169461) (lf 68727329169461)) (lf 86865915412510)) (node (node (lf 15772016811) (lf 4295409716) (lf 15772016811) (lf 15772016811)) (node (lf 1549291054346960968) (lf 135247849242632) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 9408965512754617893054) (lf 140753461166168) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 109955995140131)) (node (node (lf 1548467) (lf 9371864833728054919240) (lf 1548467) (lf 1548467)) (node (lf 15101305041) (lf 9076861010750892507148) (lf 15101305041) (lf 15101305041)) (lf 3391789) (lf 95660598951952)))) (node (node (node (node (lf 1597573) (lf 963865983540641808) (lf 1597573) (lf 1597573)) (node (lf 8389107765) (lf 9371954912317672259668) (lf 8389107765) (lf 8389107765)) (node (lf 1990819) (lf 140747018534926) (lf 1990819) (lf 1990819)) (lf 3178821)) (node (node (lf 81000834017446539126980612) (lf 963857187447668766) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035945575395639430) (lf 1044925283906158628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307900154029) (lf 936856485638996004) (lf 130307900154029) (lf 130307900154029)) (lf 3383707)) (node (node (lf 352291) (lf 1135001672419278892) (lf 352291) (lf 352291)) (node (lf 14295916691) (lf 129756331991148) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 891820484265033796) (lf 140204310421719) (lf 140204310421719)) (lf 123156241842216)) (node (node (lf 1433647) (lf 1144030862041055284) (lf 1433647) (lf 1433647)) (node (lf 1663131) (lf 17181310984) (lf 1663131) (lf 1663131)) (lf 3547567) (lf 954873085252239432))) (node (node (node (lf 2483134469) (lf 139646432886800) (lf 2483134469) (lf 2483134469)) (node (lf 8523341855) (lf 127553751547912) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 1108015258624950292) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 3154370575) (lf 8265042151815214858270) (lf 3154370575) (lf 3154370575)) (node (lf 114362699792580) (lf 1071947981182058534) (lf 114362699792580) (lf 114362699792580)) (node (lf 909359) (lf 8707908128071660404772) (lf 909359) (lf 909359)) (lf 10939170832)) (node (node (lf 30239724216359) (lf 9371864818334892130348) (lf 30239724216359) (lf 30239724216359)) (node (lf 1098999269653364932) (lf 1108013062084804712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072827) (lf 1153055658179723332) (lf 2072827) (lf 2072827)) (lf 1008901980485607470)) (node (node (lf 8781505959783715618958) (lf 1008922871206674486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804045) (lf 17181573128) (lf 14832804045) (lf 14832804045)) (lf 3277079) (lf 1008922875703066708))) (node (node (node (lf 4764917767) (lf 963886874261880848) (lf 4764917767) (lf 4764917767)) (node (lf 1630403) (lf 1071941932861472780) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 140748628738070) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 115460667555987) (lf 3624304680) (lf 115460667555987) (lf 115460667555987)) (node (lf 130305886871749) (lf 130853696135278) (lf 130305886871749) (lf 130305886871749)) (node (lf 24696946792) (lf 1044926379995103270) (lf 24696946792) (lf 24696946792)) (lf 123151745310736)) (node (node (lf 57727112224777) (lf 963865983540789294) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804653068487) (lf 114358604627976) (lf 135804653068487) (lf 135804653068487)) (node (lf 2089087) (lf 135253889826904) (lf 2089087) (lf 2089087)) (lf 123151745310772)) (node (node (lf 65425170161703) (lf 963886874261880896) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321375) (lf 792724803277864972) (lf 15101321375) (lf 15101321375)) (lf 3260709) (lf 86864103194640))) (node (node (node (lf 1138699) (lf 1008893184392364062) (lf 1138699) (lf 1138699)) (node (lf 8412634141899923931268) (lf 17181925396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 1108015258624950294) (lf 7449976939) (lf 7449976939)) (lf 3375473)) (node (node (lf 156134677839884) (lf 963880277192015912) (lf 156134677839884) (lf 156134677839884)) (node (lf 7449665551) (lf 140754334285892) (lf 7449665551) (lf 7449665551)) (node (lf 139104664576213) (lf 127557308907624) (lf 139104664576213) (lf 139104664576213)) (lf 918841536971112478)) (node (node (lf 59926403915789) (lf 112155286831156) (lf 59926403915789) (lf 59926403915789)) (node (lf 778315) (lf 90165859352584) (lf 778315) (lf 778315)) (node (lf 17249050849) (lf 9076861061328427384936) (lf 17249050849) (lf 17249050849)) (lf 112161125400640)) (node (node (lf 1564851) (lf 9371900862525073948744) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 114358738927630) (lf 827459) (lf 827459)) (lf 3522863) (lf 112155286634512)))) (node (node (node (node (lf 1597575) (lf 112155286732816) (lf 1597575) (lf 1597575)) (node (lf 16980091053) (lf 137998238859272) (lf 16980091053) (lf 16980091053)) (node (lf 7047258181) (lf 1153051256509267982) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 112159649513604) (lf 954849988058726430) (lf 112159649513604) (lf 112159649513604)) (node (lf 40136939708425) (lf 1107975678689460260) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 9076689887159191650340) (lf 139104127393965) (lf 139104127393965)) (lf 3506559)) (node (node (lf 1400995) (lf 900814488306450476) (lf 1400995) (lf 1400995)) (node (lf 1744981) (lf 138005085552756) (lf 1744981) (lf 1744981)) (node (lf 16577896681) (lf 1044949475913433156) (lf 16577896681) (lf 16577896681)) (lf 139648916504616)) (node (node (lf 11142328850567594852366) (lf 1144037459110920244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510321741) (lf 1044942872669356040) (lf 6510321741) (lf 6510321741)) (lf 3260681) (lf 1135017065582231619))) (node (node (node (lf 4630814725) (lf 117653516058640) (lf 4630814725) (lf 4630814725)) (node (lf 175926223028284) (lf 138005084798984) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 90165859352598) (lf 16443547813) (lf 16443547813)) (lf 3539285)) (node (node (lf 783713206178758790) (lf 7896125284738862252062) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1663051) (lf 140754334040102) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1153051257985663012) (lf 8523735087) (lf 8523735087)) (lf 4295254032)) (node (node (lf 56628003266567) (lf 9371954890327439704108) (lf 56628003266567) (lf 56628003266567)) (node (lf 1098999269653364932) (lf 1130537662727225452) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2072701) (lf 1071971073811923014) (lf 2072701) (lf 2072701)) (lf 4295393315)) (node (node (lf 1450158) (lf 1144037459110920246) (lf 1450158) (lf 1450158)) (node (lf 6510338135) (lf 1062977062656868360) (lf 6510338135) (lf 6510338135)) (lf 3440925) (lf 1135023667417153620))) (node (node (node (lf 13356032135) (lf 1008923970718318608) (lf 13356032135) (lf 13356032135)) (node (lf 97926090784102505085681668) (lf 138002669092878) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 135251742343190) (lf 16577847527) (lf 16577847527)) (lf 3514795)) (node (node (lf 5704687637) (lf 138546787024936) (lf 5704687637) (lf 5704687637)) (node (lf 130306155323533) (lf 138005219508342) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880275) (lf 9076843010646034153510) (lf 16577880275) (lf 16577880275)) (lf 139648916504592)) (node (node (lf 1400875) (lf 7822320302841473335342) (lf 1400875) (lf 1400875)) (node (lf 135254360342726) (lf 129749619998728) (lf 135254360342726) (lf 135254360342726)) (node (lf 115457101795695841518534718) (lf 1108015264664830060) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 10939269174)) (node (node (lf 11437512784544503578646) (lf 1008923970718318656) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843297) (lf 1044949472155336716) (lf 1843297) (lf 1843297)) (lf 3211559) (lf 86865713807376))) (node (node (node (lf 11476770955) (lf 7379472335485979164702) (lf 11476770955) (lf 11476770955)) (node (lf 5839069255) (lf 127553751547926) (lf 5839069255) (lf 5839069255)) (node (lf 15906726059) (lf 936839992964333604) (lf 15906726059) (lf 15906726059)) (lf 3342709)) (node (node (lf 1302559) (lf 1144026463994478632) (lf 1302559) (lf 1302559)) (node (lf 1504262754990112782) (lf 1044943975603830854) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 139104664461525) (lf 135253890302070) (lf 139104664461525) (lf 139104664461525)) (lf 1134996726899245086)) (node (node (lf 97318390243469) (lf 138546787123252) (lf 97318390243469) (lf 97318390243469)) (node (lf 1810643) (lf 96768163627016) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 9076897092324469669996) (lf 3195139) (lf 3195139)) (lf 117653516058659)) (node (node (lf 2056371) (lf 9372081006510169096264) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 1153011674090078222) (lf 1925349) (lf 1925349)) (lf 3424567) (lf 94561490010128))))) (node (node (node (node (node (lf 286727) (lf 954857684640038928) (lf 286727) (lf 286727)) (node (lf 1548349) (lf 9371909871923351961676) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1153029266276384782) (lf 1990887) (lf 1990887)) (lf 3375425)) (node (node (lf 1140957195) (lf 7527055295275178770462) (lf 1140957195) (lf 1140957195)) (node (lf 127008023060679) (lf 1130494776941264932) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389501035) (lf 882802294994272292) (lf 8389501035) (lf 8389501035)) (lf 3219847)) (node (node (lf 14966579343) (lf 1135030259721961512) (lf 14966579343) (lf 14966579343)) (node (lf 15034097868) (lf 1130537660177088582) (lf 15034097868) (lf 15034097868)) (node (lf 65427854778423) (lf 17181311064) (lf 65427854778423) (lf 65427854778423)) (lf 95668450738216)) (node (node (lf 130303739076749) (lf 1144024264971190324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1827019) (lf 1107976775717404680) (lf 1827019) (lf 1827019)) (lf 3293443) (lf 138549404860480))) (node (node (node (lf 7158066364012550996100) (lf 139646432870416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362592287) (lf 11812429832) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 13960085524) (lf 7852564549) (lf 7852564549)) (lf 3375437)) (node (node (lf 1140973575) (lf 954849988058808350) (lf 1140973575) (lf 1140973575)) (node (lf 48933166948361) (lf 138000521805862) (lf 48933166948361) (lf 48933166948361)) (node (lf 9298226494919463764140) (lf 1098992669294493732) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 89620801110032)) (node (node (lf 88255274414891845003001860) (lf 1144008871808335916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 64327403610133) (lf 130852286480472) (lf 64327403610133) (lf 64327403610133)) (node (lf 2105589) (lf 1071964470836396100) (lf 2105589) (lf 2105589)) (lf 918841537910636588)) (node (node (lf 131403519221927) (lf 117653516058678) (lf 131403519221927) (lf 131403519221927)) (node (lf 761941) (lf 1044943972181000200) (lf 761941) (lf 761941)) (lf 3375377) (lf 963882483530252364))) (node (node (node (lf 1006706695) (lf 1008916274136809488) (lf 1006706695) (lf 1006706695)) (node (lf 21475369020) (lf 738675560435449868) (lf 21475369020) (lf 21475369020)) (node (lf 7047274567) (lf 882796790993436694) (lf 7047274567) (lf 7047274567)) (lf 3277145)) (node (node (lf 783713206178758790) (lf 9371900839435329765406) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1679437) (lf 13960085659) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 1098975077242667046) (lf 131407344877742) (lf 131407344877742)) (lf 112163272884240)) (node (node (lf 126455515504802) (lf 1135002771930906670) (lf 126455515504802) (lf 126455515504802)) (node (lf 65426915254295) (lf 1108016360619688046) (lf 65426915254295) (lf 65426915254295)) (node (lf 141304224719037) (lf 1153049061244076102) (lf 141304224719037) (lf 141304224719037)) (lf 112161125400628)) (node (node (lf 133052920774802) (lf 1135017065582231616) (lf 133052920774802) (lf 133052920774802)) (node (lf 8523604055) (lf 140753326931976) (lf 8523604055) (lf 8523604055)) (lf 3408159) (lf 1135030262339436640))) (node (node (node (lf 40134926016521) (lf 1144052852273938448) (lf 40134926016521) (lf 40134926016521)) (node (lf 112713432342661) (lf 90170355646484) (lf 112713432342661) (lf 112713432342661)) (node (lf 15503777959) (lf 140750776483862) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 47832447049751) (lf 112155286831144) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707800064226900869260) (lf 138002669535300) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329415253) (lf 107763951403076) (lf 68727329415253) (lf 68727329415253)) (lf 89620801306654)) (node (node (lf 11745468587) (lf 9371909855430677545006) (lf 11745468587) (lf 11745468587)) (node (lf 1549291054346977364) (lf 13958823944) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445881521099734106302) (lf 140753058463832) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 123151745310774)) (node (node (lf 1007679) (lf 1144052852273938496) (lf 1007679) (lf 1007679)) (node (lf 141302345490641) (lf 140746884317196) (lf 141302345490641) (lf 141302345490641)) (lf 3162411) (lf 1134993975837704208)))) (node (node (node (node (lf 1138821) (lf 95661001654288) (lf 1138821) (lf 1138821)) (node (lf 8389140541) (lf 8265105231896812109908) (lf 8389140541) (lf 8389140541)) (node (lf 1925315) (lf 1107999867072856078) (lf 1925315) (lf 1925315)) (lf 3506497)) (node (node (lf 5167521805) (lf 9371729702649489375262) (lf 5167521805) (lf 5167521805)) (node (lf 963880284776317062) (lf 891802896575283236) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315497005) (lf 1044931881579905060) (lf 7315497005) (lf 7315497005)) (lf 3441021)) (node (node (lf 1335331) (lf 900814488306352172) (lf 1335331) (lf 1335331)) (node (lf 5839167571) (lf 16846028888) (lf 5839167571) (lf 5839167571)) (node (lf 17114783975) (lf 140753461706862) (lf 17114783975) (lf 17114783975)) (lf 112163272884264)) (node (node (lf 8707709976289488486540) (lf 1144026463994478644) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2056403) (lf 13960085512) (lf 2056403) (lf 2056403)) (lf 3449251) (lf 139651063988288))) (node (node (node (lf 2483101701) (lf 116553870131216) (lf 2483101701) (lf 2483101701)) (node (lf 8523341879) (lf 13959913480) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 17180590100) (lf 16443580645) (lf 16443580645)) (lf 3539277)) (node (node (lf 2080497675) (lf 7527172388865490616350) (lf 2080497675) (lf 2080497675)) (node (lf 128106595147973) (lf 1044926383417786406) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927727) (lf 1062939679261392932) (lf 7449927727) (lf 7449927727)) (lf 94568939094032)) (node (node (lf 1026915284114751620) (lf 9371846803936382615596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726246480931749908) (lf 1130533264412213352) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056315) (lf 1153049061109858372) (lf 2056315) (lf 2056315)) (lf 95668450885678)) (node (node (lf 7010555477762724118670) (lf 963880277192015926) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101305045) (lf 129756331606024) (lf 15101305045) (lf 15101305045)) (lf 3522833) (lf 1144026466477916236))) (node (node (node (lf 1543626759) (lf 1008918473160097808) (lf 1543626759) (lf 1543626759)) (node (lf 614467) (lf 85221547114508) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 1062940778772611094) (lf 7986798663) (lf 7986798663)) (lf 3473755)) (node (node (lf 149534722326536) (lf 918828887084204072) (lf 149534722326536) (lf 149534722326536)) (node (lf 12249052438445024641036) (lf 138004279984232) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7449976937) (lf 1153029267886997542) (lf 7449976937) (lf 7449976937)) (lf 117658683621392)) (node (node (lf 22542605918217) (lf 900815587818078254) (lf 22542605918217) (lf 22542605918217)) (node (lf 103366625961301253300994070) (lf 140754334679156) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9445872513900345000124) (lf 1153056757825585222) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 117660831105076)) (node (node (lf 11363716799950764785700) (lf 1008918473160097856) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8523603999) (lf 792723703766220812) (lf 8523603999) (lf 8523603999)) (lf 3522847) (lf 1144037459110920259))) (node (node (node (lf 9740205152082650513412) (lf 918821190502776862) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 117111747289221) (lf 138004279394324) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 17180590102) (lf 15638257865) (lf 15638257865)) (lf 3309929)) (node (node (lf 1302683) (lf 138546787123240) (lf 1302683) (lf 1302683)) (node (lf 7449698375) (lf 1130534361507938372) (lf 7449698375) (lf 7449698375)) (node (lf 13724904574675183108148) (lf 1107994371796418630) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 900809546275553310)) (node (node (lf 8633859947400709554314) (lf 123151745204276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778333) (lf 17180049416) (lf 778333) (lf 778333)) (node (lf 17249067261) (lf 140753863868504) (lf 17249067261) (lf 17249067261)) (lf 109962102112320)) (node (node (lf 1548459) (lf 7896161336625625464904) (lf 1548459) (lf 1548459)) (node (lf 17248821469) (lf 1153051256375050252) (lf 17248821469) (lf 17248821469)) (lf 3457325) (lf 3489988624)))) (node (node (node (node (lf 1138823) (lf 1144009971319816208) (lf 1138823) (lf 1138823)) (node (lf 499757) (lf 9298167937122211463254) (lf 499757) (lf 499757)) (node (lf 8929278100447367282850) (lf 8707908115977032499214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195205)) (node (node (lf 112711552835723) (lf 1144001175226843166) (lf 112711552835723) (lf 112711552835723)) (node (lf 1646665) (lf 1130531060825522212) (lf 1646665) (lf 1646665)) (node (lf 139104127590605) (lf 8707745998485074772004) (lf 139104127590605) (lf 139104127590605)) (lf 3408255)) (node (node (lf 417827) (lf 1144008871808237612) (lf 417827) (lf 417827)) (node (lf 16309215443) (lf 138004548681836) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323415) (lf 8560181070686570725444) (lf 140204310323415) (lf 140204310323415)) (lf 123151745310760)) (node (node (lf 61026049810471) (lf 1008923970718318644) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956932425629850) (lf 891820483057057800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3383707) (lf 963880282359513160))) (node (node (node (lf 4630618117) (lf 109955995140112) (lf 4630618117) (lf 4630618117)) (node (lf 12819226783) (lf 138004279394312) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 747687700647411734) (lf 15906676933) (lf 15906676933)) (lf 3490127)) (node (node (lf 81604190059559036492267526) (lf 9298059819944828796958) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 127556839325892) (lf 1130537658029604902) (lf 127556839325892) (lf 127556839325892)) (node (lf 8523735147) (lf 9076843009546522525732) (lf 8523735147) (lf 8523735147)) (lf 13086654480)) (node (node (lf 30239321546759) (lf 9371900847131911159852) (lf 30239321546759) (lf 30239321546759)) (node (lf 120960574963908) (lf 140753058881640) (lf 120960574963908) (lf 120960574963908)) (node (lf 2089211) (lf 1153056757691367492) (lf 2089211) (lf 2089211)) (lf 1135002774548742190)) (node (node (lf 8781505959233624260750) (lf 1144030862041055286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16980353237) (lf 127550328864776) (lf 16980353237) (lf 16980353237)) (lf 3326231) (lf 1008922871206674499))) (node (node (node (lf 4765048839) (lf 1008922871206674448) (lf 4765048839) (lf 4765048839)) (node (lf 1663171) (lf 140747891376140) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 108863462883350) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 3556941843) (lf 4295393320) (lf 3556941843) (lf 3556941843)) (node (lf 112713566560397) (lf 138004682637422) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 1062940778773020710) (lf 7986913395) (lf 7986913395)) (lf 123158389325840)) (node (node (lf 1333088032240467976) (lf 1008901980485582894) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1108007568553951430) (lf 140746883694600) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 14093884496544902529118) (lf 17181573208) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 123158389325876)) (node (node (lf 65424633159703) (lf 1008922871206674496) (lf 65424633159703) (lf 65424633159703)) (node (lf 17114587351) (lf 114361021595660) (lf 17114587351) (lf 17114587351)) (lf 3309861) (lf 774706000279355408))) (node (node (node (lf 1006739467) (lf 1134993975837786142) (lf 1006739467) (lf 1006739467)) (node (lf 8412670170696942895236) (lf 90170355646486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742763) (lf 140753863868438) (lf 7315742763) (lf 7315742763)) (lf 3457393)) (node (node (lf 156136825323532) (lf 1144024264971190312) (lf 156136825323532) (lf 156136825323532)) (node (lf 1504262754990112838) (lf 114362498113606) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 16980549861) (lf 129756332163180) (lf 16980549861) (lf 16980549861)) (lf 954852741804097566)) (node (node (lf 11068316684945203691532) (lf 116553870213172) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 680011) (lf 1062939679260966920) (lf 680011) (lf 680011)) (node (lf 141304291885280) (lf 1153055660595642472) (lf 141304291885280) (lf 141304291885280)) (lf 116553870213155)) (node (node (lf 1564843) (lf 9371909869724328706120) (lf 1564843) (lf 1564843)) (node (lf 843811) (lf 78071231332366) (lf 843811) (lf 843811)) (lf 3391797) (lf 116553870016528)))) (node (node (node (node (lf 1204363) (lf 116553870114832) (lf 1204363) (lf 1204363)) (node (lf 16912982188) (lf 90170355646472) (lf 16912982188) (lf 16912982188)) (node (lf 7047258149) (lf 1153052356020912142) (lf 7047258149) (lf 7047258149)) (lf 3162439)) (node (node (lf 918828891447050372) (lf 963857187447685150) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 57730333745223) (lf 1130538757407031332) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930598604) (lf 114360215863332) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 89620801413150)) (node (node (lf 1466531) (lf 918828887084367916) (lf 1466531) (lf 1466531)) (node (lf 46734814781461) (lf 138005219770486) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023669) (lf 1062963874422947908) (lf 2023669) (lf 2023669)) (lf 94568939159596)) (node (node (lf 11142328850567594819598) (lf 1144052852273938484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389402717) (lf 1062957271447273480) (lf 8389402717) (lf 8389402717)) (lf 3293449) (lf 1135017070347386952))) (node (node (node (lf 11074117765) (lf 123151745286160) (lf 11074117765) (lf 11074117765)) (node (lf 175926223028284) (lf 138005219033096) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 1044925280483049494) (lf 15369543845) (lf 15369543845)) (lf 3359063)) (node (node (lf 86871016292486) (lf 9371864810638310735902) (lf 86871016292486) (lf 86871016292486)) (node (lf 630859) (lf 107763951951940) (lf 630859) (lf 630859)) (node (lf 140203773485231) (lf 882802295128490022) (lf 140203773485231) (lf 140203773485231)) (lf 10939269136)) (node (node (lf 88859811084653856798556166) (lf 95661135921198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 134155184283844) (lf 1108015258960576620) (lf 134155184283844) (lf 134155184283844)) (node (lf 14020088513050675216444) (lf 1107999870830952518) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 10939269172)) (node (node (lf 1450156) (lf 918844280247222336) (lf 1450156) (lf 1450156)) (node (lf 794719) (lf 1108013059601661960) (lf 794719) (lf 794719)) (lf 3473693) (lf 1144030866671910996))) (node (node (node (lf 22541129293831) (lf 1135024762163740688) (lf 22541129293831) (lf 22541129293831)) (node (lf 97926681079912863791333380) (lf 1044920335231418382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 17181310998) (lf 16040911047) (lf 16040911047)) (lf 3539297)) (node (node (lf 10182981059645083369476) (lf 4295409704) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 130306960629957) (lf 17181311131) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880243) (lf 1153049059096592422) (lf 16577880243) (lf 16577880243)) (lf 139646432993296)) (node (node (lf 3154485291) (lf 8265042160611307880494) (lf 3154485291) (lf 3154485291)) (node (lf 135254830145734) (lf 17180033032) (lf 135254830145734) (lf 135254830145734)) (node (lf 141304358953199) (lf 140753461969006) (lf 141304358953199) (lf 141304358953199)) (lf 4496818230)) (node (node (lf 516157) (lf 1135024762163740736) (lf 516157) (lf 516157)) (node (lf 1585320401457348696) (lf 1062963870664851468) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260711) (lf 900806791724777488))) (node (node (node (lf 11476787339) (lf 7527046288075924013086) (lf 11476787339) (lf 11476787339)) (node (lf 6912925767) (lf 138004279394326) (lf 6912925767) (lf 6912925767)) (node (lf 16040943819) (lf 747687704002871332) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 1288081172555022350) (lf 1008922871206674472) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1504262754990080014) (lf 1130531063107223622) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 1135041812513980628) (lf 17181573296) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1135014319085289502)) (node (node (lf 130304007577765) (lf 139646432968756) (lf 130304007577765) (lf 130304007577765)) (node (lf 1810635) (lf 891803990382395400) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 1153056760375722092) (lf 3219847) (lf 3219847)) (lf 117660831105088)) (node (node (lf 1400987) (lf 8265096220299510841420) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 792724803412082702) (lf 1990885) (lf 1990885)) (lf 3359035) (lf 94561624227856))))) (node (node (node (node (node (lf 548871) (lf 963864884028997648) (lf 548871) (lf 548871)) (node (lf 4362575925) (lf 9298167931624653324364) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 114358739468302) (lf 1892547) (lf 1892547)) (lf 3408193)) (node (node (lf 3020005387) (lf 7822203200455068467230) (lf 3020005387) (lf 3020005387)) (node (lf 118210990497927) (lf 96768030367780) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389501029) (lf 891809494249029668) (lf 8389501029) (lf 8389501029)) (lf 3375485)) (node (node (lf 999903581552459918) (lf 1144037459110920232) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15034097864) (lf 140750777180230) (lf 15034097864) (lf 15034097864)) (node (lf 13798700558169410289718) (lf 1062977067220303976) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 3624206371)) (node (node (lf 6936768500368374268044) (lf 954875276826345524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 2056415) (lf 140748628738056) (lf 2056415) (lf 2056415)) (lf 3318163) (lf 138551552344128))) (node (node (node (lf 1089541) (lf 4295409680) (lf 1089541) (lf 1089541)) (node (lf 8523358271) (lf 16845766664) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 11811880980) (lf 7852564517) (lf 7852564517)) (lf 3391821)) (node (node (lf 25840603766799) (lf 963857187447767070) (lf 25840603766799) (lf 25840603766799)) (node (lf 57729259970569) (lf 1130511269750145062) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413527748780) (lf 1107999868549251108) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 86865915133968)) (node (node (lf 88255274414894044026257412) (lf 7822320301741961707564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 64327135043605) (lf 138004682096728) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007273) (lf 1107993268392230980) (lf 2007273) (lf 2007273)) (lf 1008900885470511148)) (node (node (lf 131403519221903) (lf 123151745286198) (lf 131403519221903) (lf 131403519221903)) (node (lf 8389369933) (lf 140750776483848) (lf 8389369933) (lf 8389369933)) (lf 3408145) (lf 1008918477656555596))) (node (node (node (lf 1543577607) (lf 1135017065582231568) (lf 1543577607) (lf 1543577607)) (node (lf 1597507) (lf 96767426265100) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 891803990382395414) (lf 7047274535) (lf 7047274535)) (lf 3342681)) (node (node (lf 9346855575561) (lf 8265105202209998159902) (lf 9346855575561) (lf 9346855575561)) (node (lf 59928551710789) (lf 16846028976) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654017663150) (lf 140749300875302) (lf 139654017663150) (lf 139654017663150)) (lf 116559171977232)) (node (node (lf 1035923583015338118) (lf 1144009971319865390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 65426781003847) (lf 1130538762373087342) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224653501) (lf 9076861042636729712710) (lf 141304224653501) (lf 141304224653501)) (lf 116559171977268)) (node (node (lf 29140480991253) (lf 1144024264971190336) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054815) (lf 140753461166088) (lf 6376054815) (lf 6376054815)) (lf 3440927) (lf 1135030259721961539))) (node (node (node (lf 9740061023700435124228) (lf 86864908582942) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125908377215173) (lf 11812429844) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 13959364630) (lf 1908841) (lf 1908841)) (lf 3342691)) (node (node (lf 47832446984199) (lf 116553870213160) (lf 47832446984199) (lf 47832446984199)) (node (lf 8707854109071898132620) (lf 138001863344196) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329415221) (lf 140750643134532) (lf 68727329415221) (lf 68727329415221)) (lf 86865915330590)) (node (node (lf 11611234443) (lf 9371954891426951331886) (lf 11611234443) (lf 11611234443)) (node (lf 1549287205854937160) (lf 127550328324104) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 9445881521099733975230) (lf 1108015258624950360) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 138549404860470)) (node (node (lf 11585104751533025017898) (lf 7822338331533634011208) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101321425) (lf 8707908114877520871436) (lf 15101321425) (lf 15101321425)) (lf 3244331) (lf 1144001175226662928)))) (node (node (node (node (lf 1204357) (lf 95661806960656) (lf 1204357) (lf 1204357)) (node (lf 4094074925) (lf 9371909876321398472788) (lf 4094074925) (lf 4094074925)) (node (lf 1925283) (lf 140751448162318) (lf 1925283) (lf 1925283)) (lf 3522881)) (node (node (lf 42334217707533) (lf 86865713987614) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035937878814244998) (lf 1130512369127571492) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639757) (lf 1107982276363206692) (lf 139104127639757) (lf 139104127639757)) (lf 3506557)) (node (node (lf 303139) (lf 918828887084269612) (lf 303139) (lf 303139)) (node (lf 14430150867) (lf 127557308735592) (lf 14430150867) (lf 14430150867)) (node (lf 17114783959) (lf 140753998577782) (lf 17114783959) (lf 17114783959)) (lf 116559171977256)) (node (node (lf 8707709974640019669132) (lf 1008922871206674484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728667) (lf 11811880968) (lf 1728667) (lf 1728667)) (lf 3482023) (lf 918844288233209928))) (node (node (node (lf 4630585349) (lf 123151745204240) (lf 4630585349) (lf 4630585349)) (node (lf 4228243487) (lf 16846028808) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 1062977062656868372) (lf 15638241477) (lf 15638241477)) (lf 3359055)) (node (node (lf 25840603750407) (lf 7822320294045380313118) (lf 25840603750407) (lf 25840603750407)) (node (lf 128107132035271) (lf 1130531060959739942) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040495) (lf 1107975676206186532) (lf 1040495) (lf 1040495)) (lf 95668450738192)) (node (node (lf 125355399856260) (lf 7822338316140471222316) (lf 125355399856260) (lf 125355399856260)) (node (lf 134704470319301) (lf 1071984265065775208) (lf 134704470319301) (lf 134704470319301)) (node (lf 1024123) (lf 9003074065242245660740) (lf 1024123) (lf 1024123)) (lf 918829992434565166)) (node (node (lf 8781505959783715651750) (lf 1008916274136809526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101305037) (lf 134154378182664) (lf 15101305037) (lf 15101305037)) (lf 3277077) (lf 1144026468625399884))) (node (node (node (lf 2617368583) (lf 1135019264605519888) (lf 2617368583) (lf 2617368583)) (node (lf 680003) (lf 137998105247756) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1071947978161569814) (lf 7986798631) (lf 7986798631)) (lf 3539291)) (node (node (lf 1543675923) (lf 1008900880973791272) (lf 1543675923) (lf 1543675923)) (node (lf 12249124504285601153036) (lf 129754184507500) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 24696963180) (lf 1153030367398641702) (lf 24696963180) (lf 24696963180)) (lf 117653516083216)) (node (node (lf 57727112241189) (lf 918829986595995694) (lf 57727112241189) (lf 57727112241189)) (node (lf 103367511432038939215151126) (lf 140754334695542) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445872513899808129212) (lf 127557308317784) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 123151745187875)) (node (node (lf 11363716799950764785684) (lf 1135019264605519936) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15101321431) (lf 936838891842076684) (lf 15101321431) (lf 15101321431)) (lf 3178789) (lf 1144052854756982908))) (node (node (node (lf 9740205152083120300038) (lf 954849988058611742) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8412670172896167502018) (lf 138004547862548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241481) (lf 1062977062656868374) (lf 15638241481) (lf 15638241481)) (lf 3342697)) (node (node (lf 1269907) (lf 139646432968744) (lf 1269907) (lf 1269907)) (node (lf 5033746447) (lf 1130537660042870852) (lf 5033746447) (lf 5033746447)) (node (lf 16980549875) (lf 140750777352262) (lf 16980549875) (lf 16980549875)) (lf 900827138461597726)) (node (node (lf 1417261) (lf 139646432886836) (lf 1417261) (lf 1417261)) (node (lf 761931) (lf 96768029392904) (lf 761931) (lf 761931)) (node (lf 141304359002337) (lf 140753998102616) (lf 141304359002337) (lf 141304359002337)) (lf 109955995164736)) (node (node (lf 1548443) (lf 8265096218100487585864) (lf 1548443) (lf 1548443)) (node (lf 17248821457) (lf 747675606019391502) (lf 17248821457) (lf 17248821457)) (lf 3359023) (lf 3624206352)))) (node (node (node (node (lf 1204359) (lf 4295393296) (lf 1204359) (lf 1204359)) (node (lf 8389107757) (lf 9371954913417183887446) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 1153049057485979662) (lf 7315726437) (lf 7315726437)) (lf 3260741)) (node (node (lf 112711552835717) (lf 86865714003998) (lf 112711552835717) (lf 112711552835717)) (node (lf 48933166964805) (lf 1071946881670430756) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127590573) (lf 936857585150640164) (lf 139104127590573) (lf 139104127590573)) (lf 3441023)) (node (node (lf 1351843) (lf 94562295398444) (lf 1351843) (lf 1351843)) (node (lf 14430134419) (lf 130855843618926) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365782) (lf 1153030369411907652) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 123158389325864)) (node (node (lf 61026049777679) (lf 1144031961552699444) (lf 61026049777679) (lf 61026049777679)) (node (lf 1810525) (lf 114362363183112) (lf 1810525) (lf 1810525)) (lf 3178761) (lf 963880284506996808))) (node (node (node (lf 2483200005) (lf 112155286831120) (lf 2483200005) (lf 2483200005)) (node (lf 17114325167) (lf 138004547862536) (lf 17114325167) (lf 17114325167)) (node (lf 15906676901) (lf 891802890870751254) (lf 15906676901) (lf 15906676901)) (lf 3539279)) (node (node (lf 96217938911371) (lf 9371846796239801221150) (lf 96217938911371) (lf 96217938911371)) (node (lf 127557309112518) (lf 1130538757541249062) (lf 127557309112518) (lf 127557309112518)) (node (lf 69826438324271) (lf 1153049058962374692) (lf 69826438324271) (lf 69826438324271)) (lf 10939187216)) (node (node (lf 30239724199943) (lf 8265105209906579554348) (lf 30239724199943) (lf 30239724199943)) (node (lf 134155184283858) (lf 140754334580840) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056435) (lf 114362497564742) (lf 2056435) (lf 2056435)) (lf 1144009973803499566)) (node (node (lf 11879694508) (lf 1008923970718318646) (lf 11879694508) (lf 11879694508)) (node (lf 16980353229) (lf 129749620555784) (lf 16980353229) (lf 16980353229)) (lf 3375389) (lf 1008922877850550356))) (node (node (node (lf 11208351879) (lf 1135023662652096528) (lf 11208351879) (lf 11208351879)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 13960085526) (lf 15638257863) (lf 15638257863)) (lf 3473761)) (node (node (lf 5704425491) (lf 112155286732840) (lf 5704425491) (lf 5704425491)) (node (lf 130306155323589) (lf 138005085290612) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577896691) (lf 140748629147686) (lf 16577896691) (lf 16577896691)) (lf 138549404860432)) (node (node (lf 1333122667058085896) (lf 1135002771931004974) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 122060220809414) (lf 114358738862088) (lf 122060220809414) (lf 122060220809414)) (node (lf 14093884496544902398014) (lf 1062977069367787624) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 138549404860468)) (node (node (lf 11437260579116744491030) (lf 1135023662652096576) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14967038111) (lf 140749300662284) (lf 14967038111) (lf 14967038111)) (lf 3326245) (lf 783713199668314128))) (node (node (node (lf 2885787659) (lf 1144001175226744862) (lf 2885787659) (lf 2885787659)) (node (lf 8412670172895966150788) (lf 11812429846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040960235) (lf 140753998102550) (lf 16040960235) (lf 16040960235)) (lf 3482023)) (node (node (lf 156136825651220) (lf 954875276826345512) (lf 156136825651220) (lf 156136825651220)) (node (lf 1504253957554880526) (lf 138002669551686) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 16980549845) (lf 130855843790958) (lf 16980549845) (lf 16980549845)) (lf 963857187447791646)) (node (node (lf 11068532865973856059404) (lf 117653516058676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12765696389844770111562) (lf 1107975676205760520) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3162371) (lf 1153056760107286632) (lf 3162371) (lf 3162371)) (lf 116559171977280)) (node (node (lf 1564827) (lf 9298167929425630068808) (lf 1564827) (lf 1564827)) (node (lf 106994141370981130044981282) (lf 1107963581577740302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424565) (lf 138546786926608)))) (node (node (node (node (lf 1335435) (lf 117653515960336) (lf 1335435) (lf 1335435)) (node (lf 1564735) (lf 137999715434504) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 17180049428) (lf 7852630117) (lf 7852630117)) (lf 3211591)) (node (node (lf 112161729912970) (lf 1144001175226859550) (lf 112161729912970) (lf 112161729912970)) (node (lf 48933166964745) (lf 140748495478820) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413930598572) (lf 1044949473765949476) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 10939293736)) (node (node (lf 1351717) (lf 954857684640202796) (lf 1351717) (lf 1351717)) (node (lf 64327135158293) (lf 127553751547992) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001705) (lf 140751448604740) (lf 17249001705) (lf 17249001705)) (lf 94568939257900)) (node (node (lf 97318524510375) (lf 109955995140150) (lf 97318524510375) (lf 97318524510375)) (node (lf 794717) (lf 140750642249736) (lf 794717) (lf 794717)) (lf 3326217) (lf 1144024264971190339))) (node (node (node (lf 13221601413) (lf 138546787123216) (lf 13221601413) (lf 13221601413)) (node (lf 175926223028284) (lf 17181138952) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892455) (lf 1107975676205760534) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 95667109314694) (lf 7896161313535881281566) (lf 95667109314694) (lf 95667109314694)) (node (lf 15772262603) (lf 138001864065092) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 114361021808678) (lf 140203773452463) (lf 140203773452463)) (lf 4496818192)) (node (node (lf 88859811120682653817520134) (lf 95661807009838) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1761367) (lf 140753327317100) (lf 1761367) (lf 1761367)) (node (lf 14020088513050138345532) (lf 140751448621126) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 13086752820)) (node (node (lf 1466419) (lf 954873077803057216) (lf 1466419) (lf 1466419)) (node (lf 8523620447) (lf 140753058463752) (lf 8523620447) (lf 8523620447)) (lf 3490077) (lf 1008923970718318659))) (node (node (node (lf 40133315338247) (lf 1144031961552699408) (lf 40133315338247) (lf 40133315338247)) (node (lf 97926681115941660810297348) (lf 1071941932995690510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 107758045659158) (lf 16040911015) (lf 16040911015)) (lf 3162467)) (node (node (lf 47830836371475) (lf 123151745204264) (lf 47830836371475) (lf 47830836371475)) (node (lf 130305886822541) (lf 17181925552) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 9076861025044543668262) (lf 16309182643) (lf 16309182643)) (lf 89620801191966)) (node (node (lf 3154468875) (lf 9371846805035894243374) (lf 3154468875) (lf 3154468875)) (node (lf 53332287348821) (lf 90162369576968) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304358887615) (lf 140753864622196) (lf 141304358887615) (lf 141304358887615)) (lf 13086752822)) (node (node (lf 499755) (lf 1144031961552699456) (lf 499755) (lf 499755)) (node (lf 193520556818524) (lf 1107999866938638348) (lf 193520556818524) (lf 193520556818524)) (lf 3309863) (lf 918821190502694928))) (node (node (node (lf 13624270987) (lf 7822194193255813709854) (lf 13624270987) (lf 13624270987)) (node (lf 5839052807) (lf 17181138966) (lf 5839052807) (lf 5839052807)) (node (lf 16040943787) (lf 8560036937906308562980) (lf 16040943787) (lf 16040943787)) (lf 3342711)) (node (node (lf 1288081174635470870) (lf 1135023662652096552) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 123709085556937) (lf 1130533262130511942) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 127555160834136) (lf 2023543) (lf 2023543)) (lf 1144001175226966046)) (node (node (lf 103915728511117) (lf 918844280247222324) (lf 103915728511117) (lf 103915728511117)) (node (lf 2056413) (lf 114360349671432) (lf 2056413) (lf 2056413)) (node (lf 3227907) (lf 1153056760509939822) (lf 3227907) (lf 3227907)) (lf 123156241842240)) (node (node (lf 2056363) (lf 9298113888429124780108) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 114361021612046) (lf 1876163) (lf 1876163)) (lf 3391803) (lf 94562295316496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008900880973791248) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362575917) (lf 9371954907919625748556) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 1044949472289554446) (lf 1892515) (lf 1892515)) (lf 3440961)) (node (node (lf 1140957189) (lf 7895990176750040891422) (lf 1140957189) (lf 1140957189)) (node (lf 127008023044231) (lf 138000521789476) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389501005) (lf 114361021792292) (lf 8389501005) (lf 8389501005)) (lf 3391869)) (node (node (lf 1843359) (lf 783720896652492844) (lf 1843359) (lf 1843359)) (node (lf 123159329734856) (lf 140754334302278) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783987) (lf 140753059053672) (lf 17114783987) (lf 17114783987)) (lf 10939269160)) (node (node (lf 8707709976289488486564) (lf 1008918473160097844) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1826971) (lf 107763951239176) (lf 1826971) (lf 1826971)) (lf 3326211) (lf 139648916504640))) (node (node (node (lf 872488965) (lf 109955995058192) (lf 872488965) (lf 872488965)) (node (lf 4228309039) (lf 138001863180296) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 17181310996) (lf 6778560549) (lf 6778560549)) (lf 3457357)) (node (node (lf 2080514063) (lf 1134993975837982750) (lf 2080514063) (lf 2080514063)) (node (lf 57730333745161) (lf 1130512369261789222) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 140751448342564) (lf 1957999) (lf 1957999)) (lf 10939072528)) (node (node (lf 94569074278532) (lf 8265042159511796252716) (lf 94569074278532) (lf 94569074278532)) (node (lf 102762974726248130400632900) (lf 17181139032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105577) (lf 140750642413636) (lf 2105577) (lf 2105577)) (lf 1008913530458210348)) (node (node (lf 131403384971407) (lf 138546787123254) (lf 131403384971407) (lf 131403384971407)) (node (lf 761933) (lf 13959364616) (lf 761933) (lf 761933)) (lf 3457297) (lf 1008918479804039244))) (node (node (node (lf 2617319431) (lf 1144024264971190288) (lf 2617319431) (lf 2617319431)) (node (lf 565315) (lf 138000521592844) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 114360349671446) (lf 7449927751) (lf 7449927751)) (lf 3359067)) (node (node (lf 149534722342924) (lf 9298122870339612098590) (lf 149534722342924) (lf 149534722342924)) (node (lf 59928551661581) (lf 11812429912) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017630382) (lf 882796792335859750) (lf 139654017630382) (lf 139654017630382)) (lf 116561319460880)) (node (node (lf 126455045701766) (lf 95661807026222) (lf 126455045701766) (lf 126455045701766)) (node (lf 65426780905495) (lf 140754334629998) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131228) (lf 1153051260267364422) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 116561319460916)) (node (node (lf 64324987412501) (lf 954875276826345536) (lf 64324987412501) (lf 64324987412501)) (node (lf 1040479) (lf 140753863868424) (lf 1040479) (lf 1040479)) (lf 3473695) (lf 1135030264486920288))) (node (node (node (lf 9740205138888510980100) (lf 86865042800670) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 117111478853765) (lf 16845766676) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047028777) (lf 17181573142) (lf 7047028777) (lf 7047028777)) (lf 3178857)) (node (node (lf 10256777031044682629126) (lf 117653516058664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8707854107422429315212) (lf 1130531062973005892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329300533) (lf 108863463030854) (lf 68727329300533) (lf 68727329300533)) (lf 89620801388574)) (node (node (lf 15772000427) (lf 9372080992216517935150) (lf 15772000427) (lf 15772000427)) (node (lf 1549291054346977352) (lf 129749620015112) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9445881521099197104318) (lf 140753326932056) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 138551552344118)) (node (node (lf 1564861) (lf 8265060189303468556360) (lf 1564861) (lf 1564861)) (node (lf 17248821471) (lf 1153049057351761932) (lf 17248821471) (lf 17248821471)) (lf 3309867) (lf 94560953106448)))) (node (node (node (node (lf 1335429) (lf 900815587817930768) (lf 1335429) (lf 1335429)) (node (lf 499765) (lf 9298167936022699835476) (lf 499765) (lf 499765)) (node (lf 1990851) (lf 1062927584633487374) (lf 1990851) (lf 1990851)) (lf 3547567)) (node (node (lf 5167751181) (lf 900806791724957726) (lf 5167751181) (lf 5167751181)) (node (lf 8486466154191170060422) (lf 90170356072484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639725) (lf 140749300858916) (lf 139104127639725) (lf 139104127639725)) (lf 3359103)) (node (node (lf 319523) (lf 1008900880973856812) (lf 319523) (lf 319523)) (node (lf 16309199059) (lf 138004280246376) (lf 16309199059) (lf 16309199059)) (node (lf 16577781975) (lf 936857587298123844) (lf 16577781975) (lf 16577781975)) (lf 123151745089571)) (node (node (lf 8707709976289488437388) (lf 1135023662652096564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 2056395) (lf 127555160834056) (lf 2056395) (lf 2056395)) (lf 3514795) (lf 954873077803057187))) (node (node (node (lf 1409392645) (lf 138546787041296) (lf 1409392645) (lf 1409392645)) (node (lf 8523341871) (lf 16845045768) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 140753058463764) (lf 15638241445) (lf 15638241445)) (lf 3408207)) (node (node (lf 2080497671) (lf 7896107270340352737310) (lf 2080497671) (lf 2080497671)) (node (lf 128107132035269) (lf 1130533259983028262) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735087) (lf 140748494929956) (lf 8523735087) (lf 8523735087)) (lf 95662008287248)) (node (node (lf 1368103) (lf 7896125292435443646508) (lf 1368103) (lf 1368103)) (node (lf 134705007206597) (lf 1130537662458789992) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040507) (lf 9076861041537218084932) (lf 1040507) (lf 1040507)) (lf 1008901984982138926)) (node (node (lf 8781442908838841073806) (lf 1008918473160097846) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16980386013) (lf 135253889826824) (lf 16980386013) (lf 16980386013)) (lf 3162391) (lf 963886881576763476))) (node (node (node (lf 2617434119) (lf 1144026463994478608) (lf 2617434119) (lf 2617434119)) (node (lf 1614019) (lf 1044920335097200652) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1107976775717404694) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 14161436819) (lf 1008901980485435432) (lf 14161436819) (lf 14161436819)) (node (lf 114912724082885) (lf 138004548419692) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696963176) (lf 1044949473900167206) (lf 24696963176) (lf 24696963176)) (lf 123156241842192)) (node (node (lf 57727112241161) (lf 954858784151830574) (lf 57727112241161) (lf 57727112241161)) (node (lf 135804116164807) (lf 96766418583560) (lf 135804116164807) (lf 135804116164807)) (node (lf 9335178535360133824700) (lf 129756331606104) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 123156241842228)) (node (node (lf 65424633258023) (lf 1144026463994478656) (lf 65424633258023) (lf 65424633258023)) (node (lf 17114603743) (lf 1153011673955860492) (lf 17114603743) (lf 17114603743)) (lf 3195173) (lf 1144052856904466556))) (node (node (node (lf 9740205152083120300036) (lf 963857187447570462) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7822338331541218279556) (lf 138004682096660) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108541542600) (lf 140753058463766) (lf 128108541542600) (lf 128108541542600)) (lf 3285391)) (node (node (lf 1269899) (lf 954873077803057192) (lf 1269899) (lf 1269899)) (node (lf 7449862215) (lf 140750642962500) (lf 7449862215) (lf 7449862215)) (node (lf 16443662549) (lf 13960085592) (lf 16443662549) (lf 16443662549)) (lf 918823944785068062)) (node (node (lf 59926403964941) (lf 109955995140148) (lf 59926403964941) (lf 59926403964941)) (node (lf 1007709) (lf 114360215437320) (lf 1007709) (lf 1007709)) (node (lf 17249067233) (lf 8781713156148537688168) (lf 17249067233) (lf 17249067233)) (lf 109964249595968)) (node (node (lf 2056381) (lf 9298113886230101524552) (lf 2056381) (lf 2056381)) (node (lf 1153045214564942032) (lf 891790796242731022) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3506479) (lf 4295294992)))) (node (node (node (node (lf 1335431) (lf 109955995041808) (lf 1335431) (lf 1335431)) (node (lf 1024061) (lf 9372081019704308629600) (lf 1024061) (lf 1024061)) (node (lf 7852597349) (lf 9076861011850404134926) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 94567463469188) (lf 900806791724974110) (lf 94567463469188) (lf 94567463469188)) (node (lf 57729259987013) (lf 1130537657895387172) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 891802892078989348) (lf 130307497500845) (lf 130307497500845)) (lf 3473791)) (node (node (lf 1368227) (lf 1144008871808253996) (lf 1368227) (lf 1368227)) (node (lf 8929188018558074372242) (lf 138004682899566) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 17249001717) (lf 114362363347012) (lf 17249001717) (lf 17249001717)) (lf 138549404860456)) (node (node (lf 11142328842320922066958) (lf 1135030259721961524) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6510321749) (lf 107758045659144) (lf 6510321749) (lf 6510321749)) (lf 3211529) (lf 1008916280780783688))) (node (node (node (lf 4630683653) (lf 116553870213136) (lf 4630683653) (lf 4630683653)) (node (lf 17114325151) (lf 138004682096648) (lf 17114325151) (lf 17114325151)) (node (lf 16443547845) (lf 114360215437334) (lf 16443547845) (lf 16443547845)) (lf 3391829)) (node (node (lf 96217938911367) (lf 7822338308443889827870) (lf 96217938911367) (lf 96217938911367)) (node (lf 127557309112516) (lf 140748629696550) (lf 127557309112516) (lf 127557309112516)) (node (lf 8523735143) (lf 9076861023945032040484) (lf 8523735143) (lf 8523735143)) (lf 4496736272)) (node (node (lf 56628540203047) (lf 9371909854331165917228) (lf 56628540203047) (lf 56628540203047)) (node (lf 134154714497220) (lf 1130534364192292972) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056427) (lf 1044949476047650886) (lf 2056427) (lf 2056427)) (lf 10939187252)) (node (node (lf 11879694508) (lf 1135030259721961526) (lf 11879694508) (lf 11879694508)) (node (lf 1826911) (lf 17180590088) (lf 1826911) (lf 1826911)) (lf 3391773) (lf 1135023665269669972))) (node (node (node (lf 13355835527) (lf 1144030862041055248) (lf 13355835527) (lf 13355835527)) (node (lf 1613893) (lf 96767426281486) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 11811880982) (lf 15638257831) (lf 15638257831)) (lf 3490145)) (node (node (lf 3556941829) (lf 123151745187880) (lf 3556941829) (lf 3556941829)) (node (lf 114912724033677) (lf 135251742646390) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662547) (lf 8707908129171172032550) (lf 16443662547) (lf 16443662547)) (lf 138551552344080)) (node (node (lf 1333122667058069512) (lf 1144009971319963694) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 135254830145746) (lf 13958807560) (lf 135254830145746) (lf 135254830145746)) (node (lf 14093884496544365527102) (lf 140753059315816) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 139651063988276)) (node (node (lf 11437512784544503578662) (lf 1144030862041055296) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114587295) (lf 114358605250572) (lf 17114587295) (lf 17114587295)) (lf 3162407) (lf 86865042718736))) (node (node (node (lf 9597722763) (lf 774706001621647390) (lf 9597722763) (lf 9597722763)) (node (lf 1630279) (lf 138001863180310) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 792724804888477732) (lf 15906726091) (lf 15906726091)) (lf 3309941)) (node (node (lf 156136825651212) (lf 1008918473160097832) (lf 156136825651212) (lf 156136825651212)) (node (lf 1504262753647902734) (lf 138001997561926) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443547861) (lf 134154378674292) (lf 16443547861) (lf 16443547861)) (lf 1008893184392585246)) (node (node (lf 97318390292621) (lf 123151745286196) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827037) (lf 140748494503944) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 9076870070726705397868) (lf 3187075) (lf 3187075)) (lf 116561319460928)) (node (node (lf 1466523) (lf 9371954905720602493000) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 936838891976294414) (lf 1892581) (lf 1892581)) (lf 3359031) (lf 139646432772112)))) (node (node (node (node (lf 1597579) (lf 123151745187856) (lf 1597579) (lf 1597579)) (node (lf 4362592311) (lf 91269867290632) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 96768029392916) (lf 7315693637) (lf 7315693637)) (lf 3260743)) (node (node (lf 112161729912964) (lf 900806791725056030) (lf 112161729912964) (lf 112161729912964)) (node (lf 57729259986953) (lf 140754334023716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1067481769849749676) (lf 1062963872275464228) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 116561319460899)) (node (node (lf 29140078370853) (lf 963864884029161516) (lf 29140078370853) (lf 29140078370853)) (node (lf 64327403610181) (lf 138004279394392) (lf 64327403610181) (lf 64327403610181)) (node (lf 2105591) (lf 1044942872669519940) (lf 2105591) (lf 2105591)) (lf 900827139401121836)) (node (node (lf 105015240155303) (lf 112155286831158) (lf 105015240155303) (lf 105015240155303)) (node (lf 6241820749) (lf 114362497417224) (lf 6241820749) (lf 6241820749)) (lf 3178765) (lf 1144024269602144328))) (node (node (node (lf 13221798021) (lf 139646432968720) (lf 13221798021) (lf 13221798021)) (node (lf 175926223028284) (lf 17181925384) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449944167) (lf 140748494503958) (lf 7449944167) (lf 7449944167)) (lf 3178841)) (node (node (lf 95668115988618) (lf 8265096195010743402526) (lf 95668115988618) (lf 95668115988618)) (node (lf 13758980235) (lf 108863463579718) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663206) (lf 96768164036646) (lf 139654017663206) (lf 139654017663206)) (lf 109955994902544)) (node (node (lf 88859811120685952352403462) (lf 900815587817979950) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 65426915254343) (lf 140754334613612) (lf 65426915254343) (lf 65426915254343)) (node (lf 114852565098911132447113276) (lf 1044943972181147718) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 109962102112308)) (node (node (lf 3691421747) (lf 963880277192015936) (lf 3691421747) (lf 3691421747)) (node (lf 6510338079) (lf 1099008059235991560) (lf 6510338079) (lf 6510338079)) (lf 3522845) (lf 1135024766928781398))) (node (node (node (lf 22541129293829) (lf 1135030259721961488) (lf 22541129293829) (lf 22541129293829)) (node (lf 117111747322053) (lf 1130534357884059662) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781959) (lf 1062957271447273494) (lf 16577781959) (lf 16577781959)) (lf 3195235)) (node (node (lf 47832446984211) (lf 138546787041320) (lf 47832446984211) (lf 47832446984211)) (node (lf 8707854109071898132676) (lf 1130512371275055172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224480056519836713138) (lf 1153052357631524902) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 783713201077731358)) (node (node (lf 7181033515) (lf 9371864819434403758126) (lf 7181033515) (lf 7181033515)) (node (lf 53332287348809) (lf 91262015422472) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310388927) (lf 140753998839926) (lf 140204310388927) (lf 140204310388927)) (lf 116559171977270)) (node (node (lf 1007677) (lf 1135030259721961536) (lf 1007677) (lf 1007677)) (node (lf 193520556818520) (lf 140751448145932) (lf 193520556818520) (lf 193520556818520)) (lf 3326247) (lf 954849988058529808))) (node (node (node (lf 7453250302387237781643) (lf 7895981169550786134046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6912794631) (lf 17181925398) (lf 6912794631) (lf 6912794631)) (node (lf 9224444023324234301610) (lf 8707610890496253411364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 1288081174635470862) (lf 1144030862041055272) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 123159329734856) (lf 1071965573368102982) (lf 123159329734856) (lf 123159329734856)) (node (lf 69826975260727) (lf 134152230699096) (lf 69826975260727) (lf 69826975260727)) (lf 1144021518340046878)) (node (node (lf 130304812916909) (lf 1008916274136809524) (lf 130304812916909) (lf 130304812916909)) (node (lf 1810587) (lf 91265370996744) (lf 1810587) (lf 1810587)) (lf 3260675) (lf 123151745310784)) (node (node (lf 2056347) (lf 9371900864724097204300) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 140749300678670) (lf 1876131) (lf 1876131)) (lf 3506491) (lf 900814488306286608))))))
set_option maxRecDepth 524288 in
private def p20344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185e0c881b88b0b1a0c32f83f4893f161430b406f80ee02f2036c475093d0006036800100dd39e623a84c29cef045c0a34e758a4e329a739c5b70b8538ae71586129ce300b41ad4e6f821e11340e9813c9943068465082f117ed39b6124844b067e0a02733cb6f193e399c0a78c8718f2132c0dc81a31941399e7338e6b854e326a733c0411cce016463c8445184200a4734c06b0b3a180433684689ccf398c64a84430492010464d806b0b3a18043108281068230da732c59500d5398e0148c2082ef05f40bb82008137060404d82c305ba3244016825a9cc300240098415193e10640c08c9105ba026a72fc41508d1132620484c89cbb38743334e5b85e232821adc24708460c7c12e435986b20e041ad4df380b237ca72cc30d06ad395e190825c9b2b093c6ca4e4b83a6392a72ac44b068e0a02729ce4300923946335806b1c9f193c2cd4e4d809601cc0034e4b821e3926222804f02790a2612882888cdf176c2d8c66f0b610a3602b828c9c8f364407e4dd780b2375a488c3d506ad12962528979042a2422252c20b040a081c4884127822a00ec09344a1894a0fe42504e4583de079c2b685668bd719d42f54e43888611a2720c15b033138fe03b80969c7b10440114e3b87ee0fe42604e3988660b742524cf5815212c46044cf38c0219b2090c10d006205c4090469599e633d42658cf08cff076434a85f98cfe17e271bc0ef013138d603b80ba82cb04640b280229c67005c2094e31834a06e2717c11708ba104a716c4c70b2938ae34185969c53131c3334e278c361a042ca4e25882614d426c83929c47079430186910bf53886110823a9c3f091c12d4e1d8d02186a70dc10d0241135e29a84d70725386620c82a108d1385e15d8399059538561ea8104813f0f5c11b8566813b0274005809e9c2731341ed4dfb8762097c1704de7845a02c407f46438442190a278c4f909e2104a6eac20b07360ee4627c3dd189b08fc625c6570cb2182a2c5c531076613d42a7434d869a162c2e24c4787b60c8c07a454d876a1532621c5310a96153426a8431082515ee003857b0af1310623d82c097e314cc28385650702137a5f7c3dd0aae2fb66c786508cef08d42b4405d885a09b202dc41b0241000e02280030092011c6228c5300862fbc002c1a10371000e0228047008601040018c55188e2fc46f3400380b601740228047008601047098c4117da380c6248003189a116c0d284c51bee130c15484751886312c1638005189e156c6284003808e384c02280411c0631240018c43055219dc6fd4003808a011c620805b00ba375400182c71866067c6254145822e0512709c463022e01040a3432f87da0422196c32d065e0e4a708c3d90211383e08b8457028938361d882e481f7164c07d4643841608fa2c0c5810c860d92705c2071b1515a629985689c13093c08a803f0045297e18683928cef0b5418045858b0a19da52eca5f14ba0e4a703c43b007e09c2702c6410b9f1a0c2e74e03855a175622a8df6800710fc20c800300023754234808d0cda04842c4c5890ba901fe077807e833f05ec0dd419d833e06741004e018cde190a6ffc07d017537f6128828a97e32fc40d08c469bf7132c6254df985220aca6fbc251051906b622d8463035937ce1288df29b430bd42e0c58d0b8d164e2c985c08c6336843184df588ea12fa002c44100090526299814908ba11842b44df388c60a326f8c309066518b631686910ca137be1d883329bdb0eec1ce82f50b2618b26f5c45f05230944148463d8c7a0f726f4c25108c60a426f3c11708c605226f2c3ad05fa0b826f1c481099937862b7856b13bd377e348862c8b5b19bc2d64ddd875a0b826edc5310a99376634186129baf118c0a34dd58952001231dc6910c75374e2db86528b1b163431845e98d1217a22c9c5930ca20f7231ec6870ca5162e2c5863c9ba30ed417345f58c261a0c32045b98bea19fc2dc4d8d87ea363430845638a66158a002c0050002106412d84691b9f184c34186689b9b03ac07780ba9b9711d424e46718ce21332345c5f50cfe1a2a6e4c3f707f212fa6e3c5bd0d191a3e26786718d1e1a443384dc5899a19ce2c686729b63084c6d84dc39b1e1a122a9c52f078e12b42a94dc18232046c1004dbf82c6062a6c5c52f095a362a6dec531043212642a74da58a5a36926d3c21f1b4d36ee2c685a7018d36e630285b78d1216da6dbcda90475178e05085a98c16031c2c7c58f0b5115de2bb85e302c117ce34485f29b6b094c12a83929b67138419a4db18752122429e4daf814e36b61e48d9c9b570ea407a4da98d0e18126d3c1bf03b136961d4853a9b2b10dc13945d78b9a131e34085d6898b131420084c68183029c6ca40bf817e004c0604da38c0608ea306c23b0b23164430645f18b2217c232ec5770cba0fd26d0c6750d2d17b634885ec9b3f0c3419a46878d121a1a6cac52f1b2936761118d9b847e03fc6ccc6031b2f1a442e04d95879212b411885571b2703fc6c8c6990b9319642e44d8f8d221a3a6c6c6810cb9362e11283c70aae362611f868f0d22180a6c3c209047e022430580f70b7b163c2de4d85811203dc6c1c0c70b4b16dc34485a4801b102c20483f9065a0c5c006827484870eec1ee42418486076c1204d81873a082407a4d7f8962133a1f0c2bd05bd0f7e1f0836b07bd) (ReplayFast.packedGroup 6 0x34bc01285251aca35e41ad86111cab387464f8c709ca70ab41464e518c6e305c1788e151a8938c6004800b1782053c66e8d091c6235141788c17034202f2718cbc1029e38c466e4e079c0e35da707ce0f196e39362178e499aca0a4c5e0829d1a8a391622a846e9c1f2f041498151029635c466e8e0f1a8a01642ea4e0f97820a746b24e079782381c6a28e0f1ae2053c2ef8cdc9c63118c73b4e0f9782383c65b814b19ba016470ace031ab1383e22a842f1ab20ab42374d7b8a4e35ea703cbc105e2305c7038d71029e33740028d089c0f2f04684863719ba052c65b8de7885e04b26ebc179024d36f671380669b6315d42cf80909b4b10e40964d8d86ee0d5a6c2c3f71bed32b6217812a994b0c8412e4ca3887604b230fc43b025517460bc812a8b03327c1a085810c3d026e124809b193d16b62d685d0994338c46844c39888a053c09d42e9808e053c74b42e385c60dec1744c37986e0d0461c4c9f80a2399a64ec4ed0825326e1ed85e70ca532660b48412986b100424d407988fa01e40b54a8d951a30d264ac32106c909661b485f504b10d9e736833f06cd32461d7854686cf187c7008366990f116c14846418c82150263cc3ab0665311e1d682de9883108c12e4c3d885a09c261cc347195930de61c833f18793086199838905c12a361a0834319311a46228846e8d130f5c0824681857e01fa33dca8b151a0e4a33ac5830bb91996214846e8cc71144237856f1b9105160d1845d02891986231828e8cb311541474657873a311a327c29f1ca519361098d84811b091c0464149822e05222d9c24f0b65192e14d8e9880b7043402d453f8a5a14fa092c10d0249048e086812284b3091c12c413f821e04fa140c249050104ee087813a8ab314bc2ac45558a5e1552307c52d1b6114ee296853a8a7b14b429e45578a5e155a2a0c2a10a81172e30785ca8b7f183c2df45ab8c1e16aa319c6590cad18a632c86328c03196431445878c02161a2cec6010b39160e32785828c4f19d431345e18cea17822d3c6750b4d179e34485e68bcb1a242f246258d1218922fec6910bf917de34885f68aff19ec2bf45758d0215d21fac66507e9192633183f48c8f19841fa43758c9a0dd22ffc64b06e917f632383748bcf19241ba41e58bfe07922f2c5fd03c905862f381608aff17940b040078afe001a2bec57d000d15d62ba80068b07160c00345878b0e001a5fbc45b05112f3614e8e74851b09441464121884204825b7c3cf1c891a0e0758e148cdf094c620454d8a621532336c3c91bcd0176127805c81a303b406844df8a6a137a0b5c11902d5158629985608acb14cc2b245678a66159a0a1c11702850b0612982c0825b04540964129822a04a2095c115025509be127826e84eb093c13a447f8a6e11fa2a5c5310a95152629885488a8f14c42a3428f84a20a3a0e1c11b03850c5e12a8316820b03ac082454f8a62153a32fc2171b4909c6127827084db093c136463780aa383a04fc533013d186e1278e068c270ed46de45b385ae09c22d7c30d06a50fce15083f2831f13d42b9413d888a043c0a3813c831306240f5818e8b37013c0878e850cde39222bcc2a11cad0a2e128833d0515150601b8e568a0b116c6fb425b88663632046c033011a096a1f8c4d3068e074c1f8446187a619da1f9c0371c32373c72b43f181d2141432f85b2828f38a4234409b8af61872038cb6f1d0601c45b78c9d029e31e42ef809a8283045c2308142813730dc6108c9d16de3254038814f18f2045c643814100aa2fdc04d8ca508c2050c0d18e5a813732745b78071029e31e402a8bf700120a7c1248e55068e18741f98683018a184c04d8bcc82832dbc64e8c9500e2053c63c8117190e051c0a0845d194103e608b8e9080e32dbc64e8e6b00e1039e344863680e32dbc7318c79008e308461b8c8716de326c74a861b1cc631e464e84451ca2324474b859d0c0219b4234833d0c8a375c6518e5f193e15045e6810f0b36193c2ee813b03220fc42ca86810b5e165c34185790052033400380e71c9a01c407c8bf700ae02e2731c5df0c35395e12384191cad186e74a833d16de327464a824908860124140861b0d0216547314e9b805a01aa71cc0f9021115062a08e389d2b30dc74a8c7916de011474d8e629d3b36e411c4e9b993a11142ce859b0c02193c33685dd08d2392c20b8ca50a36328a74acc9b193a11942ef8c95056a0d044784e6784923a52728c02d1ca2386271cc1811c710976123825c9cc3043c09e409b990e2dbc64e80131cc2026c7334e99882e390a74bc02900d53a561a082809d27015c1484e9188c2051a73ec0591bd133ce679859c86a30d4473e4e8f80ae38d2746c3b106692fbe1de8bee9d17108c19284ea8b431a042d045fb8d2217ec0f24dd786460d921f9c029019a019c2ca86810b5e167430086210b2e1a0c2bc82490502039c1f980ab000d329e20484c28a83150465345df822e375a19dc5050cbe177a19bc33706f20cea139c24f04e53a261fc84c29d0f0e241c183529cff07ac0d54d8d849e00f473f46418c260c84341864106d111c62388d8c9d0b03340744e83808a30da707c1a11c1d3a0630986830b2e01aa73fc2dd04e139f61a783929cc7398c0354103820602ea73dc507082539d60248e6c993b39d464e467d855611ba32fc6010cf9)) (q (ReplayFast.packedGroup 6 0x3aec1538a229d773aec2228e3d148a11a4012c0250cd6393c0008a229d77053c5114e51888211a271ec41908362aec01f8a849b7b03b4077840f1c792b6e16a8270959b36f45e6492d89ea0cd2391c52715b5174e3918acd148a24b455d8a23158e174c149829d054e3aea2e9ca23007e2a1401285d302a2052c5648e511541174e2e98120925b29145668723004a107c4968a2314ca2b1c15185990c3216740448067008a29d275dcebb159124b61bf839104ae0b9c5228acd058e07b40fd818b14ca095c1bf838d125a2b1a75dc5d5157d24b619983211259396e0228e848e4707b40fd818b072203b41bf80ef159a29143918a8502e23aec17282e7049e396c0114ebf8162295a72dc1171542101c1ff8701029a396c5644ebb950a05c407680ef1d760b1c55d824f0046045c5508a2302961c02391ca45159a07b40fd818b072203b41bf80ef022a382401182e715760b1c39180890d853af6111823c9d7703b407787210e46008a75cc08f01ed3ade12a825106a93ad6219843106613ace10f81d51d6308f4303c5f90c0d3abe29b8ead88f60e4a755c3bd0a5e0e742f34ea9849e094c16f4ea787320b32752c3b9077a2772751c2b7056211541484ea1873a3a546e983da9d3f0eec74cc39d1d2a3a5e6e983dc8b5716ac32d438387120e0c1ab4e958426022407b4cb1860a0b8a63fcd8f1c292dce5b98cb1029e31fa748c235036314341e98564835f06c40f981ae9d070c2c2fe4e81879e15bc73ac2350acd39ae11883cb0aad17c621a812a833306642f882f88993100c2644e69874a14f226cc4d9062d399e2f781989ccb10d409445ef8b9217ba731c5ed0331397e11585549cab056c0ba4e539b1e3512345c4e90d150b3615d82cc9c9b0894338c4ad078e19c2724c5830c9138c611285549a8b0f1c6a24e2b842213a429d4e15879208c46a24e0f89ea35da703c43304e5375e11d8d7b9b5214f26bcc38905c935de10c85710c030ebc2a542c98c020b22345c2110d1614ea6b8c5f90b89359621b82709983052c6604d598b7e18e26a2c4ad0aad34be0c28435025934b618683549a130aec17c4cdd895e19c2204c3fb081119c63388556996f170417c4ca788be0a22650c63105e531c625c85568d171a2c0e64c458aae18c417c4c41861a0cc2618c5010aa90b2e5f482ca982f372434845f18be218d25f4c6270b751806300868c978310e409444098812126a5bdc42f02512d862d385c680a32f045b0805300a22d7a5b0cbc116f6013c5b04bc1808a011c0248c449677011c14e844f00d6389c140467d885a19f2215c42b085a34b231bc44f0275174e2e98e4f000300040354617879e15922e6c0570a0915e60148e971c5615e2046c3251881016e0468ca100b516ce2018ca68b3300a41518ca4811b2f04618808d19ba305c0218d7b1ae234246b282a705d21654263861718710bbe21d82ee88fb00f4137408d811a3422145c43b007e09d212ec6050479050e23e816a81b700ac035408d80b6068c03bc45d0285016e02d8c708003000c000405b80ee2f0402d8be9004e381c022806b1ab2165470e84c704ba32dc5e0804500ee35dc0468d71087e359464f8d4501b6166469782a9051516662cb8dd900ee2f0402d8be9004e02346b88419194a30c2145c5991c0210ec01f8273063201dc145836485df00fc139425d811a35c420d8bc1008a01dc02d8be9004e35dc21f8e071cd101de0468d7100ee2f0206dc08d1ae235dc5e0805900ae337412e8c1680b702346b88bc100b601de1538d6480df036c091405b9a122f0402d8043182e011c66e8041034201ba02dc08d1ae20bbc65b80771c0e2f0403585970b9e016c0b681bb1a110bbe6eb8d0884bb065461c407780ee35145e0802d1a5e00ac65b843b1ab20aa41cf407780ee009401d8cb71862381c5e0804904ba393c74b425d811a35c46848e070ba6016c0b681ba80ef35dc03b82f1182d01de5e08077005632dc71f81791a1101de03b825d1a5e356416b809884bb2f040248e071d0202346b88419178201240408d77087e381c59d806b0b2a387414082eb05de0972046c08d1a110e7e01e85b284bb097470f839f06160b3431385fe8b5b115472944478892009c0628e0e811b35646b28bc11c2a2f042d68be9004e3924703808d1a5e10b472d843d08aa397c6a2408d978216b45f480271c92381c7408e4d196e109c2238bc10b5a2fa40138e491c0e0d6c7188d790b2e10ac2e7846f1c36115404686371a89111e6ac8d650526393465b8bc10b5a2fa40138e071aee0abc1568d2f1a8a109c22386371caa1734308808d1c3539365e085ad17d2009c7038e4d1cc610f422a8d451c922f0472f8d649cc710bc2378d591c9a2f042d68be9004e39247038d77055a35946a284471cbf395473246379aee111c5e085ad17d2009c7248e0700d2165417884c7182e18dc66e84b10275396e157846e9caf0af423f4e319782009c035806505260a640628d451c62305a724cbc1008e010c66e8637182d385672482a31c2916b661881bb18e205e465b816d178200a46b28e07019a14946bc84250646072470d80db8b5a036a718c0570ba938562168d2e9c1f06540348e2d0275381e6bb8e071c6235c47078e149ca3115c73b4e159a1238c46b880091ca233742248e151a8a2f040a58cb7007e) (q (ReplayFast.packedGroup 6 0x4442bb457f822215fa332c2130b4115561e58554878708ac1e14387842e0e1a31bc0530c6d10ae214842a8cc30e84715463d854639c2046c0370119187e01f861e8c43016433045f19c2a2fb412145d387320f722d0c3a71d7116761d3823d1b723ae22aac2310aa90f0e1e18c308b2f081c11c459587463a5216dc3a705b515e61de83da8abf0ee42aec39d07b515065268a4b07250d361a680fc889303fc5b080c8888f2fb42aa439187ae08dc2b24387875203da1bfc83306fe270411b8235017e0e1c44f894b0cda171c2c683c9014a12c417d83910abe09dc1ac899d113e26fc0718bf5067e2fca1c8c4b118350e1e11a894b0aba0fb467a437f846e3842197c4990a990b6e04580f685b30f242b28561043a129c65b80fe83f7142c73d41f7846e1a220dac2d105b60e4a0d0c02d0832193a080c101046a02fa0cfc02b0836193a0c2c0471871060e22d84be824707240914181801237da0a3c3d90ae504ee12f82b68257051c09d410d89ea152a06ec2d5093501060208a2281872bcc5708295161102ce00c8e3280831c8c020409b870e07d42b6856680832c44020809b0526096c0cf409b9592010404d8009007a00a455d8a650166295c0218579158d02ce0758e3481370104059809b162102ce71b804081370b6456140418002010402a8aa10256026c0148abf14ea174c5634041808200040618b108137009c52240698832387a020c12b1d7e2afc0c081911592092404d8001008200a40c280690b2a168470e84430502043452a8a4314e601cc05980dd01c61c142ba410d81360004020802900d2165470e8443050209242d08597021a295c5228a7500e615ec06e80b28303026c01480eb0fce1f42095cac3000201640c081f500ae07ec0d5800900522c4409581a103062a820d0c2a915b5060e56881850002010404d81830bba393c034819f95920a9455d4183889204ec0ca8a56830307d4000805703f601640d5804100522c44561812b010a2b4455d8aa114ae2b2452282a5088d02161548084825711d422d84c2825318f429e408585aa186a014cb1100521c8c511808500ce0004061c435001204b2042cac902a22a12033c03b025500a658880290252030c0338527143d019e2908067094e030c0bd85f1001207ec0fa8dcd0369019e1c381f500ce11d422885270109019e06181290852019c51840c38a42368c0c181a115fe19940c08b230722030c1bf8387071a29741498129152a06140cf41a1828a00640fb419f808629445a180c51599060e290838708ae0e340c1805906ae0a420c1c527160a030c0cf41818302060c04e803d05b20ac20cfc2f10a4e2982094c527147902e601f85f080532c440cf802880cf05ec0944029805228f41978a2a8053286c53c802900ce016457c805514b60bc45408b2c80cf286c53c8029152200ac58e8045070e0e3407c8b3106ae02e40d0859500ce0a4c14e866115f1068670e8bcd1bd22be205cca1b14f200a405c8a5b018a293c586818105b20272014c151143600a40048145165a06847048a8a83430bc405c8a54805301140a88a8f143615045318029049e0a9c08b839101da0e1c1bf838d01de0684011867b00aa110c52d8c9f0c42167403380c50306290a2a0c151151e286c5448a6302a20e441c3837f071a150419086151c022a7454c80f90282016402a81a30cf6296c1788b2c953b0a9c1b2834314e52a560bd8b7a830703bc0c14a319562052c54a4a1f953a052c55b4a1b943e286c518449f893e3a2a52dca5b02a22952540c45d034639e253cca7902a229ca50fca1f1556052c5484a1f829e05445404a1b943e053450d466588ae199205cc0ef01d602e20c1c181012d04ae21a818302553a160258e849c8b10a47224ec588b2130a2f8c17b0be101be21281c900dd19f622a867c9c3710bc2374b3d8ff2023c40c4b1196220cbc59e45d78bae386a0dac1b30369068607680ef022e016401140b9834202e2061c1a10185368e22b8387071a01646d14ec3879603fa061c0ef01d601540614ec18752085c29e4ebf95920a7c55f4ebb875214f271ec3a91bad38261c3838d00b2118c6d1c29101f20d5a596ca9502a22cb264ac0eb02112cee550814f15912b5e10482230fe319b43f4cd971b451f9e75f87e8865f03ac19741f788ba07da34ec50d06a5174e1a08b3a81370004522809b14ae0314511444f8152221a04dc04100ae01545118abf154229d4013810f089e2b1c14e80830136033453245998fe2023c3f344df89da137a0fbc117085207dc1c684750826149429084de85d312b452e41858056009c521406d886601b2042c565097d01b616a806c806301241404025849e0944159400180021c8c56485d3158e00947608a7501da03bc5118a65008a03340188023049e094455f82b306821e52018ca451446009c56481fb03da04540858117030a2a14550814d05d21c0434e8084800329143918ac90ba62b1c0128ec114ea07ec07681ed070e03bc75b8023022a042c08b8185150a2a84018814d009e288c53280010e021a7406680858b2e02142bd4025958e1c8c5648a45070e0e3475d8aa101f22b5c53a8357004a0a4c14d8661157d00961a18025144638f407680ef02a22a147048abb14ca16642fa8c94804b38f40128e509d830a4c1508abb15862b6e2198ada9d77) (ReplayFast.packedGroup 6 0x3cde2708ef99d1a0e24798415991d2233c11088d7041e178c0dc815912060cbc74e8a9482b3088410781590c8536ae77c8daa9e630ec41738f3105c9056629686050d0e16dc30183871b56197c0ac8eba9e6b10d424d41cd841e073477b4c99846e14cc0758dc11932376a00dc01b002a02f2799c50d1cb13cc612f83049933123c64c4f2f89020622778c2171de13cae79589049e5b137418a81c29e5723a478d88d69b1308946c44eb3837e3aca794cd070996342a793c30519f53c5e4b589a5041e3c5a792c5230c2507060e082009e47081409b49fb841e27ea790c4f50c253c2e785865e9e3f16dc77b4f1d9dee371c3304db9847e36e477b49fb9dee27ea466c3c70aad04361d9810c839b03640e645e38bc6233278dc20f1b15178e08488e90bc623a41098d8b120926e610f8225137116a62d482408bc702242f14f19993a07ea2f1c2410bc607da78bcd8b13713c561498304993b0ed464e4f13894e06ca788cd8b12ed0b361d382cc993b124c27985468a9b0ed42a6854b091a124c64e4f0f88aa104a786c0a91cab12c417c45eb89ea151a2d0c0090179071672a85eb0b4105ce0e281728ceb3664527463780a619d431b4f0b89c2367a784cd971dfd3c1e1ea8e589e0b08842cb4f03866a0c4418781c28287069c0a14f0181a6035c2c34eff84622a1277ec0a7018d066e08f812797aa049c6474197833607840cb4e2b9c561a12758ceb11b4d13de27b84ef14f13bee6d9865e9df3072432f4a578902125c2488a5709993bde10783a301b203d277ac08115b6031a777c217075216dc3438e89070e14f44e5808109023bba779c269066d295e0fd8a568d170ea406c868a9de33a246e38a4a949f08a45274159838e020424085fb02b2062a777cedd031a09ac134812c9cd339a404f4eed8b6a16dc6c78605048238544f04ca3807e328a6b8c0e3078a07646b880fc9d93082c2dccec9047107362dc81cc95a3006c00a8ad09dd713dc2094ee9803a003c04c4ee784aa093c1984edb934a3b6c4f04ee581122482771c2251a8929e625d8a78980b30145eb80c5174d3b8600f8011012d3b7e1e5823101f93b0e1188ec29dbb0ec4173838906713b6e11586709db30a0c15a41af894e02840d74ed7861a3b5612f8dee9b1336242ab4d939cd608c41e58d92893b10d424e455984560f1c28085589da70c341d8825f06613b466cb8bfd84522a1252fc3b114bd050e03d814297a72e2c5fe80c517a53b3e1da854d091a3262766c31507253b2e3d287a700452ade0ad8ab68b930e94243853e83cb17240f2416b82d608020bac5eb02e9189e31385ba826f089411f4135826e04d47244c1b845e306a764cda90cbd2ade2588ab69d8f022449c4cc187160df4199434d878a0d3263bc0a9018d16962d280ca96f32de46458cc1171d2de65bc814f02a231da622c3c7188932662988391013e0f5c22c8c989d7f2e44662814b191d2de65b6814d16f13ae622e84c09d17022c0794e89842e0b6a73dc2171b552fee09880a917f515f62bf857c9c6b08a471a8a849ce3399c734c1a503ed399e04f851f0ad1391e11883cb1c8e39aa71ac5c70b4e38ce05380c89b8b12046e24aab955607da715c22b1ca538561158d448b7b02042de4b61842e0ea45b04dad82622de26cdcd9b172129866d68b8494a7298451e80c514a538261e282310786038c7234a99845a2a6247bc217152a371c47b45bd8b7a0e1a6f4c3171d5d36461498468953312bc54c8d911cd536ee191853a9b5b2ddc0a68bbc9b47082c29d4cb7844a32da6cdcbd5018a2ffa67ac20914b933761048d8a996f3a7407a4b23950a029c5914cad8412088452e4ca59ce60b6a64ccdb51885015611b83d700a9296e5038a5b048131c60458d8283e707cc0c64c399592180a2cec2090b3930c610482da98370f1c6384bf584462a125f9c20b1b5d2fbe1bc838905cd2dee119868291ef292c47b4b618a7a371c1c34b438a6e059c1004a9987962a62598c58f01912cb610587e8964736ec2e3444980c6112258ec0e3078a08e46cc80fc95ff02047064af9845a03fa579c3a9042e2bcc07a4abf816e2afa532c0a5045a2992579cdc70cbd17ae2f585ba95b702840fb46298c52182a568c0bd03ed2b3605383c91b35061e23a8186829306dc5ff4055829201540fb4ac99b2e19b2563c3f71d112b0e0528dac95170acc54582b4957f02d4011449f893e023255dc21f047d1c9e3928727082511862868460949b0ec412f8a4d06612ade336822d1ccd189e31382cc8b1f163c305416b857a0afc0b54ab19b823264100403b807632b254ec221153903e602a80f89557015473b4aa19b72090254ec21f12912a6605280fe93f70b6c4fd4a9585b623da548c03d04e92a3e1818cfa951709841814a8980f605aa542c0a7079203fa540c3911d8a027a2b4c3d7046e15a253cc4bd082529d60b38e5694e7197c270833694cb0f1407f4a63844603fa52ec23d14b718142db82da94af129c33b4a55814e367223fc16708fd294630282408ba300ec2e84a4f81c60f1407e4a4d87120b7a525c4871cd129161d48e949487097c19b4a318c1e0ea46e38e94943f06240c6816303711f9e2f686028e4708bc66e47058a5e2fba320c2a10c811a261178c708cf7105c7284123884a048a01bc0371949058608881608aef)))) (q (q (ReplayFast.packedGroup 6 0x2141c7837d0a620c7c4f78489090e249457289e48c3b2b2c7ad84cb15962d1c28f861c964b2ca458fc5310a660fb42b94ae582f20b9a565c5370a662ace0d18eb8873f0e7c51a4a6f965612745654a2f829e2aca30ec08515d62c9459b8b45083e2f3430e8dd9006e29ba0fec1fd085e14dc29a811508d6104c0088de68c3f1b5c24386c283fb187c0fe83008c3f149c56e439f893a289216fc5370a62126a0fec38f06fa127479782e683170e3c1be82e100ce0b7a06ecaf5145a0a745854085810a328c7a940b995c62c2c14a8af4810b021405c8f61145e328c57340b9945e0a9c5728f4f08b62c9421d84cb01ba02e45904085945e289c1498a2d1e9e116c51b861f08763d8451981fd03de02141cf8f55031528be58f82a5054228ba58fcf61163e28ca7b0c115085e3c3a7afc435159d366629b853504a2366206ec5370a622b3c06e8ac481e716fc0794f5d87da2c2a787c5370a6a09447874f5b9eaa28da7acc4ad12b9387e1638e1e893b14dc298849c9eaf14dc29981829eab14dc29884cb146a12760bd849c9d370a9474d4b1f85462c7a7a9cf53145e2bdc14c8ae49ea73d4c513829d15bd3d4e14a82a314513d46554805315e93d3e29b8535022a093c21d84129e9b110c2228aa695db106420b8aec9e970bbc17e828a9e9310dc7724e43890e04a214bc419052e390a275c31f084613aa7a3c44508d13d1625787049e87088c1df8c4e956f02c455b4f41842a122409446578c0a182c2db86870c66195c32f4125806a10940924f3f9762354c14e8d3c9e5734f46a982771e553cf615e82e49e77041c05f4f3982f2187a1b2c34106c93cbe0bc803a9e57347414a8d3c807300e40924f278b6e3c6632982429c630d742af4a57877a295c7184f1787120dec1984f11879a34b2777c38107dd3bb61158447877a111a775c3b106613b961d58d9e9ce739ec73980fc9af7082c2448d7b0b2d3b6e2b585eb0722123478c4ecf846a158a763c4550511395e2468e569d77083c07a4e8b874e3a2a0cfc151033d152610c8548824700d409143f180a60fc2094c39b025138961048e249d6323b446d8e0910d13a7610980f69cd322541e188a89ccb39943ca835d0f2139961af83610f5d389674e80f69b870ef41df83b9119136de1de83bf0fc92be60528af89b47004c00480969b33118c2094a8b85ba2a2a667c1510296333a5cbcc27172d2ece1de8c4e974308246274b97972e2e845d94d7187120dec19a4a5794ae1a62223c44707b934fe1de8225189d347e1ef8d0b98960902668c2a51a2d32a61ce864c98f7082407b4c27984e347c14c8d3e97430a5c5d04c27853e0a946884c19841604da5f5c2ef05c52f06216827296ff273c045883e96e30ed416f4b3184123af207dc3bf01f52aae4d38a4f13b52a4669a8d4d053e2e9a547c43304d92a2e2198a9095132a24545814d02a22dfa545cb71029e31ea544cca91766052c6684a5b949e209252bc63307b9285e6d4824093f7082c6db8da2921f2cc4120490587720d22277c4ef1dd5136e11b84da8bd70ecc2f541c5811e122c0e24903876613c42a54901842e16dc34383871d76020479748f79b8614f206fc31504b1017e5f580c518310096084805f01be027c1c88459155608dc0d888f703ee14845bc8115120212ec05b82911e4e009454581fa92033b141fc812d0b43002c2d048fb8016002405d48f780be06e473481088a93125427985488e2b2f0473285468c6f02241118b2289b703ac2998dc11d9d096626d81c2833706fc1148d7082fb0f1c054863682af0ecc1984127840a36ba02fc05f133224144f08205024e055c0ac8a5a82af26644f08205142e090478e8ef10c0a18245088a070b6e1a1c2f08dab0cbe138452189f708ce018c0ab412780be26644828939023e3b1c0dd812680bf017c0cd817d02b2261c4bb822519e905f602f8997042e3c4202fc19b00be056410c8f17021a3bb44fd405f81be05f454782c31a06309c5c88f1b00be018c4e080d913a6096412f8ce482fb1c540cd8f171dda3c6c4ef8edb11ee083c16d8ef7075212040be8e2b1396274c79b853a91ef058c4ef820f1dee38541d48e2b13a61a4c29d84e11ddd1c560dc871491bb022c2d282da91af05345d4419b8336235c48782071e21235e78d819b92ee037c0dd89211dca066a438c479151107360df81cc8e2b13142568d0a83f31424189835281a30c5406881f907251c4e22f8e248e1f056c10685e48c6f12e4684453f842214fa2f1c6871495135e26b84fa81bf23a406f8871065f08246d7415984320cba06fc1591e56178c1eb88e904121c5438888d701be15ac4818f1d11ee23ec1d888dd043e08fc30286090d0e169c339865f1dea295c2708f3107120cd206fc1591e5623a4104870f11ae1c4c11a8191013e0e440d884a709fa2374480821f037e0f04758823901be180c30481f71bbe17dc2d380a105f6075c06480c7004e020c31b4607837e087c55d860703ad32966528a84952b0864276854a919f366455d4189843208020acc8e9119e088446b820f1e56178c0ac823f0c0a16dc3438a95031215ac481418991ae3bdc47d820f070e3aec32f80810902138476e826904d606e4096818882b3178c0ac82191206235c10788e9119e23dc3218f1d0c0a23ec2db8687070e3aec32f80810902) (ReplayFast.packedGroup 6 0x55a051c3d3014502e605c830483430a845d140c384a609541224085974e09441278d17053234d2010c021010a02e60d08251049e02e412380c307da0bac14a8b0481730684128824f01720fb41708295160d091e1288253049e09541b28f2b048b0fa41f28392810b02141238021028f051c128824f0489091e12380850042094469a8299174d091e12780851a2d09165ca8295173d051e151814683fb044408985e4810b3c54010c0850042060c3da8f1d0ea506a618d85fc8307060c1238021035209fc14b81fd04890a5e1f483eb1aa509fe008801f0306091c04c81a9052e0cc40fe85c304fe0b2c36182e105d636d416f83d10f5a3bfc37842eb96120fb459342e19eba2ca2165cf1d01161aca14bc183048e0084122c2450f4109fe12982550a822f5c1f18be2848b3bc4363402185c2091404283b10041091612782550665028e12882550d3902161d4824305960a5c0d48245049e19443298ddf0b6e1a1c1988e7b070e197c7608081010a138424086110c323b7434f86c70906020c1dd80a309ca1d1a051c423093e197478084a9014609fc17d42cb83520b2432985b70d0e0e1c1638ec085930ea4121429787520b241ee83b7052d0b260d4824f0ca60cc41f9429784a209541ee83b9077a1e8c34e87ac8043008400c8011003e0e7c76541a98342085c1d4802100320044127801f05d606a414b865304863b2c36982bb05b6022c16541a985d606a40d082c90f690bae0d481a103060ea412a82eb0cbe1a343198ed504861ed2175c1a903420ea427082eb0f6a090c32d859104821dda175c3b11dcd06a60d083a90a5a3c743a983bb07ba194432985b70d0e39ec32f831d064603542fe824f1a4e09441278d110816101417582ed1a46300425f84c30ab606a462e8d25198e112c1f842c985921e821f9c2970f410b2610b83a91c86292c2438371059106861f983ed07d206821f9c24f1a3a2b8c5708364848f0bf41d68246873f3bc4369436587ce0fac6da435b849e094415842978d0e29ca0c5c3d506a9060e0c58797075209440c183df07ba0a5c1db83b90f2234b43ca41838316093c32986870306197c27083370f220cc41828d16866316dc3438e7b064a197a170c24f04aa31e20c5c24f04aa0b843c683ad048e0fb40c58def0f21062e1d68247034207f45938b2903150b8677886c085bf14cc1e78db4852f0c641cd81831cca194c1ee83b71d6d091e129824f1d520b8424081ff81022d820fec31f06422bca0d0c24f15de2bc40c5c3e51b69060e34385b7049e197c73d84e106460cdc3c8414784a2093c14e8d0e828b34041a38c5680cb0314032408d842a12241cd853c810b107c19840698666359419a402d994600b202cc50f06a500ee2568b468067085c71e402d805a00ec0198afb0a4e2c1a019c0591ec200b458f8b34805b00ec019802d15be3d5c575402d806600b4034803b145101a629b8533030628da016c033007601a4580802d00762b045658aa71e9a053c01d808503422c0c0468af680d300cc02c8f57163e2d1a019c4cb007600cc57e849d158100ce7b08a6f0a6e14cc0c18033093a2cdc21f806915d22c841f98a6c811b0d6c6e78e1880d3127451a814f0bbe2aba019c115006601a47af8d9880d32a8c0a7839e80672af40198419010a2b4c21f8468806702143348dd9159e019c523803300d20b0c0fe405983161e3c01d8af51ec22c3c0468aa900b2132c58b81451589023601d8af503422c64571808d1ec22c3c29984cb028d02367b08b0f088a043c20c824704a2021429b838f0a6a07fc1c2837d022a1c4c2098b1b14d2116c269808d08e22c5a0d0c5350a6218720a3cdc9162d00ee0a3818b034200ec58785370a662b141b28b1309962c5c5598aa9029e28b201dc147031610bc16f842f052e051c13b80850a6e14d408a8b130c2a104c229845716363d443858a49007605e4562470b883e0cc43088e1d1cda2c2a30ac1471626185458b8297085e062c29988f50ba2292416384ad0f59185629b8451094714cc25f4435834a13121b2c5370a6210d40bd84a2852f051c57141a1828e2b8c14b842f11de06840a3818b010a045429285370a6a0df4298838b06722c6430a83250e16121c47e429791de06840a3818b06fa14c41c5829708720ce458c832506c90a5e0a38b0f11de107c0a3808511ea174452483311bb219a414b48f5828e2b12477c14703161e3e29b85311e6a2c4a385c70b08d6104a30ac8ef063e2c2a1b2c8fd090e23d2198c0331c3d07f629b85311e69068653481478a6a14c430e86150886051c592808515da068423486671c3a327c53b41a1964a0e2c1be83310c2a051c0fe8277010a06841b2831f147118560fe8ae7028e2c9413b8085198229ac1908365856623ba0a3c5350a6218740fe814715ce28cc5928085165e0c7c31e86151c020d9453d4147828e289c0a78aa5157a2b2c24e8aeb09962ba20a3c5350a62051c30ec439198213ea0a3cb250c3a1274298853314ce19040a38adc8c3b2c941c5837d066207f413b82b308860924042861d15aa2b3c298831f0f1e27bc51284190c7a2b7424186110a3e19742698ad88c3b2c941c5837d066207f413b82b3010a14cc30e8b39146a0c7c0a789f1155e2b2c2568b368c3b2c941c5837d066207f413b82b30c3a24945178a38924b)) (q (ReplayFast.packedGroup 6 0x13601685370a66116c260819101362c3c0598a3b143a28645108441083601340a6812a816702cc20d81510172199c2638185155102e67a3846908822ad2059c02d15062a5c54d814f030a38a433d409b961e28b41538b0a800b001422e8537094500165628df3000a2bd41788b16810b0ea47124039805a2a8c543814b144900de2938020806312c42568962805312c47ac402180422c1c0148b35165229c40168a9f00622bc42138295006e184470e8a3f179a14845a64031802200845838029166a00c42168521169a00b454f85370a6a0e141c58b2906a60cfc01c87930826115c029cab9029628fa018c031007300845838b29053a28fa018c029166a008458380310a422d3419f8b288063008401c88f08053008458383850a660e2c594829b00522d1c0188b4d06a60cfc25689f2806300b454f803102a228fa018c021160e00c45944039870a0e2c1aa40318536110c0168a9f0836146c2348b4b0cd2173c0918a70805300845838b290536110c0168a9f0a6a14cc0148ab908ba00e428d8515147e2d2c19e8151006239743254039802214d429b8021160e2ca40148ab91c5e117408b829b08ca0e141c58b4d06a60cfc29484ef086e27ac578832114e100a614d802d153e106c0a6805300522d347288e5d1cd900a6029802d153e053414d844308363d1c3338e1d005100860168a9f0136008459a814d010900865388021169a00b454f837d0a620e2c22a8525169607240598af106720c944c787451e1e10a459f8b2909a6109427586790b12122401c40b3802229c40168a9f1696072429b853506fa0e2c216841316520cd4191874481372ca40108b4d070a0e2c04d8af114fe0d5c1a186211572074c4d582a3147d026e010809b08c611545a68b35157229fc1a181d30b3629c204dc021169a00b454f83850716026c59a841b0166394433384c714fe0d5c7258621157102ce04d8b35054e28fa04dc5370a6a10b40598df68043008451f8b2914fe00b454f802b054e0544022806b1c9e19ac20d8f47010b37cc55c402988b214d42998515067a0a0414d80218a422cd2008c0110052021405c8603013604dc01040b9813602e4010c09b00421bfc111801100520ca41284021872a062c010814701861efa0c5c18b013600841dc831d028f051c0c542518136084e104839d189d062e04d810700520e7410980c307c6062c1128ba0831700a43e087bb06ba0f7c32985b70315084e083821283170e7413f409b81361e2c1288255002200a41ce83bd07ba04243288d8f03161dec1e1875c8137084c04d82e085bf0e742bc8c4b026d026e198809b05bd102e1e78560826f082409b4405877a1a221fec22f1e890fce1de83dc87e329840a5815119b50f8e1de83b90f810e7e11784b901523112178c2f114b10e56008802886cb08ac382427f84fe1eea1adc8f71cd50b7e1d782de8663102c20284bf0022084e0428028838b084c0e24329877a0efc37f42ed8416292a174c205119e293a127c39d05d1028e2f18604810b02140a3839d0146093c3d787770772060a127c0a3049e1dec5508ef70e95093e194835d049e1cf406c8c2a849f0ee41ce81839a160f72042c02101461efc042835d05da1e12042c02107b2093c12a87b91bde0084042879b04a2093c0c1431d810a1e6c12a831c8653008404280a304aa15ac3df87850f360ee4176835d0f720c76120860b0c66174c76a87a885db008405187bf077208241ce8e13043e1d9a174c2091e850b9e10c8dda859708dc0d842539bbe129c17c420d815232a20c1c3030561030e1288255031502ee77b8d59065100a6014840b080a0ff4129840f049e1e0410480210f8e1b4c12086050b6e03d407882db072a020404487a705ce126439340b99b1e3b8a014c2cb028e1ed406c8752803f34246ef85b48033194c3438660802302e41f68011003e0ebc00c81ed1bb6120401486a8803302e4061801e8023007c05c80bb05fa0fb400c80110186373452940c38a62030a008c531002238dc06140bb8172007c1d78085060215c40a381590f221d0438f80bb0f3e0b7c77080d90112290205dc741041a362c3b740b9803e15c42058405003e00ec25f83af010a0fbc1e880b906b61e7c36086ed095a02ea01dc3af079e15b41f7401f803e02140c186d6803f00ec2b7808500760ba41e7840b07fa004400f83ef075a126c04c82ed0f361e34243808b17b50bb601d808506b60ba6299801907da030c6e680eb05d21e6c37682170792029c6ce876e85d3004400f82fd0132294a01dc0850076102c20284bf03061f3c2568b1705d102ee0538c088077102c20284bf07fa0fb401d849b05fa0bb43cf80eb095a2d1c061403b87d20f942058405097e00ec06180eb16220bb407580ba85db0bb417e879f01821bb201dc3ed0816101425f831d05fa00ec3cf431d8816101425f83ed063a1f3c3d68487167d0c761f6803a85d32c541b28d5a8177007c00c80bb04a6095430f831d0de21eb405382e8863b121c3e786fb06370aec2568231014e3112176c2fd0d8105160a28ce685d70f341aa42e180421e12165c0210f8d0a5e1e683ee8207145c04f40b98032007c0814085852602e4042427f8eae036475d4247984e0a7415382a31a2509161e9839282af0a5414d8b98828f13d40ab4085828e02120abc24f04aa) (q (ReplayFast.packedGroup 6 0x30e2b680c2831314c40c44097835e3af200bc2091a7d000602885310002086400b8c951b81005e10e80970002086408c8115088208cc00b8239031a120424c844908ea10d467a872c88eb33d43d544498f0e1cac21ac3bd0e4508e600084351e4a3ba200bc051012e1f243a7877d040a08e43018d8f002d08ee1028c4e812f000410c843f08810006007801d012e00020d2c117022a3afa00bcc1b0e5d0006000805104fe112474f8441000208241ce8117002e045400e8d3f0e52027c0fb80bd034a3afc3804133836e2f52000c449084e11040008237026500060288725000201442988c951b82150c2a2823b07463be43d84473877a0894109444980a21df474f871c86530e8c06c83288883014408440018376000212ac20f05b5000600b800100a214c408b811908ea042412a87110e0e1c043848ca9014211040f381ab08921c0a220cdc1087e087438887070e021c2438c820707322eca20ec22504421cd20b7c3cf0acd054e6388c30826715c43be87c91e361d3a051c0a30e75042e27384e507e9028e02280510e9e1d5439b821f073a08242dc8abb0066389427086050c161204040863301461d0c1d88edd04be0c9439f874906be157a051c20901462aea022c209093e01143db87551dee16dc302849d0479011602287450e6e087c104823d0776195a022c115008a3c74350852d073a082408b810b0d8a1d7c10f8abb037e00cc7128d870c06181404380830bf616dc343870d08e636046d580d302663202022cf1d0d4214b41ce8209022e042c08a85270e1a1d7c10f8abb037e00cc2dc8e250c06181430485fb083a13942db86870bc205bc03a84731b0236ac01780d30266181c759815318fa01142208e48826704c4099857c893f01443e1874f1e3a1ec224ec21f0ec9126e2708ee488eb0224045872088e315bc0d84469844635ea22eca170c1d02ee18580ba835f180c6cb8d8f035d112e0a68a20887f03ac21f41af9d8606bc73544498442167221fc533046e3702213c241073a109630586330485095608b811517a22d3c0a58bca823f082c5258d8b0f55014608f80510d621b5421286bb0d6a06fc34586c504aa180c6cb8a4f0d960cce1e6844884ab084475e4051820e109c21f820b0a5a101c08b810b002e112c370869b0dc60ea40df821f0d1608e437986030c0a18242fd85b70b4e39ec1c38a451d12035c06980810106095419986eb1bee01442c186dd00c6032419880a908e60582225c42717e610fa224c3ab061a367c28d8356887f109c08f8755020e081437c8765044608e47688602884f047c3c1873b0422041c37387070eb206fc114868b0eea029c1e48a85194a170c3b885b7070e020419984490ed5105e20b86e6884b041c351441781821e1a12ac1070ddd049e17e83ee823f105c2b8840707fe041c21a811f0dce1a8c10786dd0dc6087c11c86050b6e3bdc61886f30dde04342f5833304aa109208fc417023e049c2134435801e007404b81591dd1109e10284350d5635dc21386b4886b0f241118571156e08e46c586ad0c061b646cb823501fa1ad40d880e30d95049e0938416884f138427a81cd0d89049e093811e884b11bc08b811516f1047e2b8800f022a007435d820f0e0e1d641148bfd194a170c3b885b702b2107c04b871d021a17ac08f808904aa2f2a211cc37151a325a20fcef70ee9106627a8d9e882f105c08386e0882f15c439d86b10446082420b871b02b229743a14417820e1b8431b86b088270f4c799440f819216ac1ee43e382ae2e4a04cc01300120262199c3ab04be37941c48332803f007c16d4395878209e417d416982d2395a1c2c50b097a3b3a1bec31506ad0d9e289851101710ce61df8af88663082c6eb4329841232da192c6871e15032e2c780ca864313d4772431d8d0e36cc29d40c3879e0ebc2b280c30acd02ee1d180d901750bc6015814b008e175c73042e183da05dc04b427f804a1b3a12ac17f0375094620c8047029e3a6c6798f4684772a8474a41fb84322a542a48ddb091e02e2061c4591bb611d4061406580ae37f2021c47508b602e2013c043004e01920e8c20b1d7900460088eda839f00444814193802213ba0c5c0110a9906160088a7882cb004427b414780222afa09ec011156104ae00881fa824700440b240db802213c2061c011188502e600884128047004401140b39bee1004160409b87a614342b0404d93f2260c78e89f0806f22cc4478f1d11590086024829d06cd00160108b1f004202e40028523016500165168021000a026c05c80dd1552011c01680371e8e19ac727851f01b62a6a01bc0b9000a026c51680dd155200dc3348f46806f013401b80b9000a2aa4222810f02461612026c005013602e451680dd01862aa40e884450a6214cc3ce879908d21db4333820b0476131c30181851b1e306a01bc021000a00dc026809b017228b406e80c31552073c0e884450a5614c429984d309fe11a44fc86670a46131c5a089c5030a064c1058e230475048e0108005006e013404d80b9145a0374554853311e611142348667098e061425a8b1681bb00b40a781511505030e51680b90136030c0028aa8818700b40238071083604f205cc037161d026e01b809a809b2b1429985230a3e10d402640b3805a106c20b8a96809b14cc02680dd098a064458780b31459) (ReplayFast.packedGroup 6 0x226a234c60f1b52165a12ec3c904b9104610c80c284bb12c4058866d0b8234220f6c4810ac102be12e8859015e07b2203c159031e184a12ec39d0486196c2c882411071092678f8652815f20e41048223080e02bc10c82491c7214443f88810815f0f2442d883904462cb42038223042e05b436480ff01fa02ac057825d005f16dc343802e880f20e41118407100a09242cb86050c1216dc33984111022093c42c856d02de129c25d84bd103a3bdc4288de30ac1104655b8804880f201442d883904970ea4234402f822a085c1d48e7b01ee292c066802f1b61092642e8cdd107107b608387e0822b07b4050811483db07b40fb8406822b0454124824b1bd90f4e22f8554849b069478341ed822a09341dd878904120e740f681e3189d07b608a839d07761042000c3d303ce07b42b38eaf0001151e1e9830d076614c42a38ddb09f2079c0f680011d5a159a208c4110ca60f722bcc43704d9101e2038108849b04541ce824d04963aac78c4561876602e42a345558522122602b81f685eb143c284804e822b101c3bf811519ba1f2a08ac4070efe101c10481150dee088c75e86031b2e122208ac407022a1ef41e08249049607dc05082410c520bd2244ca850da110fe1048b1c86eb3714304411586ea101c08a856b0f890dd6203850d07a615943bf83910dee08d456b873083a30c341eb8356822b101c08a877f042e0ea4296824d049607442b4850d0f7a10fc3b141d1894e101c3a88f1d0f660ea4296824d0492092c20987bd07820dd208ac4070dee101c0e8877e80fb07dc178805700fa045405e4215891208522a6c2370d0515162708612893b15cc0124407880e041c35e86e9093a1d6a1bac3750bfd14f60e9859a893f0af4027449d8452127224dc6870936197a220c3430aa9101e08382490496101c35282230792127c22086db079e15bc11a8e750d6e06c4253853d0d991106124824b0881101e124824b080e15341e7856f0a8a1b941048abb0c06377c2b083c10dea026c0d884a7046a0bdc05486de8ac3092412582f505e602a42538e750dbd153e1448dfd07ee0024138449f893e1aba2a6c6fd0a8b088c24e454388be0a322a0c26f04da00246c2453d85e61704527449f8162127a0fac1f503da030a288c2350185130e2568d88887f0f0410f843e880f08946a28631098507fe12f840709c2293478b848103fe37ea261c3c70492092c25682f2893f092412583c91b4203fa24ec3c90492092c0538da11509110677184ad19410dd62c682f2824f0eb409341d187520934125852d07920dd42c881d0887f18341ba4425879e15bc1f742f187aa34b20eec1d305e10666054822107760664627824303ba398c328441f822a04121cfc3fd06da0e7a20ec367082f374c12a4411849609342f3440d842e04a2203c3b10cbe1a342de8c2087ff123402743f385aa2a3a1f8c221189d0d9e1cc83f285c3184c2b9427f82c606ca0fdc56f0815073e08388b48233121c08c400180021102021c001008506960008366832700040fd40c38002030a008c0010021062e0008f0e830b00040e741658002064a0a3c001031504ae0008184822f00040b241158002051a06dc001025502e600080da809f000405c40238002008a01fc04f1cdd003e01f8da4800306940008115022e003c2938b78834b000400781a480df0cfc6764035864600d40374051840a34fa022c50d0ad1000638380010e2e003c08a804512022942022c0510e220114380400180021a9a09ecb73027a335c0a58bb8827b05440a68b80823f30e4321411b99aa32bc0a58bb682330e9419840a396a605c45e1405387e22984640814f1969011674f86a6801f003c08c813d084e1e0a00ec4250481003e02286bb001e047c0228416801f103411980eb023204f408f804507360f6408b85730f0e1c1c1de83dd0ca6003c6e080530939003e34385b70376047c0228787023204f41ec840d04660e6c007811b003a080c0f782e102fe14ec05185111e6e107a0bbc3bb1e81047e022811f087e1aec09e840d046a14cc1ec800f0236007417081bb0e7605fc7788f1d05921dc43ba865307623cc434383891df5047e708813c808b046409e817707b2090430285b70d0e0e1c32f8ec10102138424080451ae23cc408f4177881a04f41ec8e71021104f62068119080e0ffc208811b04fe01442b98c950efa1b3c3e18533046a082c09e849f04363bc40bb817f0ec21e9410f83b11e6216e41c48db284ff014413f440d82321034028857304fe130c20e853d0e661f34257c4af073a1c1229ec41d0a57082c11f860b0c660b22261c40d0f0e130c3958513845e0e6c7a2440d80a21032261c1190f051036084840d080e130c7334511842e0ea435d877105b616dc32983f300a21df20b7c23502dd046608c811b00a206ec0dc8c95021213fe119818889ef0b6c5044141876a153a03bc07702821582278c571192113be154828c80df033403744eb87023b5210ac215142e14f2260c3d30a1a15ac11a856482af0a740ab429787560a5a20cc3b308310df61ea837c89730eac62041258392049225ac49114e912a60168a1c894700b4549449d805a2a7a09ac10f026911d61078daa8893086464c444187a60d9c2b244358ad604320ccc22106d60db417c81990c6a07743064239814e0be20d7cac90ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x37c1aa4315851a100c287837d03850c1e1ce85bd0b7507e62b582ca809b0f64182844f0ae6354c1ec8305089e15cc02683d5060e0d640fc83550a1e0dd41bc8389062a0b9404a82391e7e00a2183c3d9060a113c2b983d50bd2005400480570d0608e45d8821d0052018c295836111f901361ce83d9060a113c2b983070bc608cc34180b70bd20d6427e8f3f14ae01322f4cdf70baa100c1fb850f09f614a22f1c3d90ae60e7401485bd86c216f4028849681b3095475d80d9138d17364e7825512f516f64c28cad128116ee00b84da8b27205441b8f1d1079163e4e385e313a916264b989d5070e11d42c4458b937a25bc78e89c28ac3275c2b0897a8b1301c40408bea8ac33c744f145498a92215a2aac5211aae0a9c5d84173882615cc10c8172860f0f64183454990463c7443141cd839a20c228bc0ed1d990b86286851705c1136e4e2895d195a27a224bc9ff13ae32b44b0444f8a1a113a091c1230126008a24ac20507e112461fb8274860f0c1c6a9446b97ba2ebc0628c0a889f0d642b485cd03ed107e1bc8d8c86eb125c248804e8247048c01142f599460aca014c4c50052356a129c46b08da013a11cc233083d072e189835682e73c1c0b9858a838b02cc1c941bd976230340628bde82cb0c340b282f5031b09a4775412382461a02097c12f1e2505ce24a848f05e905261fe894c822b25c40be893c803f083c6524003822a02bc0c680030412163a001c18d022a007c0018031079e15b40ac814902e639d425e84a7097609041ba856082e702bc08a818d003e00c4001856d02b20f3c0a48e75094e090430186051b2e377c2db81730b2a3a5445e836d06d608e20b9c87f044605ca0a4c149015d05ce542887e829302fc2278148822b000c0578555003e000c01880af079e15b40ac891f0112041c4528b230792029c77e821d0c9a168c2b3836d04a5007e00f8003015e04540de8cdd1405045600f80af0006045410481071b5e22e208ac031000615b41e7801f015e05cc2888e750432129c61881530b7619cc0838615022906f667a81070bfd05ce057801f02e616f467a4173803e00c400183af015e05cc224858919e905ce0db8592803f000c01880af139205cc0c688a5014e0c6c4ee83cf0ada144473a8203094e007a0c6c107000505ce4a8817313920974452417392a202bc4e48003006205cc0be89dc82e70ebc2b68449038a247a0adc54901b5047606d8ece800f16dc6184003800627644c982050c96000c0578031000e24d404489d9048218242d38efd018e2b6c46240fb8bd20814110815b02e61c3a003c9d91326081401282190ad62854112823f19ea181450085b709323bdc2c58a0a8007000c01880af000e03ec74f866681f7086408e84990b1611cc4ca839d1e4e03ea08ec39d002e0e743068a0281f73bdc5064007800600c40578ea5073a3a641ee891f0ca608642db8007139212642c589d11dee25d2003c007015d000e21380af0c3a000c26d4007873a090c32985b70c59000e0188219073a1de405785310486194432986551b2e16dc2f985a70c5a272424c8613023a22940538a8517fa3bf471980fb03b6020c043800301ea0334003411d82c608d407582011dea06f42708163031a04744ba820f039518b612a897489b7109c057861d073a254405780310c8e08642b5809f09b6129c4e483bb0152090c3168d088cd315ac2a48193152a04ac2858ece81d315ac0c9400781d216c4003466788e624da32ec5070255195e2588e408c97362c50a4649892a123c027464792a2229419cc39d0671185624584cc806300c44ed8031015e185419788c68c2b041c30a4629841e03da30ac0311426109c4ed460d9e4e30c2303c48117dd0456053887e806318540188115015e155410580af020e163e2ff823f0c06365c6c586068aab277408380c111490456057856f02de129c083858f0aaa0ea408a820b047e27ec30186091b2e19cc2678a850c52119c437458f9346085c4528229194a38d44e485b9137e018c4734031815e191c324858f0c061854083858900621832324c6470c2a02bc4ee89511532041c45246478c2a15bc0578107017e113c0dc8bfe8c2b192430a8647043e26d2323c0af0752264c105823f13f60cc478e8cf50c8d18a62708629148622ba324c61f0c29191e500860509c2282c24085b7070e18c60408ef88b1308942c44629912213a445e461f9a160b220ebc13503ad164e057809d0b262f522ebc5830bad187674f891e8c2b18544ec839b12ea0eec1218f1d081a194c4e884810b6e1a1c1c386198cbe020479b45e38c320d9a2bfc57f0bc5113e053844e8c33194c2db8e888b27022c044892e86730efc2c983388c2b02bc77889c88c23088c105823f1e12180a306cd971b1e2334303ca85119117fe112822311910456105823f0c0618146cb8687149604522aac2230aa9045654288b88217045408545fd822a3c0209ac1150269001e08a80068b0f04542c34575822a15d22f1c1150c8d175e08a864887eb04541fa45c1822a19722c1c1150b0515ee08a857a8b7b088c1108886803f0f2400f453f874213a429f45b9875a0bf421245ab9b060e1a2cdc3ed1a4d163e3218c1912c516261108962833312c40cc417d82fa18c460d458581023cc2082cb43020a15f600d81c2842308447214555843e) (ReplayFast.packedGroup 6 0x14340a182d9122107e62c38003077238c432985b71dee07e22c3c0031a1638c22b1c5630b1e161c239858a8b1f158c40188571c1620da2c5ce9f1239161e74f89328ac70e5c2b18165102a3a7c48441f9800620540fc89088ac7158c11283bd072e2e822b1caa11dee208c2ca891283c30784491455993b6038c4d345559d3220c207ac2170b6e1a1c6dd80f48a03155441744ff81b208fa27cc08b011221ea26ec35f15210f8e4e783c3133d091e6338d5f0686354a0d0cc5b1a060d0c6864157972e0f8c1238157034110566a98c67068234f2202c3791af10fee683836586ca2e42037cd0300de343207dc30d01d60ec412282bd01f50fd61fd83f70a290b6e1cd839711810b1e16d89ba835f0e740d742c586ba0c2c06a84e30a5e161c482850307e9077e2db82c7058a03dc0ef85e6841b3844046c20d011a24f204fc3d701d6027a106c08d102a083425983b9080904e609c8196880b0e741ee86550ce6169c3288ddf0bda02a42588c77081e065c26784cd05f6021c20a83f1829e193a106c08d102a023410641c389ba070a1dac08b01122432082c0eb020a2a02106c20d12110e3e1e98c870ad109361c38ec10102181a103c0a905f107e61ae8ea082d70e3c0b540fb84d2093204fc56b076a03ec64e809f0722036c2d98de883330e7400b8966811b02342598199077213e4109419987e212ca046c08d0332202c11087f91e0a180c3058d8f0c66101441181f9000638c42ce881b002220620ccc08d0332241c103800307723a62223c501088d023604684b307e2250c6ea84f9843e24ea046c4f90ff22084405808d1b523c1227cc199128628c448343f1877208241ce83f0840f081c0fc8d8b128913a611184e889db39e41fb8dca893f120457f40ff840a14b411f860503fa180c6cb845d079203f407f804b8156012c01742e385c63834134849e89870a345d344bd813e14742b4448d84360802146c28d0ab910d65d48a9105362e7a200cbb51ac2053c669436f8b662b1c27d418d8462038c280867f0ab103ee2b58c9d086a13d42f581e903ce2fc424680db009e158c228852881e316dc74e80f106de03ea0b4c4f90319051e2f78e40823b08d42b58c9d023a051c0f483a5025605a402743a58ad613b45f8411d880212f408e42bb8576162a1adc217090e0e941ad43cb8796082426144e9841236e20adc56b02b507561ac841f0086376a0adc2350cd20ddc73a85650976056a0afc30d09fd04d610b84e91dee371c2e44113842e14b40df80d309ca139c2f281d502be04d2088c111022617ea1adc4ad06b5162e1e08e82863b085c18e448b874e122c04786270cc91626138800b001202ca2aecd191a9a0a8c5d443e3972e091c1f14555949e02ba2a9c56f1d21150e28681fa8a5f09ec13e85d685b7199448c40f381e618e20edc1db05b50d1629782bb095a154c17983450bcd14ae2568e4689ff0ecc75a854681db122c07644df840e08143fc41e19c2a2452076c2070b3a078407644db8626137a264c08f0fa512de28b802282eb374c2ae40ed8cca023c0ba40d181da034221fc229087d113e264844e82b715ac0ad40d984460362259c0290005129611082250446222a04dc56b0135125e04787fc889f38ec02143df841e12921bec51f06b10946152825086af147c1ab436582a2323a17ac2f500a50d861cc83fc83bb17c44094187889a07720b3c167030d0916299824485070a0c2298358864b0c4c0da430780361a0a17fcbad06462d5a178c4cb19bd0b861fb8c3485b30e341c58f2d04010a3615382a1172902c615d80b105b106be0d782428353143c141835881b3089410f889c805300a406c839d084e20540b288371dae20d440a88370776083c20c8e43107905967938ef681b300a421381a901b205941ce82430ca2194c6cb85b704aa3b5c4508bfd133d059601480d9061a06a421383bb073a090c32886531b1e377c2db82551dae244427e8165133e397c2e640d98352109c06c839d048619443298d970b6e3bdc0a48bfd1341036621381a9077605b41ce820f048619443298ddf0b6e1a1c75d8ef701b203dc3b9808302ca05cc06f89d5073e14ec27284e7038e2684297822b06ca17ec25984b70afd06a6213839d07760f743288d97035222345fe89688353109c1ce83bb07ba19446ef8d8f02ca25ec70a896883130e741dd82db01160aec74581df0352385a0b9cf2502b105962a680a10a1a15a41ac84a704ee0bea014c3d900520e74213881507760f7432985b71dee20dc343820f083220f423a853b064a13841d8833705fe186c038414991463bdc446402987b200a408441159e0e143c0b240df93ae3bdc4bd404d87aa24442a1835480530f64182804d061a05cc1658d5312220bc42878555051a2dec014404d87b20c1402682e103f20c1c1ef80df0ca616dc0c485cd073a052412a8114860f0f64182804d05c207e40c480df060d06260c48158860f0e741838361092e0ff44a7430789b60e7c4a542e187b20e742c5844f0ae615841de83dd1aa6194c1b085b70d0e163c4ea858909021032026c04d03f20f6418282e102b2354c06f830685c301341ec830505c2037c0dc8cee862b058c27f42e1809a07e41ec830501be0c1c0c4c61309320ed4170838316e20b9404a8d9481bf0f54075816304661a0c0c4831506b2)) (q (ReplayFast.packedGroup 6 0x347c103839d011e0ee41ed86530b6e037a05ac08f016e26ca046c08f114239a45f6836680fb088c1dc823a803338244124007840e001c2398177000f00641dc80b5011e255c4098183002206641ce824302d6194c003895e803301f405a8019011a023c05b896082ef02d41de839d07ba19446c783c3128d01f605a839d077a006404683dd0ca616dc028807c816b02d411784ae82d7023c1ec84068177377c72a40b58032023405a80bb0442040a05dc0b50032023429c816a816b02d400c808d002202ec11084b3077205d61ce823a817702ec008808f07b2101c4f140bb8032023400884b3011e278c2a281d6816b0064046839d002212cc1dc8495002212cc1dc8019011a00a60478b7f073a3a5c3144019840e02ec1dc8019005202d41ec8177073a0ff41ee820d1112194c20685b70d0e120430c8628817702d40478893011e02d41ce83b9038622a200cc207016a05d405d82db07fa08344448019110902ee05a81af005205d4008861309c20e7c10680bb110905d61dc808f1186224c1ae81748053023c0148dc3035e02d40ee88bb0ba6196c2c8808f048222a20eec39f041a107444141c3811e129411d41c184aa22ea0d7c207011e02d43ea87e5035e144c3f141af816a023c6db87d50fca1a2434c86331c621f7c1b087dd02ef3c8400840b582ee030405a41a78b6e083c75d81fd0bf902d61ce80b5067205de0d7839d011e077205ac20d077e023c05a823b12ad05a652d87d8811f0e7400e808e825320846188988811f023c0948979102a05a41dd82c902ee194432989090c7616dc34384b3081a0e1c32f8e7b090212142418081010e020c270808f12f21ce41ec8969034e3be44b941a787760d7418582c504fa03941a54169811e3bc44b84129825204740478815005225c44ba839907720f743288653011616dc31281891d4e385c4b9825703be0ecc6f84129841a023e213808e8207069c164408f80223844082808f02d6023c00884b307720f5c1088103049a0044259808f00320414107839d077205a43b982c90252194432984850906377c2db86871d7618a429d80d701a6020c272852f03ee028417d84a71ccd040e00884b3011e00641ce83b907b20c0c4e383dd0206194c2db868708ea070c038416b841e0e740e0801109660ee41ec816b076204a412283dc82d7004425983b9042208e40b5894c8383004425983b902d207040b5c2c9015212c409486510caa16ac20784850bda377c3398087032e0bec1f884ce811f0044082839d09660f5c41e8243011e194432986551bbe16dc2d3867304aa27340b58955049b040c08a416b87620f5c0758533015212c40b5839504be270a082c2370ad608640ad83910a0e0412124c50301ca175a0eac1d50fbd091632984810b6e0c7431483890b0908e641e8211106905a641e8019106d03ee55588a681730f5c0758533061a297c0b482bd034a03ec2b48e871e2e116c05c421b84aa267a014c0290021060e1cd8182840f12cc008416b896231dc0b584cd01020ae42408bef072504161eb81048227089c089417582ea3bda100c08b123507965fe8bf513510786544834316ba30ec0a78c3283af02ec4eb409f85962b4404f41d5815222120e8cd830c51070e65183368287081455d409b836207c40a181e70a1a026c0ea841f09e6152a05dc35d0175023e4ea808f12f107061068f1d129d06de704899e834f083c62640f5875203d20b5c3bb040d02d611180b482cb03ac18a41438a12136a067c0cf038504ae11381d6817b097c1ee86530b6e1a1c126831c816f09247184019803238c205ac231045a255a047c39d02c901f61068ef7129d00460088e1080f7023c3fd401b837e079452740179b2e363c2208ede802302d400b823707ae14cc0a180eb002215341868355060e16840e8805700fa096405e824500f60ecc24640118006006c00880b5002e0f6418184a1036e33bc67d80b70ab633e41a18c54816f12f434a40b58286005c209801107b20c0c0b580b70286006c10d801700060e3c0f080b7016a08dc29980eb1d46399c1338265034e008c0e0812a8207040c08b856883c30ee4008839d07ba1054329865b0a4e164426e85b704820b1a00dc011002e050c1ec8303003505ae0fb80168037104c2b5800307220f4c20a401183c2004400d407999da340c1a08c5a80370f640a1801700f2086c11b853301d607dc00d85a11c7e09640b5820110e23cc20f0c017028605060a083d7022a040e08b810282830ec42b48117066e0cd4134830f025500460a18011002d04561d88335066e0c44135823880f315a410d82370a6603ac27685b300f215f40fb4079840205ac03c8f30802f050c0f0800307aa396427e8115073a0ef47768016809b0c341ea83551cb2117c075853114be0af405c8ed31dd601340da868303ce050208ac115072e3a7c1dd82d8822b050c0f08003076203ac1ea830d06aa396408a8537057a0d421cbc427107d0b661ce88091262244c20b83dc83c30ee40f0801683f3117c7494017873a07e416c839d1d32005c48a42d9802e20920fcc555122d07861dc81f9073a3a641ee86510cb6363c2c8824103c107e61ce83b907ba194432d8d8f0b220f0c120883e8287050c213891d0286109c74f883682870e5c0a181650119050e0fc85630a9a130410d823708c2) (q (ReplayFast.packedGroup 6 0x440fe8539059201340d781fd00223c940ba81f7051a084c12a81d6842716d46c7830e83fb0a340fe80071de207dc0a080ba8403022410041859786132c5e2415f89260ffa063c5b71dee08e205dc1d704263c740fe404d851a022402681830152031c32685a306da0dac05d404d80220a3451882c9030a084c24581f7009a000c1e0828d002205d40c784ad0486385434986970b6e163474a836d05e6290c0af418580220a3451881fd0b2a16d42b58d8f061e05d2026c233051a28c40fe81d70d0602840c281f70c9a01341d18212864f0f3405a4323982a05445fc431580e2333c46b8b7c862310d454882a7053a34da0f9c1e703e507ee1448ca708b607ea086c57102190c3e70a8242860f38ac307422d85fa02d20a3c22d014a051c5324303999a31441a38ce085bf23ac4698f1d11c9074659d8a22834b0624243826a830b022c1d381d082bf09e40f1407d82ee01f407e412586460494702826680030c341d78531079a07d42a3815f072611dc00081a5030a102c22d85ae800f001c24e4025800e009216dc00713710b660038a9c8597001c32042c9800e3782163c00710590b160038a04851b001c41d426b800e212a133c00706c50976003836884b3001c4a4424f800e25aa126c007135d091600389ac8487001c4d2423b800e26da11cc00713d908be00388be8437001c4d84213800e274a108c007141d08360038a10840f001c45841fd800e277a0fbc0071395078e00389c083bf001c3a641dd800e261a0edc0071319075e0038976838f001c4cb41c1800e26620dbc007100d06be00389208333001c4744189800e217a0c1c00712a505de00389f482eb001c4f0416f800e281a0b5c00710c1059600389648273001c49c4137800e27da08ac00713cd040e003884281fb001c4bf40fb800e256a05ec007124d02161128084816f001c07e89c3017a276c453883d13be029c07d8395096202dc4aa40fb817a18d42e580fa81fb001c45380bd13b60f1441e89df05fa273412e80a712aa03f468480b787da02da07ec83d0c5e18d42db85cb01cf076c54240bd800e229c41e89df01ce270c17e89cd04ba029c1e48955017a02dc68489a70c6a172c5fe40e7800e039c45389df107a03042a989e281cf001c453883d13be25540528a9913c602fc1e4866d0962171c2c686730ade0bec267829b182102f600383ed13bd02de00389df094e12b40b789e2816b0ebc2b883ee815b14d429b804e8123022404588ca804311b4046856f0372340c0488007055a2e44676852100423432048c56f19f502362b7808d011d00a61d78028811f08d430b408d8cba3a0203ac3a9041614b45988e251d9200cc301860509ca139c24184870bda04442db8e7b01a6035c0e385fb00ea02442cf85750aee170405684ab0271012e02580fc80fb001c78e89ec80d70b5c23e405189860a34668855c803b001c40f801d10bd00a62b88192803b19844294017852601aa008c007004a20ea003c0170022081c1dc839b000e0f743288d8f0039005e10383b9000e023c4bd8213043e25b2008c007002201f410383b9073a005c1ee865100a2194a008c207077200441ce8017000e3a5c014407d88e625e2028cddf1b1e081c1dc8011073a001c0b58473068a25c2014c08f1046266c4bd8c3102d6262a00ec3c30051005e00b800700a20074239897280a3005c1ce83bd07b619446c782070786001c014c47312d100761ae8206802f001c04788231322005c4cd8a31122612cc1ae8d1f12f5005e1ce8007011e2644008820707720d742af830b0ca616dc07380170c261264270832704ae25ec1098c7b03c6020464d82b91ba1005e0478007040e0d742af86530c4a16dc32888230312262a003c05100fa007401480b7011a083c1ce820706be0ee400380b5076202f41ee86510ca6005c343831d113e14ec1c084e1022902d61ce80b4816f11cc1ce820707720f743288d8f0786269a014c01d016e081c1dc8029083a0e7410383b9011e0f743288d8f07c502de03e801d040e0ee411c8029844a05d200ec0b700520e74028820706be023c08180bd003a271205ec3b1073a081c1dc80bc820702dc028820706ba0ee4047818313ad02de1ce8207077201f41ee865b0b2205da014c20f073a081c1dc807d016e187c01440b7811e218c74b84f6811b0894081407d80fa11cc028807d073a001c0088207016a0ecc27a8f21011a3c0c0b2408d816e10740db808c816f209470487d8816b081c1ae89a10456111a03ec20700a20d7403e805106ba0ee41ce8007002202dc0b280cf016a0ecc49640b58772023c05a89d7043e08ea03ec3b9073a004403e8f21049e00a203ec08f00fa275a05bc08f0fca230c79083dd1ba60702028c0b700a2081c2af86511b1e04dc1e186530b6e1a1c00383d9035e197c16f84e1104a066410d41c39d1a0e0408a41af840e157c3288d8f026e0f0c23989a6826f081c2af86530cb6164434383b9000e0f640bb865f09c204dc0ccce8d070204540844177811e09044f14051816e05dc008820703320e742af86510ca6363c2db83c302d6014410d4199840e0ef41ce83db0ca2196c6c7859107863c8c4124177816e0044103855f0cb616440b58207077204de1208028816f0e7405b83bd07b61944329865b1b1e16dc2c882071dee0f0c09b89a0816f) (ReplayFast.packedGroup 6 0x329a103c56d19210816205808f158d07661fb81d9002637da101c3a1042907f61a9851d00f907ee1f6805083ef15c42f541ed98762d940a58c4883cb38b401341e383c634840828d2883c7055c0008d6083b30fe413482c083ab354c68e80011761060e0c180110211073e244838e836f01f41f68155036e05140a38d62836f2e946a181051a8106c60f38e7e82eb05d40fb417d99e6005a0bac17d02e906b65f4803683572f5c5a8810517b106965ce8115174906365de8153173905de43a808510e505565db8bbd026e2e92097c24f1e3a086a038cb6d191201c40828c8b0a4e323a038c12f190a055460f812f190a322464582cb00e105661e68a5e80e3320c154807082ab0ab4038414382860baa097cc8f0a3e3234644833f04ee0d640014101863e18f42fa8176814300fc0e9833a80ef1f7c43688a3041201dc46e88b7031a21f466e88c3048218242f08673121e02840ea8163046a04040ac84cf025e0552080c5b9045d01de43688a319ba230c11787df00c601dc4608ef10b7222da03bc22f079e063443e886d0fbe10442b682350202226403b888503722fea0c6c7df10da228c1178cdd1186117446081a500c6063407688b6834b05b445181bb045e3374461845d118215b45c84197803a0f443ec83cf107e0f3400c80ae831b15b41e78126831306fc0c640cb81960902034c3ab00d105de149825c82d70a4c1404001854600020acc4670001055e152800082a70a84000406380c60002030c0610001051e14f8000828b0a7400041378536000208ec2990001045614a8000820b0a9c00041039dfe079200dc229003502f60d680bc817701140fd408988aa022204dc3a90639011602285530a86026c0108ac70d21026e022856f0a1a14a420985530a86026c1b74045821208dc3418109014202ec02284a70a1a09043018ddf06b209dc17d837105ed02ee00e8103082602ea081c56b004903f628481ca81f705141a0833f18b103de6298145068633aa075c4ad11fd032625687f6818f238c434831b11d9014602882b7000100b6016861b05de0b3c52f40bd9cfa3a4c0d540b984f20002044c2ad1c3501f615a83110001012e0ab800080630ec41d482170b6e1a1c18e80f71d820e2424f40018062078c03e89c5000226fc1bf8470800300c400089c303c602241c385b51b2e0414527804a8113041401883c103c600044e1807d138a0f3c3b4856f020e20cc44f837f0106293c11480e3014e15942b385c30b8e39cc27e84a70b6e163417c82fb06e609f41a6896f1dee17f4322825c800300c40f1807d138a15b4000407d806220cc0f180c10097041c44f403781160b32018c03719ba00c44ae804b13f2190c30486730b4e180c2f68847096202a46bf81970192053c479404b99ba00c4423803712ba01f425884c50152012c044892b02b20fb479d8c088113088478287e70cad012e66e803700622574110884719ea27a2018c04b006201f2025c037101e02241978880806f00dc05c80c7017a08d403e83cf0096088c01b88450ada159c2b28817094e116425d85970c0a18242db86731dee13340f68840818f00dc125804a817b00dc66e8847017318dc025ccdd0096073c03e404b806e02243ed804b146222ca025c037011203b408e88aa806f012c0448cdd00fa00dc4958879017224a428882031b5d02e60b58878806f01f405e82350822012c04480b911663bc4455807d006e3a0404681171de502f666e8089116a02e6197804b99ba211c11a807d009610443ff404b8412022402586051d7a1f6a025c8450112082435f87db04461fa41e482230096298a044c10700fb040c05c807d011218dc2d48adb040d02e607e8f1b026d01f605e807d02ee02e409b822501fa08140818cf5047e04543028f21018d02e603e8177017a03f41028103028e056c07d8153040e33d471081150c0612643098ddf01720db41b58f0c817303f408182051c4218142db8ef70472180c6ef83d701d6001463d808119620cb405c82b900060f047864153817a01f40bb815b01f6040c07e8205158501f603e8147843e041203ec0fd075214e4102811900fa0454198823f07621204302831d0b6e0e242c2838682870de4777411f876a2cf2078c4f909921f72052cb8306862d7a018c56f0002041408380f1028618142db8ef7023e104c01884b10149047e4f7811f115903c64c0811f111d02960c880bf044e06fc0a182e90c0622cc3ed8ddf0bee1a2c05483c105f609ec608833f0b020762000c03b020a041c0528189127e22044a5824105d2181400185b700023bdc4ac40a5820e0f3c052837f113e20cc2b384110362129c48c81470005029608380f1102e223c052815312fa056455b890a81e3041c08281430c0a16dc77b80f10fb621041748321000503c608281430c0a16dc77b810701e20694174809b000506964568e0f10f1062608e830082d7092c111820b159a1ffa082c99d104e04141978896820b041c122409f84e23d24137401d813e04241468209003a362c0b5401d858e0a3410f8209020a06241d481a51d9200cc11e8e2509c2120430280810d0e3be400e409f858e06dc084828d043e11a40c481fd0b3a15ac135811d013d07f60b58e0b051906961468539034a00ca0ebc057190d0596107820903ad04e60b2813901e3081404480f08023)))) (q (q (ReplayFast.packedGroup 6 0x2c004854f0166072a02ecbab146a2c4402e805b036b065422f8ca71bee002404f419582560b3c105405d976a2eac2328b111be62e040c6833d036e00b409e805d16cd0636001834316cd057e0af810508ca353c0c68621080218846698ca70a9e0194634805b05ae303c01f81e517c106360828d4f16422c440db802d195605440c681a7061a0e4c16781d90b1106362a08df319a60cf45908b1102560b3c1a8805b18d2074c01f85db0b62396c614415f88ca078a0abc451085239e40468df4827f354c5d881451a7904de17282bd097d04d60ac806480bb134c050401180220172094c531072500460948145002104a65c48137171d036e06d823e81e7063411e8d6302ae349a034c12f1bb5017667e8b8d028e339a026c05d009a175202ec05d0a9e001418681b7034e08bc1c981d904e20024034405d80ba09b413783f7030201f2012c0f302c204a422980248253114c07981611ad903ce2298d511a7605145d740ef99ae304c0ca8d6e81cf1fb4470886711b6184446f40d18af6176409f40bf9b2e040a03fc3a301e60caa034c1a700d208bc00581c4806f00dc311862b1b2e16fc0734035861a09aa019c1b7006604ac0b2852700a200cc0db803500fe001411782d102b2120405a80450b2639342a4407f806a06dc019812b020e3b5c140813500a201f409482d108660b74131828501a202b401180ef036a0d44189804f00860dd423c807f017e19dc73b859307be15240dd80970fbe1f8c10187d2826b06dc019812b0a4e0592094c07d00a214c40db828104c60a140af8dbd064903ae603810516a900d60db80330256059408380b5008a077407e85230a4e0df402885df19460c5416f82410c1219cc02882dd01d60a041ba81bb00e200d467b40eb8902381c47d8c0509a2133408282ff01d500ce0838481036e02d402281dd050600cc09480c10ac104a603b888d114204d4453403381b2090430285b719ea00cc5048129065227f2141c1a50a92164c112811910aa1f8c274882085030a0c76c427d80e200d66778c23006a31520e5c1b70659001e0e58006848b09140034207840e001a102c205000d07de0fb800684f73c4400341438286001a13cc2eb000d01a6034800684d731e4003415982b2001a134cddd000d0976623800684b318040034127824e001a04fc09f000d02ee05d8006821b0434003424f9c1e001a126c327000d08b611680068043008400340b5816a001a046c08d000d00a60148006811f023c00342499d02001a121c5b9000d07d60fa8006847f102c003423b8a22001a10dc49b000d08462128006841b13c400341fb8c2e001a0efc297000d077619980068187030c00341db8972001a01dc03b000d073e7728006838f3d2c00341c39aee001a0e0cb6f000d06fe6f28006836f0f3400341a78756001a0ccc3cf000d06462b68006831f0f440034107820e001a0c1c2fd000d05d62b8800682df15bc003416587de001a0b0c3ed000d054e1f5800682830fa4003413987ce001a098c3e5000d04be1d7800682570eb4003410b8216338c0ab8b8c8223001c1f68244821704140a98b86821333c407dcb8b020a33ba00cc019107d03963f588d91de22352063c0c70fdd012e159804a81ab001c0fd852881a737e4147804a815312a42258a32810f058c6978dbe803b06dc003c0070039020e2938ebe80ab1964026c009187900966a58145179100460828ce8800f020c0c18109010600440038025009a3c940ba4011832201540418243004a066400881310a46149c6d68cc316f232fc0318ca3020232ea041c1390436000c10480a903be093c0e3821f1de20ea411f89fb06620774301860509c2120424284830c7616dc73d83870102021c0418ef903b60c2c07a84e301aa0f04297834b04920d22054c025027215cc08480d3047604bc77883a9049a050416c825913f60cc405484e1090218c42d440d38272009410d80030ae6034c1048abb0c0a16dc77b8211043e33d41628109039e03ec0a081b881a7082455d86050d0e16dc30185f7043e06fc296865f1d8228c41d48e7b070e04442f284e509ce120c06b80d30106059407281a70b06042c0b085030255059606b84e709ca06fc104821f0a5a17946d381130a0615fa09cc0250ad60594084802505b608fc67a86050b6e05bc12e81c11dee08340c78f21038604e212ec1651b15015e02b8dfe84ab16941c341cb843218046ed864909aa072a125c105171509160c6823d0b36055c6b1423d820a0004695418d831a2eda11cc7eb1e3a1fca03acb2304461fd403a87ea845f2c245868105145508a62458808834b206441a81a50fba08a44278045045d08de17480ae84530694114884d106a00743ee832910920c84117c00305d220a2114c229109e20d40d287dd045e092c400422f906a06943ee823102da01d2114c1a50fba011441480af05d220d2110cc630686352a0d7c3cb0fa50696083801c8197018c065413982720702026c04d035d05be6c5816e823b0694693811d176d086e0228006842b3b8c256868e81f7147c07bc0fb01ed004600881b8840b11442378c170cc614841024213978e0004698420f841e06960d2814500023452107c305176e166c08ec11d1a81028622680a0822b045468b8b95028a343a08ac1150002047469a4115973e04545d3420b86a2) (ReplayFast.packedGroup 6 0x184637806718c6380c763800916d606dc04f8a5f18d600045e08c6080cf319c027818316d60514635406198d6319c027818300cd013e5b5806118de319c027804b00de328c61f406f80c231bc633804f033e318a033c10516d501865b58c670602319c1578c6118d60ab40308519020231ca030cc6318ea0d64023800280b71754763800903be2f02027cb6b009e0414635404f855a31bc1548c6118d60b2c60e404986a237aa023c347067e31aa01cc05b1aea132c6be4025836e049a011c08b00f5002e00580250306008a012c00b004a008e0238ca3004500960118ca3001605841074023804614840118049001600940338253025601840018039009e01ba01cc00b004a019c09580610006046c211830302be00e40a5811080cf149c011404f837206ec0d184b48093008c00580250a4e04fa012c0230016009429083590306032a012c1830a420d64001842d08de115c29380250073046c19f815e8047002c03e81830039002e01c802308c6002c024807103060c5201cc00b00e6098402480710046060c095804f00720af4041806705c901ce005804900f201c615581bf057a094a024c00b030601cc0118049037602cc038408383762de2039c00b055611540248023030604ac236804f07c206ec0418067806639f2024c00b030604ac024806708aa0dd41f0825280cf012403c800a80c702a406e84a302962ab2024c12b0016060c04a809304c20aac1698043004639f418a4043836e3b6414280ad096d00e6095804f06ea3cf2011cca30016060c028818302561154155842f009e0af41f0806704d1002e0058073001637cc763845508de10bc01180630105008e0058e450279002e33e800b0072116c0218049004610ec17785d105c50126282800917ee01240e38da5039d01267ab82cf0a0a00245fb8df31436056413980451b9100e60058df30072328c5448049194e000c0c58105014a05340f08b74809337cc50d82d705aa0b3c0dd81f300ba287c27783f703de0564139810711f500e665180239be60c52005c00b05aa0422005c0230d2a095c00581611e51008e6f9802308762de2011c505001200545fb81b71be600e4139802303a2297a021c4330085011e15881148057041c450401188ca0124043809100a20044651807116f2106c0158047197900462ef80108123058400880490552177c0438cc504a23392043c01100920244232808700a102461548b8a8093012418080fa8093024400884650bbe328c0388b79083601246818b91198a04140158047888a011c0be8d9081231194085807983060142024c5230a3e05d400885df08ca058406a8ca300e22de4024824b1486098c02082de809332fc6808cff184a315c0e981c911a1005e04e83fb01222f52008c079067a1194008807d0306012c0b0827b051601c41b28097005633b4221804902d6389c00b409788ca01f4043c161172101e6232807d02c201e4001408590ca090430285b718623bdc435825f00ed010602080330d2a01040198153020e05bc03e845b02ce02147478136810b05bc020816700fa116c019810702a604e40ba80511946177c043808105a6025c13980ad050a145c262812307be02145bc80bf02ed025e0b78dc8810b152404b808482cf01446e48274810f01f422d80511946177c5e9813716f2058a020c153027205d40b7805100fa01046e485df03ae021c22d8ca304ea04dc0eb845b190e131425f8da30362059a043c4331516113c6e581b1010d010634a848100820144219827505a2135c651807d0bbe33dc5bc827c818707a40f880c283172a240f68343177633640a58cb28313209407187d88303058c67a886b018223e20b1c1a50fea1f441ad87f682bf08846a040c9815e1f443f687f70fd603240c4411186822da2026c051009a01f2065c161048a02de763811c80c701140af81db022211941028161023a06ec0dc8df30b5a0224722817302c606cc0f982330102032c2c980b700c60952065c0cb042a15220afc525022104f612e8115013e3b1a087c9230916273a077c05304721fd2075c1ab08d630140758343018a2d8a068c12b05c902163f187d9010a1f9205fcb31017e180a048c0910b31033647d84911d2502ce5c5815119e101ce088805080470af415f804f050e008a030c1b702c901760dd827f0371003e007805d02c2351c0a28d6680bb05845e1400f8016003c5d580011a9d003e0b0800e805b04ac04c400f80162f0c0008d668017002c016815f00ba37cc059818119ae043c023818b00c204f468282ef001e3ce40e78c2d17ca0a240328bf7194e10f46368c1301de016c0e980cd00e603420c5cdf319ae2c446b08d55032a016c0c58003068631b20c5c33d18da074c01f85db0b62396c61641818166002c016815f16223b1c2ea80091782027c0ac40b3805a34a422a8c5f1d8e0cf402e8df31992002c095815f1622027c1a8805b08de10bc2158c9309a6052c050409f8a420e0a005c02d02be2c4400583011a35002e2a781b7013e002c0048df701660fdc136832d039d057e5958ae9085a062a02ec02d17362ee4216845500ba0604138405d885a28d45888ec70baa00241398159059e2eaa016cb1108ca057c5cd8a35176a2eac02e8bbf16b207140ca8df300b62e040c6833d036e00b409e853d16cd071621b857904e2)) (q (ReplayFast.packedGroup 6 0x2e0068019106e002c2a8810700c2205477b8e530b6900660058551001a00bc0d281070fb20d6c41e8419003202ba005c00d107e002c00f802302de003401781a502b601cc038880d0a1602c43ec400b801a002c406883d008a02bc40a800d104a089c10b852d005e069408387d9031205a41e2801b1ce6170c2e2815d0d0e17e403585c88017003441e800d008a02bc01d883700de009c005403b805e0694243852d074e003415d86850a7e2052013c08d04ca0cda011c00d0ffa00bc24581a4801b0034083802300ee206c66e8857008a08dc41540238116041c01781a5049e008c07681ae8047007c0458027083202bc08681e7049e041c0ba80b5005e069401d81fb009a008c27e819b01e1009e045824f005e069424587f8801b041c0068061011605d4013825909c200fc0e68822807f022c0ba8069090219c201dc02f04520692013c08b005e069410c8089045100360838319011600bc0c881f500760c04022802100f2079c0f58219038207ec03a8459001a009c046400d803e11640978e79158e3b14106847b1d5e00340698015007d01e602280af011600bc01d8191034a01e4011804d01e20ba408f4079832209640348431047601cc247850b00f2116c0dc80f68117041c04587d7043e00bc0d281190fc5022e01781a51662180c3028d970d0e0bb463f8863008a1402043c47b097d00be0058243020e021c01788230fca0184048808a8107007c0414091803e08b4005408b81fe218a044c4df1b15021e66e802e8107049c002402f805e00f60c1803c805f00bc41f812b042100be00f882504561ae41e384ad010608b4083883d0fb2155c295802f1b25020e41284ad078e08ac35c81070fb200140ba85570a56364c41e802f8d2603840558307005d01fe095813680f7060c0ff40018202000202ac2ab00a901e60b780da80eb030c1d24073825e064a038c12f089101be08b824880db04bc173406b81ae044a030c0610462088c41f40618fb208943f240598402125c0d24051803e0e2c02c80ac803f007c0c7819900a21f9466e819680a3007c0db8003031e066402880610d2639a2030c01f00a2063c03088a706ee0e042db809b0291018600f818f00a206640db800300c2019e2da8d8f1cd10186028801f031e0ddc1c0892d02910146104801f031e066406c84ff19ea180c3028d8f0b6e3b8c45d88931dee014403b401f803e088c0cb80a7027204c40db8003181a091c0db800303f2105200fc06100ce06640cb8a850b8616dc4bd80df003e01444e74067836e0664030800300ce10fc418406784120edc52a406198fe180c0608b31032d016e6b483411a91014627581390009011e027815f0682011c6b6402b805601444e780450006267c0b780e3009d01460d2810701822282011c03b0586008c026c30100420114026823b046a0e1404681eb004f13cc01381bb017a012a026c09d0265010e0978714805b37fc1c9402782de04bc074820704b201b40e0401d805a0074005805100fa177c0c78199194604e4029802680230044683404181ce3ac40b182410cea0212016c0b500fa177c0288ca3003a000c0058041062a039401681a70422041c07380c701920ba4042402d808202d4083807d0bbe0144651800b062a007400180cd004e05bc108824701de06f40168dea808301f42ef8051194600740058243020e0c54013c0031d6203241978084804b0df40a1401d849a0114005805100fa3b641428e7719460c5400e8107018e03640c0401d806601f4028824d036e002c09580250276098c130851f06ae0b7c1c184050082010c04981ba8017002c013801c807f13ec18b81288017002c01ec1610009002e01e80270006014431080bb05122fdc01f8dfd00ca329c20183f70012002c1398107019203ac084808104b601740fb821d1d622c8c0bb403d800a05840db804d0256009c02880050a3e05d40228e590066041c07e838300160b9416f8081007a05dc06c8041037605b403a404d804e013201fc3010099009e2938004801f358c1a18d74800b001409f81d500b6354c6ab810517610016002804f00c203cc0338b27176e358c0a38d4100d635b418082cf05aa0b5c6f9800f17c633540a7803f0bb217742e78e4f0242009c6578c11026a071a035cbb7028e3504593806e80cf0184033806b02aa04140a28d4280d701ac079806f800a06d2035ca3d020a2cca033c06101e6013c0378343000606dc1ac8e59038e0fcc035800f00ce36540048df30a0a01c40c28bbc80e3041465a8be719b610840b8818680cf01bc1a1806680df2f240828d7480cf019c0828bc716ee2d6c051812480cf35cc65a8be7185e05c4092406180c209dc03780670006011c038406f80c209dc027834100ce000a030c06100de019e290835880c301840048e0280c301846a08ec7009e149419e806700e314846b640679ad6134c6f98cd50142022408d406180ce01842928001016e06dc08e80fd067a28f4002804f04260c7c133863f098e0c046f9812b013e002c5c28351007e2f22033cbc100ce09ec037c0030a42057a033cbc11d8e06dc2908e5880c30c0408e85ad1806013c5ce8aef000a04ac6f98ec719960cf40db809f06a203f41c98d3300160c2401f81d30142176c2ee84d30b6238047278e8504ce009c03f404f94fe29f4633804f0306) (q (ReplayFast.packedGroup 5 0xadc006800700120014014837b08ca008467d8d1d037600040018033004e094a000cd53048e2ec428c80011ab9002600280290256007400482ab0049002600180550a42011a003c16101060584006830100120aa41578007001e06e40d182f50032002a007c2af02c20042003c30100120abc0b080110602002415782a902c2003400980070006013c0dd81b91946003c02d806d04920614265804102a232e2003c00d0012004c18082af055205840a0804501b20d640dd8ca30a1e001c0c082f501f239dc04c8017030a0c8c0a8802f179d004e18082af055205840a084330026014402280d906b209e40dd81b90a1e0e34067800702fe067417a818080270c0415481610006011c0dd81b90a3609240e182e108121452004c02b0012012a007cd430682358a004c00d02c200ac00d8011001e008c0a08deb03f2117c73e8013002a002404c803100e606e428d833709b2007c124805d0a2a0fd40f38409025a287a00fc66f1eae00b2005c0850015001e00f80068067007c07e403194a6002a017c0c5001500b600f83928053007c0b24023801602740dd8d9b03f2012a00dc00b001a058401580110096177c1808285001e0d3c02280d90352050428d80230376070c0c0805300c605ec0bc80490036021c00b818500be053c178401780162ef460a80c517cd003e00f830102c214a402585df001e011401a81a901fa03640168029008606ec00b402d830213ec21c8052801f002c12086031b1e013c2948003034206ec0dc808f01b200b422d800f065e3b8c43a400f801e014c0bd8039030a0d0c0a78cd4805b0a44039800903023694029402b86020584156852106b2011c0014027841213fc3048673099e1344253848108fd008e51e8b2715de00045a4401b803e37340164019865e002a006c00d0032006c0ba8005003e02d40ba822d00b2008c026810e80470304005401b82e600ac0ba806d090200dc0054019801600340ba801902e6093c036802b029212040d6401982ea020c43b848b00550036005800d114e3bc44508019115205bc041401980163bc445085510032000c01e801b0102019c1c3401b801612b400185511de2228400d807b00ee3c74446401b801602e400d8065194e3b1c075401b80fa34e40ab845100fd00660058ef1114200f400f800b1de2228425683c7025605940198019070e02040688405057207f413b805705e63014317803101ea01da00cc5b51b1e385444a400d801a002c06089e302de01142ac804e801b002c060800d001601142b0821b0b86040a006c00b00063bc4015803d003e04ac0b2816f001626a408180e30b86319401880f513ad) (ReplayFast.packedGroup 0 0x20e000429380070039000600380050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20344 : (runProg 6 (evenMask 217) (s20344,get4 s20344 0) p20344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h72 h76 h80 h92 h96 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u76 Z1449 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1455 76) 92) 124)
  have u84 := (R u124 (R u92 (R u76 Z1459 76) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s20344 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4804 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1499 93),Z5802,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R Z7130 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3613⟩,⟨⟨Z247,Z5225,Z247,Z247⟩,⟨Z1789,Z6350,Z1789,Z1789⟩,⟨Z2734,(R Z7500 u64 64),Z2734,Z2734⟩,Z3866⟩,⟨⟨(R u80 Z758 80),(R Z5403 u84 84),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6588,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z3018,(R (R Z7671 u24 24) u108 108),Z3018,Z3018⟩,(R Z4254 u84 84)⟩,⟨⟨Z1137,(R Z5615 u90 90),Z1137,Z1137⟩,⟨(R u109 Z2318 109),(R Z6813 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3324,(R Z4536 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4836 u72 72) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1555 29),(R Z5980 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R (R Z7207 u40 40) u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3651⟩,⟨⟨Z300,(R Z5259 u96 96),Z300,Z300⟩,⟨Z1832,(R Z6402 u24 24),Z1832,Z1832⟩,⟨(R Z2784 u120 120),(R Z7542 u40 40),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3947⟩,⟨⟨Z906,(R Z5459 u96 96),Z906,Z906⟩,⟨Z2151,(R Z6636 u108 108),Z2151,Z2151⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7749 u108 108),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩,Z4334⟩,⟨⟨Z1180,(R (R Z5656 u91 91) u96 96),Z1180,Z1180⟩,⟨(R u45 Z2335 45),(R (R Z6849 u68 68) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3382,Z4596⟩⟩,⟨⟨⟨Z88,(R Z4861 u72 72),Z88,Z88⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z6034 u74 74),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z7320 u24 24) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3726⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5296,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1920 u103 103),(R Z6460 u24 24),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2835 u120 120),(R Z7572 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4012 u72 72)⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R Z5514 u90 90),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2198,Z6692,Z2198,Z2198⟩,⟨Z3195,(R (R Z7781 u64 64) u108 108),Z3195,Z3195⟩,(R Z4432 u90 90)⟩,⟨⟨(R u93 Z1299 93),(R Z5712 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6876 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3460,Z4692⟩⟩,⟨⟨⟨Z157,(R Z4897 u72 72),Z157,Z157⟩,⟨Z1750,(R Z6166 u64 64),Z1750,Z1750⟩,⟨(R u113 Z2616 113),(R (R Z7361 u64 64) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3769⟩,⟨⟨Z529,(R (R Z5362 u84 84) u91 91),Z529,Z529⟩,⟨Z1972,(R Z6538 u40 40),Z1972,Z1972⟩,⟨Z2946,(R Z7632 u64 64),Z2946,Z2946⟩,(R Z4202 u90 90)⟩,⟨⟨Z1065,Z5571,Z1065,Z1065⟩,⟨Z2253,(R (R Z6770 u68 68) u75 75),Z2253,Z2253⟩,⟨Z3258,(R Z7818 u108 108),Z3258,Z3258⟩,(R Z4494 u91 91)⟩,⟨⟨(R u29 Z1474 29),(R Z5746 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z7017 u108 108),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3512,(R Z4778 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4812 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5816,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),(R Z7148 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3617⟩,⟨⟨(R u14 Z261 14),Z5233,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1812 u103 103),Z6362,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2749 56),(R (R Z7505 u24 24) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3875⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R Z5432 u90 90) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z2083,(R (R Z6602 u40 40) u108 108),Z2083,Z2083⟩,⟨(R u124 Z3028 124),(R Z7680 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4278 u84 84)⟩,⟨⟨Z1144,(R Z5623 u90 90),Z1144,Z1144⟩,⟨(R u109 Z2322 109),(R (R Z6820 u24 24) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3328,(R Z4551 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4840 u72 72) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1565 29),(R Z5996 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R (R Z7273 u74 74) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩,⟨⟨(R u39 Z310 39),(R Z5267 u96 96),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1845,(R Z6420 u40 40),Z1845,Z1845⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7546 u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩,(R (R Z3988 u72 72) u84 84)⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z5471,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2159,(R (R Z6652 u64 64) u108 108),Z2159,Z2159⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7754,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,Z4366⟩,⟨⟨Z1193,(R (R Z5662 u91 91) u96 96),Z1193,Z1193⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z6857 u40 40) u68 68),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3397,Z4616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4869 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6072 u40 40),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R Z7326 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3735⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z5302,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R Z1945 u40 40),(R Z6470 u24 24),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2839 u103 103),Z7592,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4025 u72 72)⟩,⟨⟨(R Z988 u91 91),(R Z5527 u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2210,(R Z6706 u64 64),Z2210,Z2210⟩,⟨Z3206,(R Z7793 u64 64),Z3206,Z3206⟩,(R Z4446 u90 90)⟩,⟨⟨Z1327,(R Z5719 u96 96),Z1327,Z1327⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6883 u64 64) u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3465,Z4706⟩⟩,⟨⟨⟨Z164,(R (R Z5197 u84 84) u96 96),Z164,Z164⟩,⟨Z1755,(R (R Z6204 u40 40) u74 74),Z1755,Z1755⟩,⟨(R Z2652 u60 60),(R (R Z7378 u75 75) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3794⟩,⟨⟨(R Z536 u12 12),(R (R Z5368 u84 84) u96 96),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1976,Z6552,Z1976,Z1976⟩,⟨Z2965,(R Z7654 u24 24),Z2965,Z2965⟩,(R Z4211 u96 96)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5587 u90 90) u91 91) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z6777 u68 68) u75 75),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3263,(R (R Z7829 u64 64) u108 108),Z3263,Z3263⟩,(R Z4513 u96 96)⟩,⟨⟨(R u93 Z1485 93),Z5760,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u80 Z2476 80),Z7029,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3528,(R (R Z4785 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4820 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1507 29),Z5846,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2519 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3632⟩,⟨⟨Z270,(R Z5241 u90 90),Z270,Z270⟩,⟨(R Z1817 u103 103),Z6378,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2770,(R Z7523 u40 40),Z2770,Z2770⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5441 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z2116 109),(R Z6610 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,(R Z7734 u108 108),Z3037,Z3037⟩,(R Z4294 u84 84)⟩,⟨⟨Z1148,(R Z5637 u90 90),Z1148,Z1148⟩,⟨(R u109 Z2326 109),(R (R (R Z6828 u24 24) u64 64) u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3339,Z4564⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4848 u72 72) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1569 29),(R Z6006 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),(R Z7285 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R u39 Z320 39),Z5272,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6434,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7552,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z3998 u72 72) u90 90)⟩,⟨⟨Z941,Z5480,Z941,Z941⟩,⟨(R Z2183 u108 108),Z6666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7767 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4403⟩,⟨⟨Z1199,(R Z5688 u91 91),Z1199,Z1199⟩,⟨(R u109 Z2360 109),(R (R (R Z6862 u40 40) u64 64) u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3427,Z4654⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4883 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6086,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7331 u64 64) u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R (R (R Z5340 u84 84) u90 90) u91 91),(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨Z1956,(R Z6478 u24 24),Z1956,Z1956⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7612 u108 108),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩,(R Z4031 u72 72)⟩,⟨⟨Z1005,(R Z5536 u96 96),Z1005,Z1005⟩,⟨Z2232,(R (R Z6723 u40 40) u68 68),Z2232,Z2232⟩,⟨Z3211,(R (R Z7801 u40 40) u108 108),Z3211,Z3211⟩,(R Z4451 u90 90)⟩,⟨⟨Z1378,(R Z5732 u96 96),Z1378,Z1378⟩,⟨(R u109 Z2412 109),(R Z6959 u24 24),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3493,(R (R Z4768 u72 72) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5203 u84 84),Z194,Z194⟩,⟨Z1761,(R (R Z6232 u64 64) u74 74),Z1761,Z1761⟩,⟨(R u49 Z2682 49),(R Z7390 u75 75),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3826⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5376 u84 84),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u39 Z1996 39),(R Z6568 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2978,(R (R Z7661 u24 24) u40 40),Z2978,Z2978⟩,Z4220⟩,⟨⟨Z1114,(R (R Z5599 u90 90) u96 96),Z1114,Z1114⟩,⟨(R u45 Z2303 45),(R (R Z6799 u68 68) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3302 124),Z7835,(R u124 Z3302 124),(R u124 Z3302 124)⟩,(R Z4518 u96 96)⟩,⟨⟨(R u93 Z1489 93),Z5773,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),(R (R Z7060 u40 40) u75 75),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3543,(R (R Z4790 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4829 u72 72) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1535 93),(R Z5960 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2525 49),(R Z7166 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5251 u91 91),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1822,Z6394,Z1822,Z1822⟩,⟨Z2780,Z7537,Z2780,Z2780⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2136,(R Z6620 u40 40),Z2136,Z2136⟩,⟨(R u124 Z3080 124),(R Z7742 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4310 u84 84)⟩,⟨⟨(R Z1172 u24 24),(R Z5646 u90 90),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2331 45),(R Z6842 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3355,Z4583⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4853 u72 72) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z6020 u68 68),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2557 113),(R (R Z7313 u75 75) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3715⟩,⟨⟨(R Z347 u72 72),Z5279,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1871,(R Z6448 u64 64),Z1871,Z1871⟩,⟨(R u39 Z2807 39),(R Z7560 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R (R Z4005 u72 72) u96 96)⟩,⟨⟨Z955,Z5502,Z955,Z955⟩,⟨(R Z2187 u74 74),Z6680,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3158,(R Z7772 u40 40),Z3158,Z3158⟩,(R (R Z4425 u90 90) u96 96)⟩,⟨⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R Z5701 u91 91),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u45 Z2383 45),(R Z6869 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3454,Z4668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4889 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1734,(R Z6140 u40 40),Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R (R Z7341 u24 24) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3763⟩,⟨⟨(R u14 Z478 14),(R (R Z5350 u84 84) u90 90),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1966,(R Z6488 u24 24),Z1966,Z1966⟩,⟨(R u113 Z2933 113),Z7621,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4046 u72 72)⟩,⟨⟨Z1042,Z5544,Z1042,Z1042⟩,⟨(R (R Z2239 u75 75) u108 108),(R (R Z6759 u68 68) u74 74),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3237,(R Z7810 u40 40),Z3237,Z3237⟩,(R (R Z4470 u91 91) u96 96)⟩,⟨⟨(R Z1383 u28 28),(R Z5738 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2435,(R Z7010 u40 40),Z2435,Z2435⟩,Z3500,(R (R Z4773 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5212,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u39 Z1770 39),(R Z6270 u75 75),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2714 113),(R Z7493 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3849⟩,⟨⟨Z724,(R Z5389 u84 84),Z724,Z724⟩,⟨(R (R u39 Z2001 39) u40 40),Z6578,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2989,(R (R Z7665 u24 24) u40 40),Z2989,Z2989⟩,Z4246⟩,⟨⟨Z1133,(R (R Z5606 u90 90) u96 96),Z1133,Z1133⟩,⟨(R u109 Z2314 109),(R (R Z6806 u24 24) u68 68),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,Z7846,Z3319,Z3319⟩,(R Z4529 u96 96)⟩,⟨⟨(R u93 Z1495 93),Z5788,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R Z7094 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3575,(R (R Z4800 u72 72) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4806 u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1500,Z5806,Z1500,Z1500⟩,⟨(R u113 Z2512 113),(R Z7136 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3614⟩,⟨⟨(R u14 Z249 14),Z5226,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1799,Z6352,Z1799,Z1799⟩,⟨(R u56 Z2736 56),(R Z7502 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3868⟩,⟨⟨(R u80 Z759 80),(R Z5410 u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6592,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z3019,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3019,Z3019⟩,(R Z4258 u84 84)⟩,⟨⟨Z1140,(R Z5616 u90 90),Z1140,Z1140⟩,⟨(R u109 Z2319 109),(R Z6816 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4837 u72 72) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1556 29),(R (R Z5982 u24 24) u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R (R (R Z7230 u24 24) u40 40) u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩,⟨⟨(R u39 Z307 39),(R Z5261 u96 96),(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1833,(R Z6404 u24 24),Z1833,Z1833⟩,⟨Z2785,(R Z7543 u40 40),Z2785,Z2785⟩,(R Z3982 u72 72)⟩,⟨⟨Z907,(R Z5463 u96 96),Z907,Z907⟩,⟨Z2152,(R Z6638 u108 108),Z2152,Z2152⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7750 u108 108),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩,Z4336⟩,⟨⟨Z1181,(R (R Z5657 u91 91) u96 96),Z1181,Z1181⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6850 u68 68),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3392,Z4600⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4863 u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6046,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2578 49),(R Z7322 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3729⟩,⟨⟨(R Z352 u103 103),Z5297,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1924,(R (R Z6462 u24 24) u40 40),Z1924,Z1924⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7575 u24 24),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4016 u72 72)⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R Z5519 u90 90),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2199,Z6694,Z2199,Z2199⟩,⟨Z3197,(R Z7786 u64 64),Z3197,Z3197⟩,(R Z4434 u90 90)⟩,⟨⟨(R (R Z1304 u90 90) u91 91),(R Z5715 u96 96),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u45 Z2394 45),(R (R Z6877 u64 64) u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3462,Z4702⟩⟩,⟨⟨⟨Z160,(R Z4903 u72 72),Z160,Z160⟩,⟨Z1751,(R Z6178 u74 74),Z1751,Z1751⟩,⟨(R u113 Z2617 113),(R (R Z7369 u64 64) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨Z531,(R (R Z5364 u84 84) u96 96),Z531,Z531⟩,⟨Z1973,(R Z6540 u40 40),Z1973,Z1973⟩,⟨Z2952,(R (R Z7645 u24 24) u108 108),Z2952,Z2952⟩,(R Z4206 u91 91)⟩,⟨⟨(R u93 Z1070 93),Z5576,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z2265 u12 12) u60 60),(R (R (R Z6771 u40 40) u68 68) u75 75),(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3259,(R (R Z7822 u64 64) u108 108),Z3259,Z3259⟩,(R Z4495 u91 91)⟩,⟨⟨(R u29 Z1476 29),(R Z5752 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2469,(R (R Z7021 u64 64) u108 108),Z2469,Z2469⟩,Z3517,(R Z4782 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4813 u72 72) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1504 29),Z5838,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2516 113),(R Z7150 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩,⟨⟨(R u14 Z262 14),Z5234,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1813 u103 103),Z6366,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2750 56),(R Z7506 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3876⟩,⟨⟨Z830,(R Z5433 u90 90),Z830,Z830⟩,⟨(R u45 Z2084 45),(R (R Z6604 u40 40) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3030 124),(R (R Z7684 u24 24) u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4280 u84 84)⟩,⟨⟨Z1145,(R Z5624 u90 90),Z1145,Z1145⟩,⟨(R u109 Z2323 109),(R (R (R Z6821 u24 24) u40 40) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3333,(R Z4552 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4842 u72 72) u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1566 29),(R (R Z5998 u40 40) u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R (R (R Z7277 u64 64) u74 74) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3679⟩,⟨⟨(R u39 Z315 39),Z5268,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1847,Z6426,Z1847,Z1847⟩,⟨(R u56 Z2794 56),(R Z7547 u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩,(R Z3990 u72 72)⟩,⟨⟨(R Z932 u84 84),Z5472,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2161,Z6656,Z2161,Z2161⟩,⟨Z3105,(R Z7758 u64 64),Z3105,Z3105⟩,(R Z4378 u96 96)⟩,⟨⟨Z1195,(R Z5666 u91 91),Z1195,Z1195⟩,⟨(R u109 Z2356 109),(R (R Z6858 u40 40) u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3399,Z4618⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4871 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6074 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R Z7327 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3738⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z5318 u84 84),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R Z1946 u40 40),(R Z6472 u24 24),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u56 Z2841 56),(R Z7596 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R Z4026 u72 72)⟩,⟨⟨Z992,(R Z5532 u96 96),Z992,Z992⟩,⟨Z2211,(R Z6708 u64 64),Z2211,Z2211⟩,⟨Z3207,(R Z7796 u64 64),Z3207,Z3207⟩,(R Z4448 u90 90)⟩,⟨⟨(R Z1329 u28 28),(R Z5720 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2398 45),(R Z6947 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3467,Z4707⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5199 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1756,(R Z6212 u74 74),Z1756,Z1756⟩,⟨(R u124 Z2662 124),(R (R (R Z7382 u64 64) u75 75) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3799⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5371 u84 84) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u39 Z1989 39),Z6556,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R Z2970 u60 60),(R Z7658 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4214⟩,⟨⟨Z1091,(R (R Z5593 u90 90) u91 91),Z1091,Z1091⟩,⟨(R u45 Z2297 45),(R (R (R Z6778 u64 64) u68 68) u75 75),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3291 124),(R (R Z7831 u64 64) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩,(R Z4514 u96 96)⟩,⟨⟨(R u93 Z1486 93),Z5768,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u80 Z2477 80),(R Z7030 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3531,(R (R (R Z4786 u72 72) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4825 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5855,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2521 113),Z7158,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3633⟩,⟨⟨Z283,(R Z5246 u90 90),Z283,Z283⟩,⟨Z1818,Z6380,Z1818,Z1818⟩,⟨Z2777,Z7526,Z2777,Z2777⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5442 u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z2121 109),(R Z6612 u40 40),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3042,Z7735,Z3042,Z3042⟩,(R Z4295 u84 84)⟩,⟨⟨Z1161,(R Z5638 u90 90),Z1161,Z1161⟩,⟨(R u109 Z2328 109),(R Z6839 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3341,Z4566⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4849 u72 72) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1593 93),(R Z6008 u68 68),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),(R Z7307 u75 75),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3686⟩,⟨⟨Z321,Z5275,Z321,Z321⟩,⟨(R (R Z1868 u68 68) u108 108),Z6440,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u39 Z2801 39),Z7555,(R u39 Z2801 39),(R u39 Z2801 39)⟩,(R (R Z4000 u72 72) u90 90)⟩,⟨⟨Z944,Z5493,Z944,Z944⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6670 u64 64),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7768 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4414⟩,⟨⟨Z1200,(R Z5692 u91 91),Z1200,Z1200⟩,⟨(R u109 Z2361 109),(R (R Z6863 u68 68) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3430,Z4655⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4884 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7334 u24 24) u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩,⟨⟨(R u14 Z465 14),(R (R (R Z5341 u84 84) u90 90) u96 96),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1957,(R Z6480 u24 24),Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R Z7613 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4032 u72 72)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5537 u96 96),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨(R Z2236 u108 108),(R (R Z6730 u64 64) u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3232 u64 64),(R (R (R Z7802 u40 40) u64 64) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4452 u90 90)⟩,⟨⟨Z1380,(R Z5733 u96 96),Z1380,Z1380⟩,⟨(R u109 Z2420 109),(R (R Z6974 u24 24) u40 40),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3495,(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5206 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1762,(R Z6238 u75 75),Z1762,Z1762⟩,⟨(R u49 Z2688 49),(R (R Z7396 u64 64) u75 75),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3829⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5381 u84 84),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R (R u39 Z1998 39) u40 40),(R Z6570 u40 40),(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R u124 Z2983 124),(R (R Z7662 u24 24) u40 40),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4226⟩,⟨⟨(R Z1116 u24 24),(R (R Z5601 u90 90) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2306 45),(R Z6801 u68 68),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7841 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩,(R Z4525 u96 96)⟩,⟨⟨(R u93 Z1490 93),Z5778,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2498 49),(R (R Z7061 u75 75) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3564,(R (R Z4792 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4831 u72 72) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),(R Z5974 u68 68),(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2526 49),(R Z7169 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3642⟩,⟨⟨(R Z296 u72 72),(R Z5252 u91 91),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1826,Z6396,Z1826,Z1826⟩,⟨(R Z2781 u120 120),(R (R Z7539 u40 40) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3907⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5455 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2145,(R Z6624 u40 40),Z2145,Z2145⟩,⟨(R u124 (R u92 Z3082 92) 124),(R Z7743 u40 40),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩,(R Z4318 u90 90)⟩,⟨⟨(R Z1173 u24 24),(R Z5652 u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z2332 45),(R Z6843 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3357,Z4584⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4854 u72 72) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z6024 u68 68),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),(R Z7314 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3716⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5284,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6454 u24 24),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2828,(R Z7568 u24 24),Z2828,Z2828⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z959,(R (R Z5509 u90 90) u91 91),Z959,Z959⟩,⟨(R (R Z2188 u74 74) u108 108),Z6683,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R Z3181 u64 64),(R Z7774 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z5708 u96 96),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6872 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3455,Z4672⟩⟩,⟨⟨⟨Z147,(R Z4892 u72 72),Z147,Z147⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨(R u113 Z2613 113),(R (R (R Z7342 u24 24) u64 64) u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3764⟩,⟨⟨(R Z483 u12 12),(R (R (R Z5352 u84 84) u91 91) u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1967,(R (R Z6490 u24 24) u64 64),Z1967,Z1967⟩,⟨(R u113 Z2934 113),(R Z7622 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4047 u72 72)⟩,⟨⟨(R u29 Z1044 29),Z5546,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2240 u75 75) u108 108),(R (R (R Z6763 u64 64) u68 68) u74 74),(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3242,(R (R Z7814 u40 40) u64 64),Z3242,Z3242⟩,(R (R Z4471 u91 91) u96 96)⟩,⟨⟨(R u29 Z1468 29),(R Z5741 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7011 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3503,(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5213,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u39 Z1782 39),(R Z6272 u75 75),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2719 113),(R Z7494 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5398 u84 84),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R u39 Z2002 39) u40 40),Z6580,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R Z2997 u90 90),(R (R (R Z7666 u24 24) u40 40) u64 64),(R Z2997 u90 90),(R Z2997 u90 90)⟩,Z4248⟩,⟨⟨Z1134,(R (R Z5607 u90 90) u96 96),Z1134,Z1134⟩,⟨(R u109 Z2315 109),(R Z6809 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R Z7848 u64 64),Z3320,Z3320⟩,(R Z4532 u96 96)⟩,⟨⟨(R u93 Z1496 93),Z5797,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R Z7095 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589,(R (R Z4801 u72 72) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4807 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1501 29),Z5809,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R (R Z7145 u40 40) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3615⟩,⟨⟨(R u14 Z255 14),Z5228,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1800,(R Z6354 u24 24),Z1800,Z1800⟩,⟨(R u56 Z2745 56),(R Z7503 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3873⟩,⟨⟨(R Z776 u75 75),(R Z5411 u84 84),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6598 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3023 u60 60),(R Z7673 u24 24),(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z4265 u84 84) u91 91)⟩,⟨⟨Z1142,(R Z5618 u90 90),Z1142,Z1142⟩,⟨(R u109 Z2320 109),(R (R Z6817 u64 64) u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3326,(R Z4548 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4838 u72 72) u91 91) u96 96),Z35,Z35⟩,⟨(R u29 Z1557 29),(R (R Z5984 u24 24) u68 68),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7231 u24 24) u74 74) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩,⟨⟨Z308,(R Z5262 u96 96),Z308,Z308⟩,⟨Z1834,Z6412,Z1834,Z1834⟩,⟨(R Z2786 u120 120),(R Z7544 u40 40),(R Z2786 u120 120),(R Z2786 u120 120)⟩,(R Z3983 u72 72)⟩,⟨⟨Z908,Z5466,Z908,Z908⟩,⟨Z2156,(R Z6640 u108 108),Z2156,Z2156⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7752 u108 108),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,Z4350⟩,⟨⟨Z1184,(R (R Z5658 u91 91) u96 96),Z1184,Z1184⟩,⟨(R u45 Z2337 45),(R (R Z6855 u64 64) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393,Z4602⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4866 u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1659,(R Z6054 u24 24),Z1659,Z1659⟩,⟨(R u49 Z2579 49),(R Z7323 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3732⟩,⟨⟨Z354,Z5298,Z354,Z354⟩,⟨Z1930,(R (R Z6464 u24 24) u40 40),Z1930,Z1930⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7577 u24 24) u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4022 u72 72)⟩,⟨⟨(R Z985 u84 84),(R Z5520 u90 90),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2203,Z6696,Z2203,Z2203⟩,⟨Z3199,Z7789,Z3199,Z3199⟩,(R Z4442 u90 90)⟩,⟨⟨Z1315,(R Z5716 u96 96),Z1315,Z1315⟩,⟨(R u45 Z2395 45),(R (R Z6880 u64 64) u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3463,Z4703⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5195 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1752,(R (R Z6186 u24 24) u74 74),Z1752,Z1752⟩,⟨Z2628,(R (R (R Z7370 u40 40) u75 75) u108 108),Z2628,Z2628⟩,Z3774⟩,⟨⟨Z532,(R (R Z5366 u84 84) u96 96),Z532,Z532⟩,⟨Z1974,(R Z6544 u108 108),Z1974,Z1974⟩,⟨Z2953,(R (R Z7651 u24 24) u64 64),Z2953,Z2953⟩,(R Z4207 u91 91)⟩,⟨⟨(R u93 Z1076 93),Z5580,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z6773 u68 68) u75 75),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3260,(R Z7825 u108 108),Z3260,Z3260⟩,(R Z4506 u91 91)⟩,⟨⟨(R u29 (R Z1483 u13 13) 29),Z5754,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2470 80),Z7022,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3521,(R Z4783 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4815 u72 72) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1505 29),Z5842,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2517 113),(R (R Z7151 u40 40) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩,⟨⟨Z263,(R (R Z5236 u90 90) u96 96),Z263,Z263⟩,⟨(R Z1814 u103 103),Z6368,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2768,(R Z7510 u24 24),Z2768,Z2768⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5434 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z2110 109),(R Z6606 u40 40),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3031 124),(R (R Z7687 u24 24) u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4286 u84 84)⟩,⟨⟨Z1146,(R Z5633 u90 90),Z1146,Z1146⟩,⟨(R u109 Z2324 109),(R (R (R Z6822 u24 24) u68 68) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3335,Z4556⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4844 u72 72) u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1567 29),(R (R Z6000 u40 40) u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R Z7278 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩,⟨⟨Z317,Z5270,Z317,Z317⟩,⟨Z1850,Z6428,Z1850,Z1850⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7550 u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R Z3994 u72 72)⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z5474,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z2170,Z6658,Z2170,Z2170⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7760,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4386⟩,⟨⟨Z1196,(R Z5667 u91 91),Z1196,Z1196⟩,⟨(R u109 Z2357 109),(R (R Z6860 u40 40) u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3417,Z4620⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4874 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6076 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R Z7328 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3741⟩,⟨⟨(R u1 Z408 1),(R Z5322 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1948 u40 40),(R Z6474 u24 24),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7604 u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩,(R Z4027 u72 72)⟩,⟨⟨Z993,(R Z5533 u96 96),Z993,Z993⟩,⟨Z2212,(R Z6712 u64 64),Z2212,Z2212⟩,⟨Z3208,(R (R Z7797 u40 40) u108 108),Z3208,Z3208⟩,(R Z4449 u90 90)⟩,⟨⟨(R Z1330 u28 28),(R Z5723 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2409 109),(R Z6951 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3488,Z4730⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5201 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1759,(R Z6216 u74 74),Z1759,Z1759⟩,⟨(R u124 Z2668 124),(R Z7383 u75 75),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3800⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5372 u84 84) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u39 Z1990 39),Z6560,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u124 Z2973 124),(R (R Z7659 u24 24) u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4216⟩,⟨⟨Z1095,(R (R Z5597 u90 90) u91 91),Z1095,Z1095⟩,⟨(R u45 Z2299 45),(R (R Z6794 u24 24) u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3293,(R (R Z7832 u64 64) u108 108),Z3293,Z3293⟩,(R Z4515 u96 96)⟩,⟨⟨(R u93 Z1487 93),Z5769,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2481 80),(R Z7055 u75 75),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3536,(R (R (R Z4787 u72 72) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4827 u72 72) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1509 29),Z5856,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),(R Z7162 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3637⟩,⟨⟨Z292,(R (R Z5247 u91 91) u96 96),Z292,Z292⟩,⟨Z1820,Z6386,Z1820,Z1820⟩,⟨Z2778,(R Z7531 u40 40),Z2778,Z2778⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5443 u91 91) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2122 109),(R Z6614 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u91 91),(R Z7740 u64 64),(R Z3051 u91 91),(R Z3051 u91 91)⟩,(R Z4296 u84 84)⟩,⟨⟨Z1167,(R Z5642 u90 90),Z1167,Z1167⟩,⟨Z2329,(R (R Z6840 u40 40) u68 68),Z2329,Z2329⟩,Z3351,Z4568⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4850 u72 72) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1594 93),(R Z6012 u68 68),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2555 113),(R Z7311 u75 75),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩,⟨⟨Z340,Z5276,Z340,Z340⟩,⟨(R (R Z1869 u68 68) u108 108),Z6444,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2802,(R Z7556 u64 64),Z2802,Z2802⟩,(R (R Z4002 u72 72) u91 91)⟩,⟨⟨Z953,Z5494,Z953,Z953⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6672 u64 64),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7769 u40 40) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4418⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5693 u91 91),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u109 Z2363 109),(R (R Z6864 u68 68) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3451,Z4656⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4887 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z7335 u24 24) u40 40) u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3761⟩,⟨⟨(R u14 Z466 14),(R (R Z5343 u84 84) u90 90),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1962,(R Z6484 u24 24),Z1962,Z1962⟩,⟨(R u113 Z2921 113),(R (R Z7617 u64 64) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4042 u72 72)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R Z5540 u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z6740 u40 40) u68 68),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R Z3234 u64 64),(R Z7803 u40 40),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4462 u90 90)⟩,⟨⟨(R Z1381 u28 28),(R Z5736 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2421 109),(R (R Z6981 u24 24) u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3496,(R Z4770 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5207 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1763,(R (R Z6246 u24 24) u75 75),Z1763,Z1763⟩,⟨(R u113 Z2708 113),(R (R Z7397 u64 64) u75 75),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3830⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5383 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R (R u39 Z1999 39) u40 40),(R Z6572 u40 40),(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u124 Z2984 124),(R (R Z7663 u24 24) u40 40),(R u124 Z2984 124),(R u124 Z2984 124)⟩,Z4231⟩,⟨⟨(R Z1119 u24 24),(R (R Z5602 u90 90) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6804 u68 68),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3317,(R Z7842 u64 64),Z3317,Z3317⟩,(R Z4526 u96 96)⟩,⟨⟨(R u93 Z1491 93),Z5781,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2505 49),(R Z7066 u75 75),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3566,(R (R Z4797 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4832 u72 72) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1553,(R Z5976 u68 68),Z1553,Z1553⟩,⟨(R u49 Z2527 49),(R (R (R Z7187 u64 64) u74 74) u75 75),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3644⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5257 u91 91),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1827,(R Z6398 u64 64),Z1827,Z1827⟩,⟨(R Z2782 u120 120),(R Z7540 u40 40),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z3911 u84 84)⟩,⟨⟨Z883,(R Z5457 u96 96),Z883,Z883⟩,⟨Z2146,(R Z6630 u108 108),Z2146,Z2146⟩,⟨(R u124 Z3083 124),(R (R Z7747 u40 40) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩,(R Z4326 u96 96)⟩,⟨⟨Z1175,(R (R Z5653 u91 91) u96 96),Z1175,Z1175⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3359,Z4587⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4857 u72 72) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z6026 u64 64) u68 68),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z7318 u75 75),Z2575,Z2575⟩,Z3719⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5292,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u109 Z1905 109),(R Z6456 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,(R (R Z7570 u24 24) u40 40),Z2831,Z2831⟩,(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z960,(R (R Z5510 u90 90) u96 96),Z960,Z960⟩,⟨Z2189,(R Z6686 u64 64),Z2189,Z2189⟩,⟨(R Z3182 u64 64),(R (R Z7775 u40 40) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4428 u90 90) u96 96)⟩,⟨⟨Z1254,(R Z5710 u96 96),Z1254,Z1254⟩,⟨(R u45 Z2385 45),(R (R Z6873 u64 64) u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3456,Z4675⟩⟩,⟨⟨⟨Z148,(R Z4893 u72 72),Z148,Z148⟩,⟨Z1736,Z6154,Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R Z7355 u75 75) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3765⟩,⟨⟨Z525,(R (R Z5358 u84 84) u91 91),Z525,Z525⟩,⟨Z1969,(R (R Z6492 u24 24) u64 64),Z1969,Z1969⟩,⟨(R u113 Z2939 113),Z7625,(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4190 u84 84)⟩,⟨⟨(R u29 Z1056 29),Z5550,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2243,(R (R Z6765 u68 68) u75 75),Z2243,Z2243⟩,⟨Z3246,(R (R Z7816 u40 40) u64 64),Z3246,Z3246⟩,(R (R Z4472 u91 91) u96 96)⟩,⟨⟨(R u29 Z1470 29),(R Z5742 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7014 u40 40),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3505,(R Z4775 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5215,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u39 Z1783 39),(R (R Z6290 u64 64) u75 75),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2720 113),Z7495,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3857⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5401 u84 84),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z2067,Z6584,Z2067,Z2067⟩,⟨Z2999,(R (R Z7667 u24 24) u108 108),Z2999,Z2999⟩,Z4251⟩,⟨⟨Z1135,(R Z5608 u90 90),Z1135,Z1135⟩,⟨(R u109 Z2316 109),(R (R Z6810 u40 40) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3321,(R Z7851 u64 64),Z3321,Z3321⟩,(R Z4534 u96 96)⟩,⟨⟨(R u93 Z1497 93),Z5800,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R (R Z7110 u24 24) u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591,(R (R Z4802 u72 72) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4808 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1502 29),Z5810,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),(R Z7146 u40 40),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3616⟩,⟨⟨(R u14 Z258 14),Z5229,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1811,(R Z6356 u24 24),Z1811,Z1811⟩,⟨(R u56 Z2748 56),(R (R Z7504 u24 24) u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3874⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5418 u90 90),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z6600 u64 64),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3026 124),(R (R Z7677 u24 24) u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R (R Z4270 u84 84) u96 96)⟩,⟨⟨Z1143,(R Z5620 u90 90),Z1143,Z1143⟩,⟨(R u109 Z2321 109),(R (R Z6819 u24 24) u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3327,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4839 u72 72) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1564 29),(R Z5992 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩,⟨⟨(R u39 Z309 39),(R Z5266 u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1838,Z6416,Z1838,Z1838⟩,⟨Z2787,(R (R Z7545 u40 40) u64 64),Z2787,Z2787⟩,(R (R Z3986 u72 72) u84 84)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z5468,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2157,(R (R Z6650 u64 64) u108 108),Z2157,Z2157⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R Z7753 u64 64) u108 108),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩,Z4352⟩,⟨⟨Z1190,(R (R Z5661 u91 91) u96 96),Z1190,Z1190⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R (R Z6856 u40 40) u68 68) u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3395,Z4604⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4867 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6056 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7324 u40 40) u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3733⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z5301,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1943,(R (R Z6466 u24 24) u108 108),Z1943,Z1943⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7590 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4024 u72 72)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5521 u91 91) u96 96),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2209,(R Z6700 u64 64),Z2209,Z2209⟩,⟨Z3205,(R Z7790 u64 64),Z3205,Z3205⟩,(R Z4444 u90 90)⟩,⟨⟨Z1317,(R Z5718 u96 96),Z1317,Z1317⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3464,Z4704⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5196 u84 84) u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1753,(R (R Z6188 u24 24) u74 74),Z1753,Z1753⟩,⟨(R u56 Z2647 56),(R (R (R Z7376 u40 40) u64 64) u75 75),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3793⟩,⟨⟨(R Z534 u12 12),(R (R Z5367 u84 84) u96 96),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1975,Z6548,Z1975,Z1975⟩,⟨Z2964,(R (R Z7653 u24 24) u108 108),Z2964,Z2964⟩,(R Z4210 u96 96)⟩,⟨⟨(R u93 Z1077 93),Z5586,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z6774 u68 68) u75 75),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3261,(R (R Z7826 u64 64) u108 108),Z3261,Z3261⟩,(R Z4508 u91 91)⟩,⟨⟨(R u93 Z1484 93),Z5756,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2471 80),(R Z7026 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3524,(R (R Z4784 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4816 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5845,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2518 113),(R Z7153 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩,⟨⟨(R u14 Z267 14),(R Z5237 u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1815,(R Z6374 u108 108),Z1815,Z1815⟩,⟨Z2769,(R (R Z7511 u24 24) u64 64),Z2769,Z2769⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5438 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z2115 109),(R Z6608 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3033 124),(R Z7733 u40 40),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4293 u84 84)⟩,⟨⟨Z1147,(R Z5636 u90 90),Z1147,Z1147⟩,⟨(R u109 Z2325 109),(R (R Z6823 u24 24) u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337,Z4561⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4847 u72 72) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1568 29),(R (R Z6004 u68 68) u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R (R Z7282 u64 64) u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩,⟨⟨(R u39 Z318 39),Z5271,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1856,Z6432,Z1856,Z1856⟩,⟨(R u56 Z2796 56),(R (R Z7551 u64 64) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R Z3995 u72 72)⟩,⟨⟨Z936,Z5475,Z936,Z936⟩,⟨Z2179,Z6664,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7761,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4402⟩,⟨⟨Z1197,(R Z5675 u91 91),Z1197,Z1197⟩,⟨(R u109 Z2358 109),(R (R Z6861 u40 40) u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3422,Z4652⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4875 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6078,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R Z7330 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩,⟨⟨(R u65 Z452 65),(R Z5335 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1951,(R Z6476 u24 24),Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7606 u40 40),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩,(R Z4030 u72 72)⟩,⟨⟨Z999,(R Z5535 u96 96),Z999,Z999⟩,⟨Z2229,(R (R Z6719 u24 24) u68 68),Z2229,Z2229⟩,⟨Z3209,(R (R Z7798 u40 40) u108 108),Z3209,Z3209⟩,(R Z4450 u90 90)⟩,⟨⟨Z1375,(R Z5724 u96 96),Z1375,Z1375⟩,⟨(R u109 Z2411 109),(R Z6958 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3489,Z4732⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z5202 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1760,(R Z6220 u74 74),Z1760,Z1760⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7387 u64 64) u75 75),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5375 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u39 Z1994 39),(R Z6566 u64 64),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 Z2975 124),(R (R (R Z7660 u24 24) u40 40) u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩,Z4218⟩,⟨⟨Z1105,(R (R Z5598 u90 90) u96 96),Z1105,Z1105⟩,⟨(R u45 Z2300 45),(R (R Z6798 u40 40) u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3296 124),Z7833,(R u124 Z3296 124),(R u124 Z3296 124)⟩,(R Z4516 u96 96)⟩,⟨⟨(R u93 Z1488 93),Z5772,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2482 u108 108),(R Z7059 u75 75),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3542,(R (R (R Z4788 u72 72) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4828 u72 72) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5868,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2524 49),Z7165,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5248 u91 91),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1821,Z6392,Z1821,Z1821⟩,⟨Z2779,(R Z7532 u108 108),Z2779,Z2779⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5453 u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2133,(R Z6616 u40 40),Z2133,Z2133⟩,⟨(R u124 Z3079 124),(R (R Z7741 u40 40) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R Z4306 u84 84)⟩,⟨⟨(R Z1171 u24 24),(R Z5645 u90 90),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z2330 45),(R (R Z6841 u68 68) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352,Z4572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4852 u72 72) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1595 93),(R Z6016 u68 68),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2556 113),(R (R Z7312 u40 40) u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3708⟩,⟨⟨Z343,Z5278,Z343,Z343⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6446 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u39 Z2804 39),Z7559,(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R (R Z4003 u72 72) u91 91)⟩,⟨⟨Z954,Z5498,Z954,Z954⟩,⟨(R (R Z2186 u74 74) u108 108),Z6676,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7770 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4422 u90 90) u91 91)⟩,⟨⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R Z5700 u91 91),(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2382,(R (R (R Z6868 u64 64) u68 68) u108 108),Z2382,Z2382⟩,Z3452,Z4666⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4888 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1712,(R Z6122 u24 24),Z1712,Z1712⟩,⟨(R u113 Z2605 113),(R (R (R Z7336 u24 24) u75 75) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3762⟩,⟨⟨(R u14 Z476 14),(R (R Z5347 u84 84) u90 90),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1963,(R Z6486 u24 24),Z1963,Z1963⟩,⟨(R u113 Z2927 113),Z7618,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4044 u72 72)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R Z5541 u96 96),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R (R Z2238 u75 75) u108 108),(R (R (R Z6756 u40 40) u68 68) u74 74),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R Z3235 u64 64),(R (R Z7807 u40 40) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R Z4468 u90 90)⟩,⟨⟨(R Z1382 u28 28),(R Z5737 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2424 109),(R (R Z7009 u40 40) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3498,(R (R Z4772 u72 72) u91 91)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5211 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1765,(R Z6256 u75 75),Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R Z7489 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3848⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5385 u84 84),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R u39 Z2000 39) u40 40),(R Z6576 u108 108),(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R u124 Z2986 124),(R (R Z7664 u24 24) u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩,Z4235⟩,⟨⟨Z1124,(R (R Z5603 u90 90) u96 96),Z1124,Z1124⟩,⟨(R u109 Z2313 109),(R (R Z6805 u64 64) u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,Z7844,Z3318,Z3318⟩,(R Z4528 u96 96)⟩,⟨⟨(R u93 Z1494 93),Z5782,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R Z7087 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3572,(R (R Z4798 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4833 u72 72) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1554 29),(R Z5978 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R (R Z7203 u24 24) u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3647⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z5258 u96 96),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1828,(R Z6400 u64 64),Z1828,Z1828⟩,⟨(R Z2783 u120 120),(R Z7541 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3946⟩,⟨⟨Z894,(R Z5458 u96 96),Z894,Z894⟩,⟨Z2150,(R Z6632 u108 108),Z2150,Z2150⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7748 u108 108),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩,Z4332⟩,⟨⟨Z1179,(R (R Z5654 u91 91) u96 96),Z1179,Z1179⟩,⟨(R u45 Z2334 45),(R (R Z6848 u40 40) u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372,Z4588⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4858 u72 72) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6028 u64 64) u68 68),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R (R Z7319 u64 64) u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3725⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5293,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u109 Z1906 109),(R Z6458 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7571 u24 24) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4009 u72 72)⟩,⟨⟨Z962,(R Z5511 u90 90),Z962,Z962⟩,⟨Z2197,(R Z6688 u64 64),Z2197,Z2197⟩,⟨Z3183,(R Z7776 u108 108),Z3183,Z3183⟩,(R Z4430 u90 90)⟩,⟨⟨(R u29 Z1255 29),(R Z5711 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2386 45),(R Z6875 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3458,Z4688⟩⟩,⟨⟨⟨Z153,(R Z4896 u72 72),Z153,Z153⟩,⟨Z1749,Z6156,Z1749,Z1749⟩,⟨(R u113 Z2615 113),(R Z7357 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3767⟩,⟨⟨Z528,(R (R Z5361 u84 84) u91 91),Z528,Z528⟩,⟨Z1971,Z6536,Z1971,Z1971⟩,⟨Z2942,(R Z7629 u64 64),Z2942,Z2942⟩,Z4199⟩,⟨⟨(R u29 Z1057 29),Z5558,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2247,(R (R Z6766 u68 68) u75 75),Z2247,Z2247⟩,⟨Z3255,(R (R Z7817 u40 40) u64 64),Z3255,Z3255⟩,(R Z4486 u91 91)⟩,⟨⟨(R u29 Z1472 29),(R Z5745 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7015 u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3506,(R Z4777 u72 72)⟩⟩,⟨⟨⟨Z244,Z5216,Z244,Z244⟩,⟨(R u39 Z1784 39),(R (R Z6292 u64 64) u75 75),(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨Z2731,Z7496,Z2731,Z2731⟩,Z3861⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5402 u84 84),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6586,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z3012,(R (R Z7670 u24 24) u108 108),Z3012,Z3012⟩,Z4252⟩,⟨⟨Z1136,(R Z5612 u90 90),Z1136,Z1136⟩,⟨(R u109 Z2317 109),(R (R Z6811 u68 68) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3323,(R Z4535 u96 96)⟩,⟨⟨(R u93 Z1498 93),Z5801,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3595,(R Z4803 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20344 ok20344)
