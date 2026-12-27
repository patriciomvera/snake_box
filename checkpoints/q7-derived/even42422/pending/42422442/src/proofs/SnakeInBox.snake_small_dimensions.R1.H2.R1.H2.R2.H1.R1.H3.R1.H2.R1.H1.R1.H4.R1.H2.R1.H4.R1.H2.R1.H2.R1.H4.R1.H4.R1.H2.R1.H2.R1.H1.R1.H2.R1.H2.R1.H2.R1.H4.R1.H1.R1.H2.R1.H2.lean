import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s23322 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954842291477438480) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 138550545711156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7305649324896429572116) (lf 1630279) (lf 1630279)) (lf 15638241481)) (node (node (lf 900803498022584452) (lf 878297596391964716) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 131403384971407) (lf 900815588220796974) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 8781478931584518651940) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104664576181)) (node (node (lf 114910844559503) (lf 6420241635954756255760) (lf 114910844559503) (lf 114910844559503)) (node (lf 31339772796967) (lf 792723704772952100) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 9076734929752535203888) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3416479)) (node (node (lf 3825410069) (lf 9297942723055982067736) (lf 3825410069) (lf 3825410069)) (node (lf 4362575917) (lf 7305703363693911605260) (lf 4362575917) (lf 4362575917)) (node (lf 794705) (lf 8781713156148537688168) (lf 794705) (lf 794705)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 954870333587488792) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 117661166649416) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 8560181044298291658772) (lf 57729796874311) (lf 57729796874311)) (lf 8389500973)) (node (node (lf 112711552835723) (lf 900827140743299136) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477613) (lf 8265105220901695832128) (lf 4362477613) (lf 4362477613)) (node (lf 44535523123217) (lf 9076734923155465437220) (lf 44535523123217) (lf 44535523123217)) (lf 16577781975)) (node (node (lf 46732801155093) (lf 7084369458605781860368) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 891809493645049904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696393) (lf 8707755016679445807160) (lf 696393) (lf 696393)) (lf 3490079)) (node (node (lf 86441664369572064459407374) (lf 7896107267041817853976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 8707754992490189996044) (lf 4228309023) (lf 4228309023)) (lf 1990887) (lf 3277145))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 138553498501216) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747652) (lf 9076590800270807924758) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 7449927727)) (node (node (lf 81604190059559036492267526) (lf 954875284275494988) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 7717969971) (lf 882790748511567884) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734800) (lf 8560226090190170095654) (lf 123159329734800) (lf 123159329734800)) (lf 14020088513050675347516)) (node (node (lf 954862087250813060) (lf 9298113855443775946768) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11511056563710617616408) (lf 1062957274601717828) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827027) (lf 9002902928456405270596) (lf 1827027) (lf 1827027)) (lf 3359023)) (node (node (lf 6510092313) (lf 10603839518) (lf 6510092313) (lf 6510092313)) (node (lf 141300197728433) (lf 6789140487533087719438) (lf 141300197728433) (lf 141300197728433)) (lf 6778560549) (lf 3482023))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 7896017206044386557996) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 1153012775078117412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1657385143260479536)) (node (node (lf 783713206178758790) (lf 98965710602256) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 1071941932995690510) (lf 101716973740197) (lf 101716973740197)) (node (lf 990909030104334484) (lf 7674728336952530599984) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248936127)) (node (node (lf 118208171532435) (lf 6641539518842936737816) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 6051171644292049518604) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 9076734941847163109446) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 15369347237) (lf 98967723868206) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1153018271159943182) (lf 1613893) (lf 1613893)) (lf 7986798631) (lf 684626312694005776)))) (node (node (node (node (lf 1204357) (lf 1008895936393117712) (lf 1204357) (lf 1204357)) (node (lf 15637733541) (lf 117659958689846) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 9002749779680795328532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726091)) (node (node (lf 13624254603) (lf 918828892922937388) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 7084369478396991160372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 7674728330355460833316) (lf 61028331806735) (lf 61028331806735)) (lf 1135041812513980628)) (node (node (lf 936845489248256140) (lf 7822194185559232315408) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93694038668630720082395158) (lf 1062939682415673380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 9076843016143592292400) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3383707)) (node (node (lf 10268893333) (lf 7822230218754297856024) (lf 10268893333) (lf 10268893333)) (node (lf 8389107757) (lf 8781442889593360089100) (lf 8389107757) (lf 8389107757)) (lf 140752589668572) (lf 3375437))) (node (node (node (lf 4630618117) (lf 10603749406) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028805) (lf 9003074038853966594068) (lf 7047028805) (lf 7047028805)) (lf 130307900154029)) (node (node (lf 774698310208405636) (lf 1008911880586788928) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 8265105225299742343240) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 9003056033251550101540) (lf 5436448841) (lf 5436448841)) (lf 7986913337)) (node (node (lf 10182981059645284720644) (lf 9297978747454954586128) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9076653869361651826838) (lf 1071953478740197424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794649) (lf 9002947957855609290808) (lf 794649) (lf 794649)) (lf 3227941)) (node (node (lf 999886538786652302) (lf 9298077831044803428376) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 8781587004781436207116) (lf 12953575583) (lf 12953575583)) (lf 1925315) (lf 3490139))) (node (node (node (lf 2617368583) (lf 13422362691) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 9297942726354516951070) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 7674737329858134196246) (lf 13758980235) (lf 13758980235)) (lf 131407344877742)) (node (node (lf 87420906365067) (lf 6420151563962208682000) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388627) (lf 1062934733606715404) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9076734924254977064998) (lf 14430150867) (lf 14430150867)) (lf 141304224719085)) (node (node (lf 47832447000599) (lf 95667712540696) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 1044943975603830854) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 8707800059272789360708) (lf 1728667) (lf 1728667)) (lf 3522863)) (node (node (lf 319523) (lf 138549069316126) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 8560027918612425900046) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638241445) (lf 3449251))) (node (node (node (lf 1253511) (lf 15033172035) (lf 1253511) (lf 1253511)) (node (lf 61026184060943) (lf 7896071249239915102252) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871693) (lf 7674638258362913259556) (lf 130305886871693) (lf 130305886871693)) (lf 1990771)) (node (node (lf 44531361898509) (lf 112159850332176) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573461) (lf 936833944576983060) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653250196) (lf 9002893910262034235440) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 135255903944894)) (node (node (lf 6715326495144419672198) (lf 711652309242986520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548467) (lf 9002677717688710758412) (lf 1548467) (lf 1548467)) (node (lf 6510338079) (lf 9003074066341757288518) (lf 6510338079) (lf 6510338079)) (lf 3440961)) (node (node (lf 125905692565637) (lf 11677581358) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 7674737325460087685134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 13087408144)))) (node (node (node (node (lf 1204359) (lf 734173610880778264) (lf 1204359) (lf 1204359)) (node (lf 1450149) (lf 12885540928) (lf 1450149) (lf 1450149)) (node (lf 1035937878814244998) (lf 9002803822876323872788) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 15772246187)) (node (node (lf 7453250302387237781643) (lf 1135001675037114412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 7896161325630509187124) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 8707755005684329529380) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 9298262528114529304756)) (node (node (lf 12013707411) (lf 7379481334988652527632) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 936839992360697894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167513) (lf 1153055656837546032) (lf 5839167513) (lf 5839167513)) (lf 3293453)) (node (node (lf 101165338640532) (lf 819738700300075032) (lf 101165338640532) (lf 101165338640532)) (node (lf 12685058221) (lf 7231952416195958210572) (lf 12685058221) (lf 12685058221)) (lf 843843) (lf 3359055))) (node (node (node (lf 1155205) (lf 13087637548) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 14362001486) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 6789140491931134230550) (lf 13490512069) (lf 13490512069)) (lf 1135037413930598604)) (node (node (lf 918828891447050372) (lf 109962102161480) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702673) (lf 9298167936022699835476) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 1153051257985663012) (lf 5436416017) (lf 5436416017)) (lf 958569)) (node (node (lf 99516071190661) (lf 7896107262643771342864) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 140749300785200) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 9076843020541638803512) (lf 761931) (lf 761931)) (lf 3211559)) (node (node (lf 2080579601) (lf 8265105198911463276568) (lf 2080579601) (lf 2080579601)) (node (lf 1564855) (lf 9003074034455920082956) (lf 1564855) (lf 1564855)) (lf 8929278100447367282850) (lf 3195235))) (node (node (node (lf 1171591) (lf 13691805772) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 7896107270340352737310) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9076734915458884042774) (lf 42336231399437) (lf 42336231399437)) (lf 7449944145)) (node (node (lf 96217938927759) (lf 7526956208386795044880) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 738675560569667598) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 7674674293757002055728) (lf 1744981) (lf 1744981)) (lf 1153060609204256988)) (node (node (lf 118207768879251) (lf 109961363914776) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526425) (lf 1044949473161969744) (lf 12953526425) (lf 12953526425)) (node (lf 6510321741) (lf 1153035866970128452) (lf 6510321741) (lf 6510321741)) (lf 3359031)) (node (node (lf 1466531) (lf 105564659515436) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 9076536752677232869390) (lf 565315) (lf 565315)) (lf 16443547845) (lf 3391869))) (node (node (node (lf 13490069637) (lf 16913031292) (lf 13490069637) (lf 13490069637)) (node (lf 91277957943850287122169894) (lf 8265060173910305767468) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 9002803831672416895012) (lf 130306155323533) (lf 130306155323533)) (lf 16577880275)) (node (node (lf 3288473613) (lf 123154966773776) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 792716001010737174) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 8707755012281399296048) (lf 7986667543) (lf 7986667543)) (lf 141304224555201)) (node (node (lf 7896026205551489900678) (lf 7084324427007554584600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564843) (lf 6789140486433576091660) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 8781695128555888640080) (lf 15101321431) (lf 15101321431)) (lf 3178821)) (node (node (lf 56628540203047) (lf 138550143057966) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 9002947934765865107470) (lf 125908377215173) (lf 125908377215173)) (lf 16577781959) (lf 783715955024183312)))) (node (node (node (node (lf 1335435) (lf 878301993096364056) (lf 1335435) (lf 1335435)) (node (lf 1515697) (lf 138551351017536) (lf 1515697) (lf 1515697)) (node (lf 44535120453701) (lf 9076626827968315326484) (lf 44535120453701) (lf 44535120453701)) (lf 7315742765)) (node (node (lf 9887797105876965343236) (lf 918841538044854318) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416622097) (lf 900819986267308086) (lf 35737416622097) (lf 35737416622097)) (node (lf 44535523156041) (lf 8560226089090658467876) (lf 44535523156041) (lf 44535523156041)) (lf 7986798647)) (node (node (lf 1220629) (lf 9297942718657935556624) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 828759092217905179) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839069209) (lf 8707746009480191049784) (lf 5839069209) (lf 5839069209)) (lf 3277077)) (node (node (lf 1269907) (lf 864774696573861912) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 8781478918390379118604) (lf 4362592311) (lf 4362592311)) (lf 1990885) (lf 3539279))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8560027923010472411158) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413527748780)) (node (node (lf 25840603766799) (lf 1135017070347386952) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751766673) (lf 738675560435449868) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724066449) (lf 7674638259462424887334) (lf 114912724066449) (lf 114912724066449)) (lf 1024123)) (node (node (lf 810731505810817156) (lf 9298077826646756917264) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35737953542169) (lf 1098979474550980664) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 9076897063737167347768) (lf 1827037) (lf 1827037)) (lf 3162411)) (node (node (lf 6509813777) (lf 100066161770526) (lf 6509813777) (lf 6509813777)) (node (lf 1581121) (lf 6051207674188580175886) (lf 1581121) (lf 1581121)) (lf 7315693637) (lf 3285391))) (node (node (node (lf 10134610055) (lf 14228414548) (lf 10134610055) (lf 10134610055)) (node (lf 8707655931444491223180) (lf 783720898397323308) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 7674593222366639472676) (lf 59928551661581) (lf 59928551661581)) (lf 7315726385)) (node (node (lf 711647915559436422) (lf 9297843639466133225488) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864341) (lf 891797947900542990) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319301) (lf 9002839867066505691184) (lf 134704470319301) (lf 134704470319301)) (lf 1139544861982818492)) (node (node (lf 100615582834823) (lf 117657945423896) (lf 100615582834823) (lf 100615582834823)) (node (lf 499739) (lf 1071984265065775208) (lf 499739) (lf 499739)) (node (lf 8389369933) (lf 8560226107782356140102) (lf 8389369933) (lf 8389369933)) (lf 3178809)) (node (node (lf 10773348927598900822020) (lf 116559775957036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 7305703364793423233038) (lf 1614019) (lf 1614019)) (lf 7047274535) (lf 3506557))) (node (node (node (lf 1253521) (lf 864780749256523806) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 7379517380278345973806) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 7305739405685070168100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8389566517)) (node (node (lf 9731956877) (lf 7379409277394614468624) (lf 9731956877) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 1062934734277804054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164807) (lf 8560226095687728234544) (lf 135804116164807) (lf 135804116164807)) (lf 3195139)) (node (node (lf 1677910037) (lf 7379481339386699038744) (lf 1677910037) (lf 1677910037)) (node (lf 1400987) (lf 8560027917512914272268) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 9003074071839315427408) (lf 14967038111) (lf 14967038111)) (lf 3293509)) (node (node (lf 12282355879) (lf 12080234548) (lf 12282355879) (lf 12282355879)) (node (lf 7822338331541218279556) (lf 1153051256509267982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 860263) (lf 918813493921603600))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870333050617872) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 7674584206371291693076) (lf 47834058006599) (lf 47834058006599)) (lf 128108541542600)) (node (node (lf 1006739467) (lf 810742501865848876) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 963865983540903982) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898083468) (lf 9076626836764408348708) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104664461525)) (node (node (lf 11879456909) (lf 7084324422609508073488) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 882795697320525860) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1153035865627951152) (lf 999917328870719638) (lf 999917328870719638)) (lf 3449251)) (node (node (lf 204821) (lf 6715425574329711493144) (lf 204821) (lf 204821)) (node (lf 8389140541) (lf 7674638245168773726220) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490641) (lf 9003074085033454960744) (lf 141302345490641) (lf 141302345490641)) (lf 3260743))) (node (node (node (lf 1089541) (lf 963877532842246168) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 123158724870216) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 9002902902068126203924) (lf 7047028807) (lf 7047028807)) (lf 7315497005)) (node (node (lf 95117487743109) (lf 918839888039215168) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 918844280381472840) (lf 3288702993) (lf 3288702993)) (node (lf 6510223439) (lf 1153035864822644772) (lf 6510223439) (lf 6510223439)) (lf 16577650871)) (node (node (lf 46732801122309) (lf 7379517363785671557136) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 936845489918836784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5704851481) (lf 9002902921859335503928) (lf 5704851481) (lf 5704851481)) (lf 3277089)) (node (node (lf 105014031999119) (lf 8265042148516679974936) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228243487) (lf 1153030365653811212) (lf 4228243487) (lf 4228243487)) (lf 1892547) (lf 3359067))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 7527046288075924013086) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 9002839852772854530070) (lf 1663051) (lf 1663051)) (lf 7449731119)) (node (node (lf 81605370651179753903570950) (lf 83572547584016) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12282405043) (lf 891797947766325260) (lf 12282405043) (lf 12282405043)) (node (lf 123159329702032) (lf 8707800042780114944038) (lf 123159329702032) (lf 123159329702032)) (lf 14020088513050675216444)) (node (node (lf 1237015) (lf 8265105194513416765456) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1071964473856475204) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 9076689904751377694788) (lf 1827019) (lf 1827019)) (lf 3408175)) (node (node (lf 6510092305) (lf 116558836432926) (lf 6510092305) (lf 6510092305)) (node (lf 141300197695665) (lf 7231862345302922264590) (lf 141300197695665) (lf 141300197695665)) (lf 15906709733) (lf 3539313))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 9297969755648862617644) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 6789194542823244169252) (lf 114912724082885) (lf 114912724082885)) (lf 1657385143260282928)) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 134702591025331) (lf 140747891392526) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653364884) (lf 8560172052492199690288) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140753999085790)) (node (node (lf 100615985488007) (lf 7084261376612771282968) (lf 100615985488007) (lf 100615985488007)) (node (lf 1007659) (lf 6493893502061884063756) (lf 1007659) (lf 1007659)) (node (lf 16980353237) (lf 1153035867104346182) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 12148056197) (lf 105564793733166) (lf 12148056197) (lf 12148056197)) (node (lf 46734412161093) (lf 8560117990604973473806) (lf 46734412161093) (lf 46734412161093)) (lf 6912794663) (lf 878285499884830736)))) (node (node (node (node (lf 1335429) (lf 10939990040) (lf 1335429) (lf 1335429)) (node (lf 1450151) (lf 123157516910646) (lf 1450151) (lf 1450151)) (node (lf 127008023060679) (lf 9002758786880050085908) (lf 127008023060679) (lf 127008023060679)) (lf 15906726059)) (node (node (lf 11476787339) (lf 918841537910636588) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715651726) (lf 9297978767246163886132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 8560172045895129923620) (lf 61028197523471) (lf 61028197523471)) (lf 1135041812513980596)) (node (node (lf 1204243) (lf 9297933711458680799248) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1071946881670430756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8781713125362212110384) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 101715094462613) (lf 8264952076524132401176) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 9002803818478277361676) (lf 12953559221) (lf 12953559221)) (lf 1153045214564942032) (lf 3391821))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (node (lf 11745468587) (lf 117661435084876) (lf 11745468587) (lf 11745468587)) (node (lf 7047094345) (lf 1153055654958497812) (lf 7047094345) (lf 7047094345)) (lf 139104127590573)) (node (node (lf 918813498284261508) (lf 1135012670153392192) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751783085) (lf 1135019264605536332) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388905489) (lf 9076843009546522525732) (lf 44535388905489) (lf 44535388905489)) (lf 974953)) (node (node (lf 99516071190675) (lf 7379562399781945344016) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 1098975076504469552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 598041) (lf 9076734934150581715000) (lf 598041) (lf 598041)) (lf 3309861)) (node (node (lf 999903581552459926) (lf 1008889885857792024) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581247) (lf 9002947933666353479692) (lf 1581247) (lf 1581247)) (lf 1925283) (lf 3318163))) (node (node (node (lf 4764852231) (lf 13423370312) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 864777995108745246) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 8560181045397803286550) (lf 15772246155) (lf 15772246155)) (lf 7449976937)) (node (node (lf 96216999387275) (lf 6715299469142098378768) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 1071941932861472780) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 1153035864956862502) (lf 16309199059) (lf 16309199059)) (lf 141304224719069)) (node (node (lf 47832447049751) (lf 98966247473176) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953526453) (lf 1062958374113345606) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 8781587035567761784900) (lf 1663131) (lf 1663131)) (lf 3244337)) (node (node (lf 1351843) (lf 95669054717996) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 8707601871202370748430) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16443613413) (lf 3187075))) (node (node (node (lf 1646727) (lf 15033983072) (lf 1646727) (lf 1646727)) (node (lf 61026049810471) (lf 8265006130714777223212) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 8560081973902582349860) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691)) (node (node (lf 3288473615) (lf 9664315408) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 1062934734143586324) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 1153029268558086192) (lf 1761367) (lf 1761367)) (lf 17249050849)) (node (node (lf 7895918115861830975622) (lf 7822131139562495524888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548459) (lf 6051207673089068548108) (lf 1548459) (lf 1548459)) (node (lf 6376054863) (lf 1153051260267364422) (lf 6376054863) (lf 6376054863)) (lf 3473729)) (node (node (lf 8412526040113556504708) (lf 116559910174766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 8560181040999756775438) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527) (lf 711647910458277904)))) (node (node (node (node (lf 1335431) (lf 878288798956634136) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 116561118134336) (lf 1515685) (lf 1515685)) (node (lf 8486466154191170060422) (lf 7305739396888977145876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1071986469458493610)) (node (node (lf 1155085) (lf 864786796906020910) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 8265096207105371308084) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 8781541981979301953572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1135041811574325428)) (node (node (lf 14161191059) (lf 7527055287578597376016) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1044926383417786406) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272585) (lf 7305793459875714990136) (lf 6510272585) (lf 6510272585)) (lf 3211535)) (node (node (lf 1269787) (lf 8264961083723387158552) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 7674674273965792755724) (lf 16980091061) (lf 16980091061)) (lf 106994141370981130044981282) (lf 3408207))) (node (node (node (lf 1220741) (lf 11678277678) (lf 1220741) (lf 1220741)) (node (lf 15772016811) (lf 15033172046) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 7231862349700968775702) (lf 128107132035271) (lf 128107132035271)) (lf 1135037413930598572)) (node (node (lf 918828891648401540) (lf 109956397858883) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751783057) (lf 129752774959212) (lf 106114751783057) (lf 106114751783057)) (node (lf 6510223377) (lf 1153055656032239652) (lf 6510223377) (lf 6510223377)) (lf 958521)) (node (node (lf 117108257235077) (lf 8265042144118633463824) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 882806692436803640) (lf 3825655861) (lf 3825655861)) (node (lf 761883) (lf 9003074058645175894072) (lf 761883) (lf 761883)) (lf 3227943)) (node (node (lf 4362330137) (lf 94568603549726) (lf 4362330137) (lf 4362330137)) (node (lf 12819226783) (lf 1153051256375050252) (lf 12819226783) (lf 12819226783)) (lf 1876069) (lf 3309923))) (node (node (node (lf 1237127) (lf 1335374) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 8265042151815214858270) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162629) (lf 6494001601647080685604) (lf 59928820162629) (lf 59928820162629)) (lf 7449944113)) (node (node (lf 96217938911371) (lf 684626313432203280) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 747682759824424974) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852433477) (lf 8560118009296671146032) (lf 7852433477) (lf 7852433477)) (lf 1153060609204256956)) (node (node (lf 87421443301511) (lf 112160387203096) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495992472) (lf 1062963871671484496) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8389402717) (lf 1153049061109858372) (lf 8389402717) (lf 8389402717)) (lf 3408183)) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1153011674090078222) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3416479))) (node (node (node (lf 1253509) (lf 774708756708950046) (lf 1253509) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 9298167914032467279916) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306960629957) (lf 9076590807967389319204) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243)) (node (node (lf 5435957261) (lf 138548129792016) (lf 5435957261) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 792718756635082774) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 47834326425623) (lf 8781541988576371720240) (lf 47834326425623) (lf 47834326425623)) (lf 141304157438144)) (node (node (lf 7896026205551422750854) (lf 7527046284777389129752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 7231862344203410636812) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 9003056057440805912656) (lf 1843423) (lf 1843423)) (lf 3195205)) (node (node (lf 10846928735012479320070) (lf 105565196386356) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 1153035863346249742) (lf 117111478853765) (lf 117111478853765)) (lf 16577781927) (lf 878297594512916496)))) (node (node (node (node (lf 1597579) (lf 918817891968114712) (lf 1597579) (lf 1597579)) (node (lf 1908913) (lf 112163608428616) (lf 1908913) (lf 1908913)) (node (lf 4899528773) (lf 7305793440084505690132) (lf 4899528773) (lf 4899528773)) (lf 68726792478797)) (node (node (lf 81000834017446539126980612) (lf 95668451000366) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477615) (lf 900825483825446976) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 8707800041680603316260) (lf 5436465229) (lf 5436465229)) (lf 7986667575)) (node (node (lf 29138736029715) (lf 7527082309176361648144) (lf 29138736029715) (lf 29138736029715)) (node (lf 135802102669463) (lf 828759098861748272) (lf 135802102669463) (lf 135802102669463)) (node (lf 712729) (lf 9002893914660080746552) (lf 712729) (lf 712729)) (lf 3359007)) (node (node (lf 1269899) (lf 8265006119719660945432) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 9002839847275296391180) (lf 4362592303) (lf 4362592303)) (lf 1876163) (lf 3244369))) (node (node (node (lf 11074117765) (lf 12215148598) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 138552693194836) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 8781388851895389683734) (lf 14027399365) (lf 14027399365)) (lf 1957999)) (node (node (lf 43432789811215) (lf 112161125417036) (lf 43432789811215) (lf 43432789811215)) (node (lf 12953460881) (lf 747682759690207244) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556881) (lf 1153018272770555942) (lf 123709085556881) (lf 123709085556881)) (lf 1007723)) (node (node (lf 954846693886673028) (lf 963849490866487312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543157) (lf 891820488761327684) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1153055657374416952) (lf 1810643) (lf 1810643)) (lf 3375405)) (node (node (lf 6510092319) (lf 105563719991326) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 9076473702282449567758) (lf 4362543153) (lf 4362543153)) (lf 7315693605) (lf 3375473))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486540) (lf 8264925065921484406828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 8560036937906308562980) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315529777)) (node (node (lf 783705509597364358) (lf 86871082516496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64324987297813) (lf 936833944174329870) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 9076626843361478115376) (lf 134705007206597) (lf 134705007206597)) (lf 17249001711)) (node (node (lf 118207768879239) (lf 123155503644696) (lf 118207768879239) (lf 118207768879239)) (node (lf 1007677) (lf 1071986464089030764) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 8707800060372300988486) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 88255274414894044026257412) (lf 117659287601196) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 7674638246268285353998) (lf 1630403) (lf 1630403)) (lf 7449927751) (lf 3539325))) (node (node (node (lf 13490135185) (lf 89620801503262) (lf 13490135185) (lf 13490135185)) (node (lf 131403519221903) (lf 8264961095818015064110) (lf 131403519221903) (lf 131403519221903)) (node (lf 8117504253868195217548) (lf 7674674287159932289060) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852433461)) (node (node (lf 97316511015053) (lf 7526983229984559317008) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857884217955877012) (lf 1071941933532561430) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 118211661586583) (lf 8707800048277673082928) (lf 118211661586583) (lf 118211661586583)) (lf 3219847)) (node (node (lf 3825410071) (lf 7527055291976643887128) (lf 3825410071) (lf 3825410071)) (node (lf 855787295240175770) (lf 9002749775282748817420) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1826975) (lf 1153051260938453072) (lf 1826975) (lf 1826975)) (lf 3342661)) (node (node (lf 11745419399) (lf 116560312827956) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 6125057704176870785044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 860261) (lf 918841536031588368))))) (node (node (node (node (node (lf 1106053) (lf 963849490866397200) (lf 1106053) (lf 1106053)) (node (lf 12416508069) (lf 109963377180726) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 8560027921910960783380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133265261412394)) (node (node (lf 9597722763) (lf 864785697394393132) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1135002771931119662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806791) (lf 1153022670682914852) (lf 61028331806791) (lf 61028331806791)) (lf 139104664461493)) (node (node (lf 14026940557) (lf 7527046280379342618640) (lf 14026940557) (lf 14026940557)) (node (lf 65424767508519) (lf 891802896575283236) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108007568553951382) (lf 8707908134668730171440) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3482023)) (node (node (lf 3825410069) (lf 7084360455804573614104) (lf 3825410069) (lf 3825410069)) (node (lf 4094074925) (lf 8560081960708442816524) (lf 4094074925) (lf 4094074925)) (node (lf 141302345474257) (lf 9076897090125446414440) (lf 141302345474257) (lf 141302345474257)) (lf 3293511))) (node (node (node (lf 1409392645) (lf 1008913529116033048) (lf 1409392645) (lf 1409392645)) (node (lf 3154468875) (lf 138551887888456) (lf 3154468875) (lf 3154468875)) (node (lf 5436416069) (lf 8707800032884510294036) (lf 5436416069) (lf 5436416069)) (lf 68726792233005)) (node (node (lf 112711552868493) (lf 918839882200670272) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477585) (lf 963880277192065096) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412305) (lf 8707908128071660404772) (lf 53331750412305) (lf 53331750412305)) (lf 1112522164304265398)) (node (node (lf 10182981044251920580612) (lf 7527091316375616405520) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651925142) (lf 1044931880975925296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 696345) (lf 8560226100085774745656) (lf 696345) (lf 696345)) (lf 3178789)) (node (node (lf 122606218043535) (lf 918817892102406168) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 8560226075896518934540) (lf 12953575607) (lf 12953575607)) (lf 1892515) (lf 3391835))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 7084333437505344225310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 7305793441184017317910) (lf 5302231115) (lf 5302231115)) (lf 16040943791)) (node (node (lf 81605370723237347941498886) (lf 5829855753602429288464) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170899) (lf 936833944040112140) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8781587019075087368230) (lf 1728595) (lf 1728595)) (lf 14020088513050138345532)) (node (node (lf 30238650343447) (lf 86871619387416) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107974297) (lf 1098986071620747332) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 1153030369411907652) (lf 1826971) (lf 1826971)) (lf 3457327)) (node (node (lf 1297089473536000016) (lf 117658348077086) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 869299194305118384) (lf 7305649321597894688782) (lf 869299194305118384) (lf 869299194305118384)) (lf 16443580645) (lf 3252619))) (node (node (node (lf 1187975) (lf 15033172003) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 7822239236948668891180) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082829) (lf 7231916400593078714404) (lf 114912724082829) (lf 114912724082829)) (lf 1657385142991847472)) (node (node (lf 1140973581) (lf 105562780467216) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 738675560972320788) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 8707746005082144538672) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140753998954686)) (node (node (lf 118208171532423) (lf 7379409281792660979736) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 7674485122781442850828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 9076843028238220197958) (lf 16980353229) (lf 16980353229)) (lf 3375425)) (node (node (lf 99517413499013) (lf 109962840309806) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 9002839848374808018958) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040927463) (lf 10939924496)))) (node (node (node (node (lf 1597573) (lf 10201096216) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 109964048269376) (lf 1515687) (lf 1515687)) (node (lf 118210990497927) (lf 6789194534027151147028) (lf 118210990497927) (lf 118210990497927)) (lf 16040943819)) (node (node (lf 13624270987) (lf 94568939372588) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715618958) (lf 8265006135112823734324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 7674737337554715590692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135041812513849524)) (node (node (lf 1543675923) (lf 6715398548333900709904) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 792724804284579878) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5839167561) (lf 9003074054247129382960) (lf 5839167561) (lf 5839167561)) (lf 3244301)) (node (node (lf 12416393367) (lf 7084369463003828371480) (lf 12416393367) (lf 12416393367)) (node (lf 12953559213) (lf 9076590794773249785868) (lf 12953559213) (lf 12953559213)) (lf 140752589668560) (lf 3457357))) (node (node (node (lf 4630683653) (lf 11544059948) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 123158993305676) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 6125057705276382412822) (lf 114912455614661) (lf 114912455614661)) (lf 130307497500845)) (node (node (lf 7527046280383705464964) (lf 918844280247222339) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524526737) (lf 9298167931624653324364) (lf 97318524526737) (lf 97318524526737)) (node (lf 6510223437) (lf 1153049058962374692) (lf 6510223437) (lf 6510223437)) (lf 7986815033)) (node (node (lf 117108257235091) (lf 8265006115321614434320) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 1107982275759226928) (lf 1515577) (lf 1515577)) (node (lf 12691792315561036808216) (lf 1153035866164822072) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3326245)) (node (node (lf 999903581552459918) (lf 1134990677303214104) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292335) (lf 9076734909961325903884) (lf 12819292335) (lf 12819292335)) (lf 1990851) (lf 3514795))) (node (node (node (lf 4764917767) (lf 13691543628) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 8265006123018195828766) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 8560226081394077073430) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449976913)) (node (node (lf 87420906365063) (lf 7084234350616960499728) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308920467) (lf 1098963530625744908) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 7231952435987167510576) (lf 14295916691) (lf 14295916691)) (lf 141304224653533)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (node (lf 106115288703129) (lf 1071965573368102982) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920077649821850) (lf 9002947964452679057476) (lf 999920077649821850) (lf 999920077649821850)) (lf 3391797)) (node (node (lf 1368227) (lf 98967589650476) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119024) (lf 8781388847497343172622) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906676933) (lf 3219847))) (node (node (node (lf 10268844165) (lf 16912769148) (lf 10268844165) (lf 10268844165)) (node (lf 61026049777679) (lf 7527172396562072010796) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 8707655926492527198244) (lf 114912724033677) (lf 114912724033677)) (lf 16443662547)) (node (node (lf 5435957263) (lf 116557896908816) (lf 5435957263) (lf 5435957263)) (node (lf 134702591025301) (lf 738675561106538518) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986667591) (lf 7674737344151785357360) (lf 7986667591) (lf 7986667591)) (lf 17249050817)) (node (node (lf 7896026205551489900690) (lf 8264852997332330070040) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548443) (lf 6125057699778824273932) (lf 1548443) (lf 1548443)) (node (lf 6376054815) (lf 9076897071433748742214) (lf 6376054815) (lf 6376054815)) (lf 3522881)) (node (node (lf 1368103) (lf 117659421818926) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 8560226076996030562318) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047) (lf 774708755769425936)))) (node (node (node (node (lf 1597575) (lf 783709902542848024) (lf 1597575) (lf 1597575)) (node (lf 15637880997) (lf 117660629778496) (lf 15637880997) (lf 15637880997)) (node (lf 1035945575395639430) (lf 7674674278363839266836) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613)) (node (node (lf 42334217707533) (lf 900815593925050414) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189365777) (lf 9298167918430513791028) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 9076689887159191650340) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2023543)) (node (node (lf 12013723795) (lf 783705505234534416) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1062940781927301158) (lf 135802102669491) (lf 135802102669491)) (node (lf 794711) (lf 7674728341350577111096) (lf 794711) (lf 794711)) (lf 3244303)) (node (node (lf 253979) (lf 7379562404179991855128) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 8560117989505461846028) (lf 16980091053) (lf 16980091053)) (lf 1892581) (lf 3440975))) (node (node (node (lf 1351813) (lf 11677491246) (lf 1351813) (lf 1351813)) (node (lf 15771984011) (lf 16912449614) (lf 15771984011) (lf 15771984011)) (node (lf 14027399367) (lf 7305649325995941199894) (lf 14027399367) (lf 14027399367)) (lf 1067481769849749676)) (node (node (lf 1171471) (lf 109964249645128) (lf 1171471) (lf 1171471)) (node (lf 12953460909) (lf 698136016963354636) (lf 12953460909) (lf 12953460909)) (node (lf 101553310987325458780586000) (lf 7231916401692590342182) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 860217)) (node (node (lf 117110136316053) (lf 9298059812248247402512) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543159) (lf 936849887965347896) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1153051259327840312) (lf 778315) (lf 778315)) (lf 3309863)) (node (node (lf 6509813785) (lf 95668115193886) (lf 6509813785) (lf 6509813785)) (node (lf 1564847) (lf 1153055654421626892) (lf 1564847) (lf 1564847)) (lf 7047258181) (lf 3391851))) (node (node (node (lf 1368199) (lf 639043) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 1134993975838097438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 6789149506826970382372) (lf 44535388872717) (lf 44535388872717)) (lf 7449747505)) (node (node (lf 96217938911367) (lf 7822104113566684741648) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 792718756098211854) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704818709) (lf 8707691961886615994416) (lf 5704818709) (lf 5704818709)) (lf 1153060609204125884)) (node (node (lf 100615985504407) (lf 10201186328) (lf 100615985504407) (lf 100615985504407)) (node (lf 516157) (lf 1071971070926241872) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 9003074065242245660740) (lf 6241820749) (lf 6241820749)) (lf 3424567)) (node (node (lf 10773348927599370608674) (lf 112161729380396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 7674593210272011567118) (lf 614467) (lf 614467)) (lf 7449944167) (lf 3441021))) (node (node (node (lf 13490135173) (lf 878296495940796446) (lf 13490135173) (lf 13490135173)) (node (lf 91277957943850287122169870) (lf 7084360467899201519662) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1153018272636338212) (lf 130305886822541) (lf 130305886822541)) (lf 2007157)) (node (node (lf 44533509398541) (lf 6346391609265000529936) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424759972) (lf 792716006044074006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 9002902917461288992816) (lf 65426780905495) (lf 65426780905495)) (lf 3162371)) (node (node (lf 1253401) (lf 9297933715856727310360) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 7305649320498383061004) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 9076843033735778336848) (lf 15101321375) (lf 15101321375)) (lf 3227973)) (node (node (lf 10847144907794593103878) (lf 109963242962996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377247941) (lf 9003056021156922195982) (lf 125908377247941) (lf 125908377247941)) (lf 15503777959) (lf 900827137522073616)))) (node (node (node (node (lf 1335443) (lf 83568118751256) (lf 1335443) (lf 1335443)) (node (lf 1908921) (lf 13422411848) (lf 1908921) (lf 1908921)) (node (lf 57729259987013) (lf 8560172037099036901396) (lf 57729259987013) (lf 57729259987013)) (lf 7315693613)) (node (node (lf 95117487743115) (lf 107214061289518) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288719377) (lf 918839882334961728) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 8781587017975575740452) (lf 44535523155985) (lf 44535523155985)) (lf 16577880279)) (node (node (lf 46732801122323) (lf 7822230214356251344912) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968418967) (lf 828759096714264624) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510256201) (lf 7674737348549831868472) (lf 6510256201) (lf 6510256201)) (lf 3408159)) (node (node (lf 1302559) (lf 9298023787849274884120) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7674728317161321299980) (lf 4362592287) (lf 4362592287)) (lf 1876131) (lf 3424599))) (node (node (node (lf 13221601413) (lf 12214362166) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 123159664394326) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012101) (lf 9076536757075279380502) (lf 15638012101) (lf 15638012101)) (lf 7449960527)) (node (node (lf 43433863553039) (lf 112155421147203) (lf 43433863553039) (lf 43433863553039)) (node (lf 864788446912544912) (lf 792718755963994124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 7674674288259443916838) (lf 123709085524113) (lf 123709085524113)) (lf 2072701)) (node (node (lf 954862087250813074) (lf 1134986279256702992) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825639449) (lf 936856485035114564) (lf 3825639449) (lf 3825639449)) (node (lf 1810635) (lf 7674737355146901635140) (lf 1810635) (lf 1810635)) (lf 3391789)) (node (node (lf 4362280977) (lf 109961766567966) (lf 4362280977) (lf 4362280977)) (node (lf 11806208975238779568176) (lf 6125057700878335901710) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564549) (lf 3408241))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 7527082324569524437036) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 8781397866791225835556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7047094321)) (node (node (lf 783713206245908618) (lf 94567664025616) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 93091568025198314593337380) (lf 1044920335231418382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470204565) (lf 1153022671488221232) (lf 134704470204565) (lf 134704470204565)) (lf 17249001663)) (node (node (lf 118209782161559) (lf 138548666662936) (lf 118209782161559) (lf 118209782161559)) (node (lf 516147) (lf 1108015261108060268) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 8781587036667273412678) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 12148121765) (lf 123156845821996) (lf 12148121765) (lf 12148121765)) (node (lf 1663171) (lf 8560081961807954444302) (lf 1663171) (lf 1663171)) (lf 7449927719) (lf 3383707))) (node (node (node (lf 1646737) (lf 963877533244899358) (lf 1646737) (lf 1646737)) (node (lf 96218744414351) (lf 864786791201767470) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707800064226900869260) (lf 8560118002699601379364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727329169461)) (node (node (lf 11879456911) (lf 711647911196475408) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424645268) (lf 1107970730551590934) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 8781587024572645507120) (lf 135804116164759) (lf 135804116164759)) (lf 3293443)) (node (node (lf 204823) (lf 783709903281045528) (lf 204823) (lf 204823)) (node (lf 1548349) (lf 1153011673955860492) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1153052360450097232) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 15503581351) (lf 117659824472116) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 6493992585651732906004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 860233) (lf 89619861979152))))) (node (node (node (node (node (lf 1138821) (lf 963877532305375248) (lf 1138821) (lf 1138821)) (node (lf 1368229) (lf 116560447045686) (lf 1368229) (lf 1368229)) (node (lf 98531217821732469624815622) (lf 8707601874500905631764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960235)) (node (node (lf 11476770955) (lf 900827139401121836) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 8265105211006091182126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 7305793448880598712356) (lf 44535523106831) (lf 44535523106831)) (lf 139104664330421)) (node (node (lf 14027202705) (lf 774698305979777040) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 1044925283906158628) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 8781695110963702595632) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3547567)) (node (node (lf 466969) (lf 810731501045317656) (lf 466969) (lf 466969)) (node (lf 8389107765) (lf 8707655913298387664908) (lf 8389107765) (lf 8389107765)) (node (lf 123709958095056) (lf 1153055660864077932) (lf 123709958095056) (lf 123709958095056)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 10940039198) (lf 2483134469) (lf 2483134469)) (node (lf 7181033515) (lf 13690847308) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 9002947938064399990804) (lf 57729796874309) (lf 57729796874309)) (lf 139104127639725)) (node (node (lf 112711552835717) (lf 105564055650368) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681342992) (lf 1008916274136858696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465169) (lf 8781695104366632828964) (lf 5436465169) (lf 5436465169)) (lf 974965)) (node (node (lf 10182981059645284720658) (lf 819734302253563920) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 9076626847213796245654) (lf 1062946279485440048) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794697) (lf 8707800052675719594040) (lf 794697) (lf 794697)) (lf 3195173)) (node (node (lf 855771350710796430) (lf 7822338305145354944536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 8707800028486463782924) (lf 12953575599) (lf 12953575599)) (lf 1990891) (lf 3473755))) (node (node (node (lf 1543626759) (lf 13423108168) (lf 1543626759) (lf 1543626759)) (node (lf 130304007577771) (lf 783713201815928862) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 8560172038198548529174) (lf 15772262603) (lf 15772262603)) (lf 16040911023)) (node (node (lf 81605370723245044590043142) (lf 6346364587667236257808) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16308936883) (lf 1044920335097200652) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 9002947947960004640806) (lf 5839167571) (lf 5839167571)) (lf 114852565098911132447113276)) (node (node (lf 47830836387863) (lf 94568200896536) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526455) (lf 936857584546742342) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 8560226106682844512324) (lf 1728715) (lf 1728715)) (lf 3506479)) (node (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 9445602264933595545776) (lf 7674584203072756809742) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15638241477) (lf 3424633))) (node (node (node (lf 13490069639) (lf 15033720928) (lf 13490069639) (lf 13490069639)) (node (lf 61026184060967) (lf 7822284272944942678060) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871749) (lf 7305703376888051138596) (lf 130305886871749) (lf 130305886871749)) (lf 1657384043480219696)) (node (node (lf 26939175854093) (lf 109960827043856) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573477) (lf 792718756500865044) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 8781532981377116962864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140753462083774)) (node (node (lf 118209782210711) (lf 7526983234382605828120) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 7674512144379207122956) (lf 1564861) (lf 1564861)) (node (lf 6510338127) (lf 1153049061244076102) (lf 6510338127) (lf 6510338127)) (lf 3408193)) (node (node (lf 125906229502117) (lf 112161863598126) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 7674728318260832927758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577798375) (lf 9664225296)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 1908903) (lf 112163071557696) (lf 1908903) (lf 1908903)) (node (lf 963880284776317062) (lf 7674638249566820237332) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040943787)) (node (node (lf 13624500363) (lf 107213927071788) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 9298077846437966217268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 8560181053094384680996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1103514964915290292)) (node (node (lf 10134659219) (lf 7084333429808762830864) (lf 10134659219) (lf 10134659219)) (node (lf 93696104703966975552176150) (lf 882796796832153638) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 712789) (lf 1153051258790969392) (lf 712789) (lf 712789)) (lf 3260685)) (node (node (lf 12416393365) (lf 7379517368183718068248) (lf 12416393365) (lf 12416393365)) (node (lf 16980123837) (lf 1153018271025725452) (lf 16980123837) (lf 16980123837)) (lf 140752589652176) (lf 3490125))) (node (node (node (lf 4630814725) (lf 11543273516) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 138552156323916) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147973) (lf 6493992586751244533782) (lf 128106595147973) (lf 128106595147973)) (lf 139104127393965)) (node (node (lf 918828891648401546) (lf 918844288233209928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460911) (lf 1135030259721961550) (lf 12953460911) (lf 12953460911)) (node (lf 5436448785) (lf 9003074047650059616292) (lf 5436448785) (lf 5436448785)) (lf 974905)) (node (node (lf 117110136283283) (lf 900799095546380304) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 140749299908635) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 9003056044246666379320) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 8191210140077751713934) (lf 8265096191712208519192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 9003056020057410568204) (lf 12819292319) (lf 12819292319)) (lf 1990819) (lf 3162467))) (node (node (node (lf 4765048839) (lf 13690830915) (lf 4765048839) (lf 4765048839)) (node (lf 130304007577741) (lf 900806792127774750) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 8707800033984021921814) (lf 1679437) (lf 1679437)) (lf 7449976881)) (node (node (lf 96216999387271) (lf 7379382255796850196496) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 698140415144149006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 7305739412282139934768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141304224653501)) (node (node (lf 100615582834835) (lf 105563317338136) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416622745) (lf 1098987171132375110) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 9076734940747651481668) (lf 1810525) (lf 1810525)) (lf 3424565)) (node (node (lf 1400995) (lf 100067101294636) (lf 1400995) (lf 1400995)) (node (lf 1153027620096901296) (lf 9002749776382260445198) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906676901) (lf 3375485))) (node (node (node (lf 1187973) (lf 16912449603) (lf 1187973) (lf 1187973)) (node (lf 91276186993368266130636814) (lf 7822338316140471222316) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960662733) (lf 8781442902787499622436) (lf 130306960662733) (lf 130306960662733)) (lf 16443662515)) (node (node (lf 44533509398543) (lf 117657408552976) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702859460757) (lf 747682760361295894) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839052823) (lf 8560181059691454447664) (lf 5839052823) (lf 5839052823)) (lf 17248821441)) (node (node (lf 7896026202252887867526) (lf 9297870665461944008728) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564851) (lf 6493992581253686394892) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 8707908152260916215888) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 30239724199943) (lf 123156980039726) (lf 30239724199943) (lf 30239724199943)) (node (lf 117111747322053) (lf 8781587005880947834894) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015) (lf 878296495001272336)))) (node (node (node (node (lf 1204363) (lf 810737553325326360) (lf 1204363) (lf 1204363)) (node (lf 1908901) (lf 123158187999296) (lf 1908901) (lf 1908901)) (node (lf 1646665) (lf 8707691946493453205524) (lf 1646665) (lf 1646665)) (lf 8389501035)) (node (node (lf 9887652990688889487364) (lf 900827139535339566) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719405) (lf 8265006136212335362102) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 1153030367264423972) (lf 1712209) (lf 1712209)) (lf 7986896951)) (node (node (lf 14161207443) (lf 7895990169053459496976) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1071947981182058534) (lf 101717107859607) (lf 101717107859607)) (node (lf 712777) (lf 8560172056890246201400) (lf 712777) (lf 712777)) (lf 3195157)) (node (node (lf 1302683) (lf 7527136356769936703512) (lf 1302683) (lf 1302683)) (node (lf 1135012671898681516) (lf 8707691942095406694412) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1925349) (lf 3457359))) (node (node (node (lf 1613957) (lf 13087653934) (lf 1613957) (lf 1613957)) (node (lf 8633859947400709554314) (lf 117661971955796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 7674584207470803320854) (lf 15638012103) (lf 15638012103)) (lf 1135037413930401964)) (node (node (lf 43431850270731) (lf 954873085252239432) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879686289) (lf 698139315498287116) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 7305703377987562766374) (lf 123709085556937) (lf 123709085556937)) (lf 1693418338862825528)) (node (node (lf 117110136283269) (lf 918813494055895056) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 1062950677531951160) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608356753915930) (lf 9003083065844430651448) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326247)) (node (node (lf 4362330129) (lf 98966650126366) (lf 4362330129) (lf 4362330129)) (node (lf 1564831) (lf 6051198666989325418510) (lf 1564831) (lf 1564831)) (lf 7047258149) (lf 3457387))) (node (node (node (lf 1630343) (lf 1597518) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 7084333445201925619756) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162573) (lf 7305658340891777351716) (lf 59928820162573) (lf 59928820162573)) (lf 7315726417)) (node (node (lf 6420178585566483398790) (lf 7895891089861657165840) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 882790748645785614) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8781478938181588418608) (lf 64327135043605) (lf 64327135043605)) (lf 1153060608667254972)) (node (node (lf 118208171548823) (lf 116558433779736) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 1062977065811017832) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 1153051260133146692) (lf 8389369941) (lf 8389369941)) (lf 3473719)) (node (node (lf 10773348923200854310916) (lf 11543363628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 7231916388498450808846) (lf 680003) (lf 680003)) (lf 7047274567) (lf 3473789))) (node (node (node (lf 1646725) (lf 878301993499017246) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122137102) (lf 7896017207143898185774) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306960629901) (lf 7231952429390097743908) (lf 130306960629901) (lf 130306960629901)) (lf 8389566549)) (node (node (lf 5436219409) (lf 6715326490739862650896) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759956) (lf 891797948437413910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 9076689893756261417008) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3187075)) (node (node (lf 1677910037) (lf 7084333434206809341976) (lf 1677910037) (lf 1677910037)) (node (lf 1466523) (lf 7674584201973245181964) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 8781713142954398154832) (lf 1827031) (lf 1827031)) (lf 3260741)) (node (node (lf 10847144912192639614982) (lf 112162266251316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289221) (lf 8781713106670514438158) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 918823943845543952)))) (node (node (node (node (lf 1597587) (lf 954852741401444376) (lf 1597587) (lf 1597587)) (node (lf 1044936280432230564) (lf 116561655005256) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5436416071) (lf 9002893894868871446548) (lf 5436416071) (lf 5436416071)) (lf 8389501005)) (node (node (lf 112709673787531) (lf 954870335466537012) (lf 112709673787531) (lf 112709673787531)) (node (lf 35737416605713) (lf 8265096213702441074752) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465225) (lf 9002947946860493013028) (lf 5436465225) (lf 5436465225)) (lf 16577880247)) (node (node (lf 29138736029701) (lf 9297969740255699828752) (lf 29138736029701) (lf 29138736029701)) (node (lf 135801968320663) (lf 882802294390292528) (lf 135801968320663) (lf 135801968320663)) (node (lf 794709) (lf 8560181064089500958776) (lf 794709) (lf 794709)) (lf 3440927)) (node (node (lf 2080563215) (lf 900803493592891416) (lf 2080563215) (lf 2080563215)) (node (lf 4228309039) (lf 1153029266142167052) (lf 4228309039) (lf 4228309039)) (lf 1925351) (lf 3211609))) (node (node (node (lf 11074183301) (lf 12886237248) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 138552827412566) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638077641) (lf 1153011674626949142) (lf 15638077641) (lf 15638077641)) (lf 7449960495)) (node (node (lf 43433863667727) (lf 954875276826345539) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691421747) (lf 828747552983023628) (lf 3691421747) (lf 3691421747)) (node (lf 114912656949392) (lf 9002839861568947552294) (lf 114912656949392) (lf 114912656949392)) (lf 14020088513050675347548)) (node (node (lf 954862087049461892) (lf 7896161305839299887120) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543129) (lf 1044942876092203076) (lf 4362543129) (lf 4362543129)) (node (lf 1810587) (lf 8560181070686570725444) (lf 1810587) (lf 1810587)) (lf 3457325)) (node (node (lf 6509764625) (lf 112160789856286) (lf 6509764625) (lf 6509764625)) (node (lf 141300197728441) (lf 6493992582353198022670) (lf 141300197728441) (lf 141300197728441)) (lf 7852564517) (lf 3457393))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488437388) (lf 7822230229749414133804) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114947084) (lf 9076545771971115532324) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657385143260479568)) (node (node (lf 783713206245908614) (lf 95667175669776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025198314593337364) (lf 1062934733740933134) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364932) (lf 7305793455477668479024) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17248936159)) (node (node (lf 100615985488019) (lf 6420178589958019465240) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 140753327317100) (lf 516139) (lf 516139)) (node (lf 16980386013) (lf 9002947965552190685254) (lf 16980386013) (lf 16980386013)) (lf 3473723)) (node (node (lf 11611185285) (lf 138550008840236) (lf 11611185285) (lf 11611185285)) (node (lf 1728707) (lf 9002803819577788989454) (lf 1728707) (lf 1728707)) (lf 7986798663) (lf 734170311808974864))) (node (node (node (lf 1646745) (lf 783720904101576748) (lf 1646745) (lf 1646745)) (node (lf 131403384971431) (lf 8265006131814288850990) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132620) (lf 8707691955289546227748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104664576213)) (node (node (lf 14026940559) (lf 9297870661063897497616) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 747687708499165220) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 9002947953457562779696) (lf 135804116066455) (lf 135804116066455)) (lf 3350935)) (node (node (lf 3825410071) (lf 8264925054926368129048) (lf 3825410071) (lf 3825410071)) (node (lf 4362575925) (lf 6789194529629104635916) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 1153055658985029712) (lf 794717) (lf 794717)) (lf 3211591)) (node (node (lf 100617059360903) (lf 123157382692916) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670172895966150788) (lf 6789140490831622602772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257865) (lf 79170072240144))))))
set_option maxRecDepth 524288 in
private def p23322 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x258e526896d038606e44b1496d949a25b40db899a949b06c40df81bd1499399e12b825f045a02aa732c0db0359398e72f8e61895e254a72fc1bd095e283a72ece591cb61bee37d81c3037e253a72dc5750b0d396672c81bd036e251272cc94f036226ea72bca19037a257272ac0eb01ca2e0a729c085015539460cd80aa97e303ac5f686b117e1382e04280d896c703b407980f716c5334e69580f71c16334a727c1cf045a0082726c30503ed392e00985b09c93178c202c3d30809391e35886b51a7139161e9804f080d390e161837a928307342f785b0923f099448a491d9282247c33b891c928319e433d89408e971f143a54d978022005c06c46df84560a1226cc487125d11ce35c8d968493172c3648631049211cc36f85870b961b243188633049211d437084d90de60ad41b68379078a390610982549c7f100c6ac47c787360ef2381c7030f8d38f61c186c09c770f441f44e398f961df271bc1bf129138d629f854b08f538ce0c08951093e2552716c1c703ad38ae50689bd03662542360c6b90d811afe07880f7174919b6029808088ef0a1432444698d721afa171c6b9070e1b02129c5e50c0509262e586c90c6218cc36f86e1049206641b6853f0a92152c2c3847b0de6093c05383c51b221a4c27083510271092637086df0b961b2431986311c56093c23484770492094c2c3854d06f61bcc33683c505c61a2a715c6e10dbe172c36486310c6638ac2d0866f1c5a15742b086f30d260e341bd82471b2138c61e885b5084e0fa2717c70d0e5138b637086df0b0e1bcc1c6864904560dea715c6c90b961a2434585610722161c23d86f30a8e138417682e9078a091c1bd44d98d92172c23384730dbe153433684d90d1138a6336854c9c4f1a1c36a4e25821e04ea711c57b076e1b9a057c0af000e02ca6d3c3af1b4d38862b083ef08f5387e2bb86a30dc919fe341867f0b6138761c486250d89386e0cb81aa9c330eac2b986ef0dca17ac1c7855f0dae181c0a04e158ae63852230c22b05560a2a22ec45d0a62118270bc5590c3e365a70ac6ef1c270eac3734e11837e06e44a246fb92b606f450b43cf8aca1b5a0a0c6d50dae19ac2e585b0827b04f40048140879b0f3c1b383cc8df3000c37d86f89c1f1834226441580c21052706c2ab108934260b78085034d10561ed84ff0be21052669ccd30d5e3422705c6b50d56336a704c3b50dd1136e26c84db0a99381e335831b0d493816165837a9aeb158423f4d2b9aea34943558d2a9aeb1ad43578d749c070e4c1ca81ea9c03043c0b74dff885a37c26fec3d90396010c0104dfb899215326fcc5cd08e60ffa38bc7cd0e2d2b86570854c9bef1eac3bc47278f9a1c9a396c66b0d491bfe37f872c9beb0084048c19b01211e863dc87a09be7023406c440f87b6103a6f8c3db082137be2fa82869bd70f6c6f54ded83be00826f5c5f5082137a60e682029bcf19e43458cd89bcb043c0b44de3896e161a6f0c22b05520a2a6efc12d026600826eec5a70d15376e115828a9bb315842704dd78be237561ed84149ba30d446e84dd386a20e346e8c2b507891e461ed85f508291c363e2870c8eef1f743c847198eee1ee438c4dcf8cd61a223cbc7cd0ee51c1638287968e7b1f4c39e479d8e061e726e6c7790f561caa6e5c7730f9a1e7a6e4c197033603626e3c679070e1b0a6e2c6070c65370e157876c9b5708ac1434da98bce180a6c7c22b0c5a078412b47018fa2188438087bd0ccd1efe38287be908b0e341e2476d86a20f123a6c34d1b1d1d060e781d106f51ce608a80208e1308ac12d46f78892153230bc3950c5e1b62015c76d097612dc2c186eb0dde00ac3a0452f873236a2114cdad077900ae5068dab092e28146d988e7143a28941cc8335054a1ae41de87670ed61c0438287d10f7e00ac4e986210d821ac4333402b908a098424b8239005627d405bc39104560aa40ee8dc108e2095a015c335054a0e641de876b0e0a1efc3b487030f8e1d9c38087d10e9a1d9438487910eb61ae433c82bf1b5e1b0c16f82dd0b76185c29785310a6600ac1b28dc30c96075c2498725016e1bdc39c82289b871adc33286950c761ba26e0c1dd072209526dfc0d5035936f608b81aa9b771f4c3a64db987ba0f7c2a64db787060e7415086211b5d36d61618db09b670e0c5124db184560e441bd4daf8d720cec33c83bd0d8236b66ca87668e831d046d5cdab1419364e35c83890c42198c3dd87bd0e121c043c887d10d8a14bc6c94dab9b56369c49a47418e8228346d5c9bd14f306dc4734741832e06ac0d680b5141a1d0449ac951037a239a3a0c93502ae1d0249ac39b073229e23a0ca05066a050c6d5892f126a2444498864307060a6c3a04dab93ca0a940a18a1d144a288432183830e831a6c1de87650e121d043a8827506c20c326d4c2bf0619369e0cb8155035536962e286029b471c9406fc7cb0e5d037606e800f01bd1db625d84b70dde239c6d181b714191c1e383876c8e931c1c3a44da3896e368a3d7c6f70f5e164a6d1c3b713791d163e087449b4309d43dd8d9f8fba1d026cec10f0041366e0cb81ac9b3313242714d978cc61b143de8d958fa61f4238dc7dd0e351c863d687209b2714c42494d918696363e1c583c49b1b2e9c5c1864f1751362e2d3859f032e06ac0ab81550d49362614d86430cc9) (q (ReplayFast.packedGroup 6 0xc841b483c49c9b0c0c0fb427987b200f413c45df8bbe34240e48e4c9d030bb409e4e7f8ce60dea73ec5a30b4a00825efc3d3060e2f7c7388d099a121e1213cc47507f5091e13c8247011608da3d8c7cd0f62164a73dc4dd05da1a3a726c5e11c9939e63578ca09cef0ed41bd4e758c0e1922700c18b1c01305660a86309ce719ac36486889ce307242f181f69cdb0edc2bd86e49cd309940fa4e678db63272731c3d30d4a1b6c2758c9d0bb6101a72fc3d30392178c0fb840705fe13ac3524e5d84c2038272ac7851a1207d26fccc9d0db6328a2efc3d30bbe13b42034deb876e15ec70d4d8d8f2e1dfa694c21918d1349635285eb1c2934263d58734849f150c23c40ad849e11d40564d0184ce07d2669c633182b169c34445098d66327a283c5070a8214225fac0631bd52fc6264850497cb19ac2e885b097c713541f54bdf8bbe13d420343298be2015c2094327864e0dbc1944bdd87561d325d7c7330e2b1f1438a4bad801200140b442fd80ba104217cc2fd06d20be25c6c55b12c715c42c3473f82ae15e42824171896e1a320b6c171002205b2349c10f02711a362ad85868c731a4c2cc868c8c6f18e42cb863688cf1bac37342038d72156404a8e1d0c4a09143eb81ab8f821cfa059c07700fe10ec21e8467035602cc10c89630b1a0f041018e5892c70a441be83670df60abc1c783c10716163c4b18e230dca18ec39c8b8d09662e125c6ca4113ba27bc4ff862104461f4633c86c10fa21f5c3e987c10f7a1cfc33180f30489258e2bd858e835b088c13a40b38356119c21e843b00ee01f403f80b3035a1bea3b7c31f0636087a0d6c36d06ce0e3c1c5858f12c615ec37281ad0e721dba4b1c38b071e0efc4b14b65894e2d8e1518d9292c7334c39c89630edf2d9404280a88d7f19ac34540b38356119c21e843b00d601dc03e858d01661bc41df838b19a61afc39cc66b0ba21a2a35fc9630e722d92101c36706d2396c2ba855b0abe39a470d83970ba2174c71282f88167119c21e843b00ee01f403f80b31cb63962059c55d016506ae233843d087601ac03b807d00fe1dbc5c681ab0426398410185d11cd22e6a101c3d90d7e1ce472e85390ab615747348df91cb216742ca8597076e386c7128b630042034c3248e6304052d8e0af811505f60d4a39cc085015a157472d8e0a8d7f1afc07b8bf08d7f397c0768bdf0d622f72059c3d91cba02cc2ad8e691bf2174435f80f301e2397a35fcd0901ee1afa101ce5f01e236320d5c58d0dde0f6472e85390a7e15747348e59016616742ca85d316c6334c10f8bad03560c7c101827d0e712eb61d783b304052e3621d876f08ce01ac03b807d00fe39845c64b9b8ae6161a5ccc3ad06412e262d7802092c72e14076896317112e56087816a971b0f6472e8e590a7214fc734859d057a0ecc0d681ab04f21ce6069873906f52e265f186b117c9258e35a86b317e91dbe233843d087601ac03b807d00fe1dbc10c896301521bec2c7819b010a0ea47334b878f161f4c3c949638b1e1bec1578b8712c62e245c683ef172a061c0c18c14972b38dc4ad4b89974a1ad45c949638df60ea44b183ef09ba2e345c48b9292c7065c09d8e25002e258a5c6cb8d037e277404a8a2c971b251c04a8952970f1bec1d483c9094e12cc5c3818713552e2635a86b3175d2e1e0798b950cae19445cb8b990b9a181c31986c90d622e6a5c2cb851ae61acc69241d7838e009c12081d6970b1ad43588d288edf10f421d807f0ede163c5c28b868d7f03c435f8659174d2e1e37d83a9079636445c380f10d7e1ac43558bab175a1744335868b0db61b246c64b8799f2397c35585d11a0219ac34586db0d92395a5c2c0f301ee2e1437d83a90796364435886ab17162e342e8866b0d161b6c3648b890c962e1a5b2cb6501e603dc684cb850d622e2a5b2ce5f01e21afc3588baa96c72d8c72a8b6501e22f6a3b7c07f1a120eac3b74d0988ce01ac03b807d00fe342437d4e678af606b2684c3c5068e399c054858f002e066c6844e678152163c0cd80850af206b2732c74106f619cc1674e5799f633f43258cf888cf10f421d806b00ee01f403f8e57056a0e347338e6d07520f2c1e28213068e39cc4ad84671ce20fbc71bc51f12ad119e25983d904aa097c1168e4f0c1608ac2e68e651c6e119c14e86310d92397a739c1bf1ce639c41f78525147139ce1ec825504be08b4727860b0456173473289ef053a39cc233c4670af636f2739c631145a1b242578e5e9b7b065c6de854c9ccb065c29c8e649ce3065c0558e53002e069c0d6857902dd39b6733807f0b1d39ae0e685f30405399e72b843b1cc31bbc2c64461874e118272fccff0d6233e272bc43b07b201dc03e807f1cda399c1b3837d06d60db41ca8e571cba396435c85390ab6157473481ad1bf2174c729825905220aa47308e711cbe283c4f18e6b142139c635c899712ee26643218e709cc31ae40de89531cc225544a48e6b8c86385a733c43b1cda01ac03b807d00fe15cc1ec85870a7e156c2ae8e691cb237e42e98e67055239bc7354e71895e385a737c0db045a021412e4e6d80fe1bea735c3b7035939a61ec855b0aba0ffa708c2b5149b0e341d583ca92c7036c0d3476f876e258a2c7ce11149916362c785390b191d861b2876f0ec11d563e48754949b256c4b6c1b1138d) (ReplayFast.packedGroup 6 0x268c4cf89a10b1a2f3424384ed0db62f4270bc40f18ce0eec0928581030e268c73089948e4707146c7812501ee014c207892f0e46121c5df8581077624cc730892a8e470cb463383bb0b0224ac70b8932838b363c0928053081e0714084841f081e1c8c6334e33821e2e540b783af1c5315d46cd4e178dde0f32391c72312d90716196821f00a602040ba818912da171c1fd844f083e03dc6338bc518020eec2c081c516ea1c8e13c870f8cb632420e2c083004a02640e287230e1d363e02981250436363c71480791c2e287424384a3144615cc7268e33176d385e2078e169c9b043c5ca816f075e366a714c053081e049471480ed1c3139261fe85d1179d38a60928e1d9c2e24bc2438e198d6a2f2270bc6b5191d371e4738dbf81da03cc5b04bcd890e12145e64d8f843631a60298be5881e1f4c0924be3818a2ebc0fa4bdf8f0e1cdc0fa496d884a107c64347dd98ce197464747d38856107c64747cb8bea104a07bc0ed01ee2efa3e4c5e908251f166dc8c6889d31ae470b431f8bb613a2086c1830219080e1c482028493181c124405f80be0c7a3e0c3d917c91ee60278bde8f6f06fc4b647b58d7238723d9ce191c291b1e35c86c683ab071c0ea41db838e076a0ecc1c703b10f961e883e487db0f441f6452f865e14ba0d0c195034107ce0e481f2880f0f4c20341f5839207d23d6c3b31b7d1eae1548d8e8f531ae46e346c38d721b0a204c3d308111b1635c86c48f4f10a45f1475f8f5a1d7a3c7c7ad0f1d1bf63d586fc8f0b1eac3c247118f561c42302c7c10c091e363e0878c8e9f1f243a747a58fa61e923aec7d30eb91bd63e986f48f171f4c3c547a38fba1e8a3a8c7dd0ea11c8e3dc87228f371f143cd40038f96000a302c7b70c091e963da86048b271ecc2c945378f4e14da3d1c7a30a6d1d7e3d485368ebb1e9429b43658ebe0d9237ac75d06c9000e37a80028dfb1bf40014cd38d92172c6694e1f8bc6013c24384049c1f013c738432987b60ca217ec3db05f9075e2dd81d69c1b013c7244e0387ba383a6fcc3a71c1936d60e58e02846f073c11b444d87ba11320f5c1cb03d50fe61ec83f887ff0f641ff441387b6104a167c1d1059d133e1ef84ce8353065c0d441af832e06ba0d3c197034d0fee1ec83fa8eb317c43ac4247839e091a694c3b11c3d185e2b286169a03012c0278bbc99470dd41b8832299431324280425f829a008212cc25906d6097a64fc4311be1327602b8dd497c700b45f14c9b8bda37c263dc6070c6109e62e682788ec70eb46da431f821e0c7a092c1250d6a1aac64d8c7a8e6f1d8c39b431f863e05ba64dcca11946049436d8c9d0ca634a264cc0fd01b1323637c877e97c70f442da8be299130f4c74245f38be60c643964c699c52153408b84ce8f23018c3c84c598226153261bc1c904da07d21f5c3d107d507de0e481f68c1707242ec8e4c848f182c12344e9839213a41368e549807172c7394bc7839234025bbc5d90b71263e33585d11cf51f7e304854c8f9b17a43adc4171be11d661ed806109fe104a397c5e9082104963978c990bd2049420b841187b6015c208472f993208746468c7b193239e4092841b191232642e384170c05177e2b9858a82ff1f743ad8364824b049464c821d02fd14264b2850912f116e60e48e688a130ecc0d3417f80d2015463d8053186e01440bf806b18b231ec61b8303178e263c10d8c6904ca3a3c4bc44e98bb6122c20243e78b4e1922092cc9909d204921a0c033010104960928c99043a32342848c7b0b7230dc1e980e3041e086c62c8c690392013c2f185df010210f42ff83e919420f9c1a084070f0a1eac39a81f504ce37e21a0c10f18b2013c63484eb02de0bfc738872f0f961d640c383bb06820b4434943e798b2178c02781c918d20f4c1f384070f0a1eac39a829d03e91dce1d58d9087cf322460184d5005a31ec62c83e91942013c63483d301c613ac3598c9f0cd603c407586a516ee2f1c17f8e710e621f343b983e7089e394a2efc03101e22dda284cc8d1d1a30dc63d80e3041e086c62c8c6907d203c40758ca116ee2f1c2f380850bbe0bfc284866b0d4a055c06c45098a1231ea2efc3e91942013c73887370ec61e1c35980d9193e328c0aa866b1cc516e60268e86824b326409284e987b617a421b841089cb139429d84e887d3013c2ef4125993208741f4410d8052043426a812487fb0f641fe43e987d2061c63d43e98b720fa22dec405018a1c543c045b98b6631ec107821b18b231a474585ff087a01fc03e8c890fc61f7c2dc85bd0d5e326c64f8ca10cd616c4303860b193a099c46483b5050d0fa66468e6707d11df62cb86488ef3151c2a1850087d32ddc63d83d3041e31640278e910bfe10f43008c890d661abc64f8ca3194219ac1f487790ee21eac3e587350efa397a1f4c02907d20fac22c84d11ce6326a748c8e700f2254273cc5e71cf13a3e5cc83ad06ea0a12746c04d18f63a1e1e9820f18b207242f183031d0e07da741c98f1d060eec4ca4e67991a083c62c85e3009e07240188c7b043631a4745843d00fa32243578ca119463a340fa82671ccd3a362f1804f07a61cc439b87cd0ec61dcc3c38407080a143c1f286db089e32742458e53178d3a2e63d86af0d66328464f85e71b493a261b582849d0f1cdc3b187871d0b13bc2034e83874a))) (q (ReplayFast.packedGroup 6 0x136609284d9033e1f744cf8723034e397c1d48a9a8e4729440a48e1d18b6197462944d9986a121c4b6410b881e031407b8025021604920fbc2ff1c39042e10c872303ee136407181030216121c63c84a302f6268c72f89648217042c0d383af133e2a940a48a98821725945288149021605ec62a410b9c3a042c0418b748e47395461a47199872194461d470f806e171c1fd460b82f603b446945f384ca2f8a063c0ef018d0316092879b018a0494207860a818b0494062802501ee103c6468c7701da067c2f98723024a086c3e945f398ee05ec3e988c50436069c38c83a9077623322c8c20f16de2f2226cc4d9186a31e462b80ed033e0c0c47c8ca5124504361d481a681ef103c4048bc5004a2ee4277810d0e1e049410d807901ee24c22c0c04b11fa30b2086c40f0e1e04340188175004a04942c8880917722f245e285d709de013420387830f421604724852d1786134c35586b5179e2f442f98bc08b23103c387810d006205d401281250b22063c4048bb9176e2f245de8bc50bb2013c2778581080e1dfc3c187970f421e9c7248bc29013103c387802500f220224b6cc2d009230d447ecbdf185d202609288fd01da067c6498e5f101116462c8892f9c322f022c8c40f0e1e009403c812511fa07dc3ba880883ef1644497830303ed23f661a84d981da1362404c0ed11f107de5b6892f0bb201240fb87350f0a387c0cf8c348f930c0c70e470f824a0314092870f0f37371c02b87c9175d1c6620f8c668e1f043413c8125081e1c64081870e8e3304940128c77033e03b43ba88fc8c1708743e9410d9012009409280c5021a2d845e18bb90c162f1402684ef0e322f2409280c51cd11c6601485d71c2e3634203460b80ae1f247318bc8821b04946df810d1b1e202406280250c16067c38c896d0eeb15ec0d447199cbe01e447c460b824a2dac61a8c330b02121c22a8aa71546157423d84b58a86161a086c40f024a202406280251b7e12d4086818f0eea011c6438c8f16ea31e40148e170ee2037c3058c5704161f72086c125004a2024062840f1b7e12d43ba8c87191e2dd460080291c2e1c640864775890e13bc55244b596d630e461a8c330b02121c22a80291c2e12d43cd877494a730e461886ad187925b60cf858114a503164b680570f920312404c0251c6620240928e67179239a60128bb91b1e2f1427781251b7e24c410d81089ccf2ee401b81751cc62f1402684ef0bae101c3c187a10b02392629686b109a23922731c3290d562f42719c40f101200940928e331cbe28742438c35033e26f272fc575035138ce09288091c6539562438a1c9c6716045114e0d8d6a31e2649c58112652f9624484871925103e02b840e8e271c4c64186ab18f920260928be51012363c6e3c41f1789363e02b87c8901301a45f280370b8e0fec1fe83d9004a087403c8808994b0ebc0d34809824a1f2463b85611b7e06440cf812d11fa069c0d48e5b06e2150c04880210b02202247ec125093e23f2646c41f18f131de20f8c3497cb04945f280570fa531a6224809097f72c142a64b7786ea0caa5b6c19f187124be0cf8c2c8b23067c61840c186060c1461e402580a600940048b7702de0bfc0b5819d18d22db43e4803300620494037821b041e08742c880c1090e2fec5b08bc1177e03d40c088ce81832f145ba8c6718ae03bc060459196da083c10d802500de014c0048b7702de0bfc63487c9006600c409285911c3a24bc5de4591978a2dd4074859096ef31a4012803116ee0492634c05316da1f24012803712da0492060c083009209940604b7780da371a5b6c025006200dc011800900a60494039816f05fe31a45b68bc9178a2d845e18e170ee2037c7078bbd16df19741058bbe96db31a40928053004a00dc018800900e605bc17f8b7700de31dc2438e1d125f24bc07780e916de082c5b64c778046323c5ba8c8701d2020c22a8e170eea1c3404c4c6980a6103a5bbc40f038b32946478427190d042e02480c30e2a1ccc0fb8e0f0bb2323a062c42b084a322a012c053024a071420780250436083c10e8c6318aa2f0463c80ef0bc60124132848703ea2f7c39984190e2a31dc06285c701060fec5b884750cb631fa012c053024a071463480250216103c0928d8f0fb9042e029840f021600945bb820d18fa19746314b77881e1f744cf858103062a9c7198bfa821706345e08c79090e2dda012c053081e08641058bc118f231542438e1d05fe2ddc040816f0216043c0124b7780f203b4497441380922dda012c2190416040c5e08c7d17fe31545b881c90092020c01286511902104c63c83d3191a3832209c5ed08252ebe2158bc8818f012413281f5175e031a718c65d0caa329a70ece0d1a13342470741f38b86180a060c0c1175e07ca70bc4551c613296210841919152f7e2f1826517be38324d0c5cd07f51c4e35789a08df3197432d8ca48b23319c5e28c5718022dd40e482650092009404180c50e261c5439981f303ea0bfc2c8816f02161be24d0c6b519551c8e08482790e1f107c3878c66838b014c2078125038a082c10787231342103c3ee8187133e363e2438bbf0cba2f224d0c0f700f23872391c1c5041e31a20e2c0531b1e071439180791342385a5fdcd0117fa2edc5fd8e4d9c3e178c1328bde9537267c54d81c1154d26860928581030e) (q (ReplayFast.packedGroup 6 0x1d1a61fc55b125d30f61b5836706d207e414386db064530ee15f833305b930e61c786ed12d930d6111829704891ed62ac87b49867111422f4c318ae61ba237ec1ff1731164e37e8592918b12ec462492b925626f2616c34707893016051809d004130063af87d897ff1d445e3c69b0a5d1b0e11486c2925724ac5e38e2a97cb187c5f1c3bd1b5a1b125e3c079178d2f2e2af8bca978f29e45e34bdf8d8a2f463c7845a979f111422d4bcb8ae61bac2c44bc98c3e116a5e3c92b14192efe15f8754861707b41854755870e2efa38fc3a10ada052c34d81a1061a1d5438f45d18ba20fea5e2c6eb0b192f0e0bf87cf0f512f062b780bf034124ae5de892a977f0b7c3a787d50d852ef61c683ab1ba12ee651181b911cd2ede3648256975f077417a4943871a0aac4a14b958992140a5bcc44509252dbe25a847e96db016c0104b6b897e1632582c4af09d124ae495895092670e344d1492b82ea06d4582892b126638aa5b0c0a504b5294e2ab87a89267294c511492b836606c449582b5036206d44998175160a06cc4d1892a960b0e347154aa78aea369a54dc38f12d9248e1d9892295330e34529c2b9134529461ba8256949f0dc412b49a387561bbc1e5499f8aae19dc361496d8566250e1d383ca927f0524186493b857e05fa497c5710b11248e0688e2891fb156c2c448f98e921e6246bc5f108211e3e3c787d8918b11342a6480984aa08bc31847dd83f20a122c8c5c10b211f4e46988c9017e23123e5c5c50b8e35523dcc0591b391e862f181f4815b016c056436584ea1d141b2479b8ae61b9238ac05d19350f9e2d083e68ba7174c38a47918af2366a337c66f059d16de2db85908087174c02183fe8f07022470147818c1e08da38cc5a70b2e1a3a38ac04307f910be2e3842e8e2717745e346f985ae16fc0ec460b888e184a217c42f07f517fe04180968bef0e946c845f388320c0a2f0c48b0be51646013823b1c5900b601682d503b1160629c85048a83029407645098a82161a241c4d507d511f621482838b8238b46e683ea849324c4467814711f1082e13d80da83ef1c940ec40ed88fa14f424140ad850617bc6f44047809a3222012c025008e1644092405f8cba19446374025808e083409280ed03ee121c0238025041e082c03e807f015a197463e850900be32ac3548248815b31ac63186ad015914263058c3880bf017c602818111a513662cf863083ef011c0fb84d9041e323a0fbc0470bee136410681f689b31e4402343e98bca39d2124cca9195a1be41248e3083ef3834647416d89de24ea086c3b106f503de2af86d0818f0c4c0b740c585da137a060c5ed1ba9011e0128417024a01f40238437043617fc10e80c118aa314c3578c5f18c21b6c32a8c5c818304940608bc1178a1acc3578bcf17a22f4c33586db0d4a2f340fb40c1824a03040778265060631e4357810d192e1b6c36e8be5051a2452060cc6718c60fa40b6810c808f0094035807f00fa01dc20b8125008e03045e48c5b18d60c0c647843101ee031426c8c5b0606323c07b8b6d018d031606284d98bba17846538cab0db632b2062c0ef0092031c2f9819d010605ac5ca8b79022e031429285290a3624fc4a1831f8ab61382181c0491c990306092804701810616294851511ad05b60248c6718ea0c7c36d8c6e821b012464a8e4d18e5030635580ad8ca219746378c730db631d2023c02500d6105c0928219015a011c5e48c5b18fa03040868c8e8183121c3e44047843203040568025024a011c10c816c808f011c10c84170d6a061463c87b9063e320c64086db19090616035810d9bae1c4a056c219015a24ba060c6b5178102b610c8025082e04940568c2d1862043461a84871c3a1c6406086db187d043610c806b1bae294a056c025021a02b4220416d98aa19443568c5d18c21b6c62f40c3876e02ce2bd8d9a815b04340618219004a01ac03f807d082e04940568c8f18b631f42438e1d05fe05bc0878c05030a02cc46940ad843201ac03f807d00ee105c09286b518f231542438e1d05fe05bc00b80ad0cae31fa086c219082a1c4a085c55d08f103166458017021e045c60284d511aa13842b080aa81870864012807f082e049406280c3082e01fc35a810a818731e462a80c316e1042e6478c5b16f2030e024808301d2121c70f8e1d0f020bfc38a816d033a030a062c219004a01ac03f807d00ee031409240f7891237542f68ca6818b0f6c06280f7021e2e540b783af1baa10546cd85a51946150c6fa40f78306061c5ff40c59b7e230a012c12502161644085820f024a009407b80c502160c0c02a87cb041a082c26c8c67021a31e20bdc0291c2d04360cf817b077625940868994860730e4105865d185d042e06280f7004a042c2848783043a2ef45dc8bc106062efc0bd8e8289b3049424384d9133d142607b8125004a03140858783043a142424385810f36087462a817b133d1e6e0258bdf0f92318a284c21d1b1e315c6338c7904ca2c1461a819f02f614223c1c21b021513665528149028e2a646528a4e8217042c26c8bc9177e1c8e32e812489b3042c5e48025018a03dc0928bb9177a13645e28219178205ec10c8bc10f722f443e48bcd0bd61c8c25388ce8e470ac473a8657179513661948bd10d5a08645e0410b881e031407b80250216049426c84870fb9) (ReplayFast.packedGroup 6 0x64e01b8b1f0a7e15240198ae709c213540c9820f16520de41b98b0d050e223456a826d13d5064e01b8b1f006600d455e8b231c6a11545808ae706f20db41b983770336065c037820f043a0a1c58d82f301ae0b5456a80e91235000e0c98003038e00dc58f41c780062af45938193038e090401a8b00838f14fc2a583e10902000c55e8b2708b20db41bc825b13a9000e0c9802306da0de412d854b0a7e075c564803709022d0401a80331b8e2c245758209000601c404b8b53087e2d5c26a847c812f03d422a890480072d2c0018adf08262d4c22a841914d9000e5a58035161217040e3803315d60f44011808301ce012c46e809700da1c2c388894700061cac08d81da89af065c079420983ae0db41bc825b032600dc5a080351b8e14fc2a584811592082426b8adf01ce326c0388435120a11545a944d78336065c38a807101b108260eb8b5b0d5a075c5ad87cd032e194c5ab843701e5075e0c9836d06f2096c2a5853f0aaa135c11f80370902075c03882090bfe2cf455980f5120917fe21f8de883af14fc01b854b0902135c11f87ef0a9214fc01b803309c208fc011883103ae2cf455980f514da29bc482852300da25ca0ebc23f03ae1ca438684bf01c603fc2ff8ad689cf020c073809a89af152c1b6853f06ee00dc01a80330902371c32c8ac709ae139c5598073043a25cc55f82f3067a2972273c5e5087e369226bcab715722b041b6853f06ee152456682fb09ce135c16d8a5e906300dc01a8b028aab064c1b6837904b615543278830911b066c0cb8b5e9063371c01b8acb0a9614fc2408b430fdf11644ea455586da0de412d854b033214fc0cd8dfd0902193c5a18acb0413116411f89d4832706640cd81930aaa072c6fa80211ba2082411f883084130de41b98b5b04120a1c58a8267106d082610486ad8ca62d5a2aac19306da0de412d819906e6066c44686ad0aaa0a1c0e687ef004120c63278aca8fdf371c41845559b8e06640cd8197110215545ad826704d22c5456f81cd01ae008407187ee8aab22040cd819701c206640cd8e0d039a00841ec85549b8f385c6e38ac88d5b22340c9836d06f2096c2a5819906e614fc0cd848107b200840e682871c0638344408e170d5a2b2270bc23b047e2c22706ce0d04d2099458b4e0d8a96151429f854915a6099c5704e038336065c070488d83260db41bc825b0a9606641b9853f0336065c5938abd16522c04701824109020f6401081cd050e2c34440826d01c22b520c9c36d06f2096c2a581990a7e066c0cb8193164e2af46fa8b010482380c24083d9004207342d28873161a327c0eb8b210e4a178c02780df03ea0984070888d017e2b52701cb01048206640cd888908ae11645918b1f07b200842ce843b07f537d655e8b270a96066429f819b039637f40108481163e11644284dd7961e099456b46ad95762ad455c8265047a22020c9c19306da0de412d86ad0332066c6e8823d047e2ae40e580211bae196c5624dd7882616a42d1847786f20dcc23b4dd186da0de412d888e911306640cd888911160082559cab308ae114c5604ab3958a116459e488f8332066c43ac82d106200822aac197111e222c43a80bf15ae116455a441381fe37220c9c19903362b240c9802103962c2411d836d06f2096c416419386da0de412d86ad162a2b2431d819b032e0f641ed8b41169600a42f1804f03262c2411d85c11c5a104c39241938326114610b8b568827037c2dc81f51cba2b7a0c9cb1507b62d2c02785e307b22d040148ab306f2064c1b9841d0b6a104c6fb878507d638ec0bd8405080e155422884c70ad61d743c98493016a099414288368827013c2f1819b032e1cd420981f50cba2b7c1308b5316bf03fc06b46ad8332066c0e680211ba22b246eb8b09040a082459b8b570d5a2d7c36d8b5c9baf08ec41847ef8fde083c5ab47ef8fde0f6c5a583d91682107403e88869ba314fc2a583d90902375c11e888b1bea083c6e84df587b2116432c820f167d375e1ec8dd7047e222c22c8b03041237a632c8b3e9baf2ae41048dd18cb22b1a440c1990336220443f80209b8f08f455c4dc38ac60e4c7134c01838630026dfc5cd0b96137a6cec60d0a99363e0e088c282cb05840b280209b1b132427046818d021a142d84d55875e15e40b38e1a834f0ebc0aa81a6995b15e40ab81a8995715e40ab8e1a9953151c2a18504994f2394600c1b9137529e635c8c0081e703cc53c8e2a994b1d9c1de428d8aee1b92144c28d06e20a2264bc4bb173529e60798a791379300660086c499071a8c6414c958d6633a2649c6391a21323e1da86e694f301e453c4c8987020a841de4c77861a1a543744a7994f228325dcc3ab0dde321a4fac5530f5124ae1c783ab0dda0f2a101c223052a080a079c9bd191203cc5dc4747874e370a079cc890e8e24ac4e983ab0dde3854643863b1796289463b862111ce27d4151867905c61f5c0d587bf06a2198c1e680f3055e30d44f24c8d812a2eca645c38f0dad322603c8746990f0e2c1a683c8990b088c05f8274990705741924c818ae6162263ec3ab0dda0f2263cc63b09d131de1c48a2498bf02fc47cc27511f2124a62ec2910795316e2ac86c48e8f26f43a389510dde15cc2c4855b0a4a287a62bc38b0791315631d8e148bbf1bbc2ef474792a206d451147218e42)))) (q (q (ReplayFast.packedGroup 6 0x64a213c09700460db41b9888d156a237c1328abb041a0f1421c4209994e24b20c9cac1158e1074561417382e6025c03784be82f7064c214817a83272cec2118b3e82f7106c5a441738332066c0b9859b0b3a00820b9c00306f206641b6819b02e600842d4817b042e1f320bdc19b033205cc01085a9000618d40cd819902e600841ed802d0006025c07a802306f20db41b98255040e05ec1048b3b161e064c1438b43111a099c2138ad682f70de41b9817b07b62d24589837906e60a1c5ac888d04ce2b74213c48b113908261ed837906e6109c143888d1c1a225c20e8208884f00b40c9c37906e605ee20982851ce905ce001837906da072c2d587cc81eb173401b843b02e5025e0bd81cd10fe025c00181930c0e152c29f847b00460de40cc836d0336083410382550d5a03d4010859b0c6903d60928b3506da0ddc0198ae905e60b544e640978a9614fc0bd81cd10fe11ec011837903320db40cd85f501ea083c10382550ef60f6c010806f00ee239c04b84270aaa237204bcb3f160e08ec04b477b8cba2cfc5838b4908aa00a411d85c11c5a1064335cdcd1c7517d60bd8023041e20c20c9c023032617d45638653159517d6011817b0326081c410877b0a96008c0bd853f039a21fc23d819306da0de41038255104217d407a80030fda01bc33589068beb07340cc819b07b617d401080771be120865aa865316a119ae335882108aa025c0388a6d0832109c5a44821967612145a147ed8332066c010859b0b5218d23bdc23b0caa2c2a356cac5047604922aac8211581064e107817b82f6064c2aa43e9911222020c9c17b1b9205ec011877b06da0de412a819307d216f403e87148b7b152c2a2853f0a922b0c11d8bfa87d301bc447417b83260db41bc877b04aa1ab4011800306e60a1443a85bd1c1a0fa437f8027047622542db87290e561c346fb87ed02f6375a3f6c0f50b9a00dc43f87ed00fa0fec22784e715b200dc0168c9e912b2b741328b128dff2bfc1328ad08b7b0dcc1bc828510661ab4011887501ea0dcc1bc82850326152c0cc853f033621fc23d86ff0b7a0082444c06f120121fe0cc819b07b200dc010487586e60de414281930d5a008c5618abb156a03bc13283db0332066c2de802d004237c403e87f08b7b152c29f803708f601bc4898915093201dc48841938d5a008c1bc819906e6066c0c98875050a16f455d8ab501de121c132889b122a01bc01045bd86e60de443a82850a96064c1b6877b04aa1ab4011853f10fe225423d889908aa22242de823b14da01c404b45bd81ea2bfc6808ad10bc6121c04182650b7922260cc819b0042222446088ba912b0dcc1bc828510fe03d40cc819b006e00b401085ab112a192470648c18476121c56848958fe201f444a487f8332066c20c8899006e00b401085ab0c92383443f889b04762f3244ccb0315ae2c3c11d848704ca296243ac6ad083e135c03e8dc88aab0de41b9855490631974563419386da0de43bd82550006152c29f83d90b3616a40c9482184762c0a3bdc6ad0046000c2a5837903320dcc29f819b039637f401a847b005a008437f877b050a20844188e751c1920c644c889d08aa121c56b482195762ad440fc48704ca22723bdc6ad033606646fe854b0a7e11ec0e5803500421bfc01181970ef62b0420c8dc90ff701f4079477b833606640e58035004237f43bd821306da0dcc1e28b330776210a3bdc0f508aa10643fd807d115d1bfe1ed8ac31676115442846ad8332066c37f8b4707b61ab40e5803500411ab640f8ac50046372456d80e70d591bfe562802301e21bfc0cc819b103e37f459e81970ef5207e562802306f206641b6819b04aa049411d87ef80de21d23e6c2550c691dee10b807d16a2107407946ff9b921ab65888ac500460de40cc836d06e6066c1428adb04ca1fcc3f88021006a0954092823b120119ae5618485159517fe2f386e88aab0a1c701443988720a6c14b890288fb3774319443992020a84487409b9c5e026a1f6cda303e9094e2e1825285d70de41b9819b032e03846f782fc8413194c5a640c58c0e2502011c023164a031435a8b1a818b008c5928003032e031410482eb03b701fc07940c580462c940cc8197018a05a418d81da818b2bcc10483ed033214fc2a4819b163e031457384e109aa05e4410881f004103160cc853f0a9204ec062813887db2bcc0118b25041206640cd83d900421aac596880b02f22b9c4c786b116550bae20b842908562c7c59185cd02e508260118b2500060de41b6853f0a921aac59686b116562cc42e5866b0d92300c345813705d6138412a83f70c6d076e3558b2c83af079412a41c78332066c2d68b8882e711ac1fd4023957a000c2a581990a7e066c011817300420f6458f81c7164611ec22a83d9163e16a42e1853f0a922cc431886c91656137c26988c0838f066c0cc802302e600841ec8b1f07b62c8420d8197087e03ca0c9c47b0c6905ce55e81cb1602009c1b6837904aa16ac011802d0006170c0f98635089e05cc21e8e3482e7105c0e58b01087210cc58f8b210b8205cc3b88e3a82e70734586804f0bc606640cb80df1c72011c2038af309d605cc17f8e0e805b06640cd8e7c804700dc58f80230006170c1bc836d0326181c01a803304aa2c0457386350b82135422783ed0ef61bfc10e802d1635) (q (ReplayFast.packedGroup 6 0x1440298ad503ea2bcc245826d0e6a291c3c280690812051c4be41c7832e037448a83e9038e122c5a34431802a392a210c5db0bc62c5a202c003033602ac054844f0472094458085c107db38ec6e68e2c87d706ec4a2432b8a8a0dcc23342eb91c2048446141f58bba1c4c0fa826d15a90a3e588826515b5092e351832a8413210c0dd886a840f065c41581b71085064e0cb8c01032505ce2388e5082db03e407e8022820f15141bc8373051e15242818acf15de2bdc57d8afd09da09b40b941039cb2230a025c5c30c69011e2a281430a92142c1b98379050a2c8c56a8b21161a2ca459682eb04da13d454140358bd61922001c00300962d4c21a8b4b087e2d5c2eb84170332065c01a87711c72011c3558af916ba1ad40298b37063606340b440358006012c5a9843f16ae040c5a0810716121704017841703320fac24184d115d600cc09d818f0069041e001804b16a6041c21f8b56820f084c01a41038006012c21d8b52806b1ad459b4003800600d40288ade806b000c22880351682012c5a98103032e041c0cf88da820f0194001410381c605b40728ac8806b065c079800300ae106c5a5400386da0ddc1038ac90006041c0818dc915be00cc01a821915d62c2459b82f301ca0b544704103820e37241048b4102062d5c0cc819b09ae10745a583db1936092c010420982062d5c0cc819b07b200dc01082090496326c5a58423108d092e56f81cd162a0de41b98b5b051e09b441942099b92041e10380030096041c5a9420780962d4c082803102062d5c0258b53040e2d2c64d8b5b0baa0f6c0b68b410b6a06640cd802d0152018c01082fd04722c540e58adf16120124136802f07d9081e0818b57032e03cc0258b53083a2d040b6c03108da394201dc37906da066c05580af0076095a081c04b16a60de41b6819b042e086c0118257020a03a601880a8809706640cd80e91592092c56f847b07b200f41048b4b090e05b40258103004222c410d8590820705b4081821b16ad040e0298af900aa2c540b6824b15be08245a5848708421f2410c8b36809711ec025806b10fd012e20b824b15be08245a58487009611ec21e8b570bae10143c3873701d22b240b68103032e07343fe887b162a02e40fa416d892e03a4564816d06f20db40cb8257040e1fec104841f1695082623d80e9159200f421880570411018e0cc819b039a018c010447b82da125c29f854b08f203a4564847b06f20db40cd80310206095c058447b892e14fc2a5847901d22b240188e5087db0fb4716424b84962c9c0748ac901f601446e4424b82da03a4564849706f20db4148825701f2081e2a5853f033602bc054803d08f105b60748ac9092e152c0cc853f033600ec0b68dfd08f2394407c80e91592066c01d84970a7e152c0cc816d1bfa11e4058824b164e072c01083db1696081c58a837906e62b7c142881e88a3014c57c416d80ae2d2c0b68207162a03a4564837906e6014456f848708f62c9c14280ef08a2247a23dc03b0336092c08180a888a30de41b980b5090e09941428067150105b60b6805716961084228416d81d22b2401d81cb0332066c6fe802107b62d0420c8b4a81d303a456f80930336065c0288c99000503a624b854b0a7e024c23f8199033603a40b68489090e2d6c5a583db0bda015c23d8df11682115403b802100fa1fda23dc057006e21fc218859d07f505b607484970a9614fc049847f0a8a152423d805700a62d2c57c8555168216dc281816c8b6f015c5a5819700ce03cc387859188422d5a2aac455083224dc0338aa288f7125c2a5853f012611fc23d8b4108aa289a23dc85310fd08260168df08327065c0c981970411104e5918b550e262c421f4c1c705d712242438b4c835706ac3b5429f86e6151437341c78a96151429f854915b62b842428ad88327236c0dd88f082e7122c54140978046025c55e80e500a22b5204bc0f101d6014455a402386da0dcc0cb802300fe05cc04b8213078a396204bc173004601fc0cb8e59012e05cc011807f032e064c25b858e8327000c1b6837307960de412a86ed0c6d05ce011807d00ee06640cd81730fca00820b9c02300fa1fa2011c003012e008c1bc836d06e605cc14f825503c2077c31481cb040e00b40e385b107d2000c04b80f506da0de414f825503be00b40f081cb038e05cc31485b107b6084c10b802306e60f140c982a511410a7e001809701ea008c0cc837303360bac0e585cf006a081c10b81eb00420f6c2098d91053e064e0788192853f228414f8886882700b41bc837307d31fa407f82851cea383441b42eb82e6000c04b8023032e0bac07980f107d2104c11d847b0aaa00cc0398ae50306230a2aac19701e6008c11d8003005a37c42de841d03e62c1a23dc23b01fe01bc568802d1be2020c2de841d00962c1c107825315fe2c2c2f185e0882706640cd87ef11b90fa601180f1089e000c04b80f516061554209802706f20dcc56b84e70e221cac2db8b3f041e0a14587826507d1109e01785c10cd61642175c0970046065c07982eb111a2ad423d80eb084d11ee04b819701e60bac4468ab5000603d4011836d06e601bc0168e751be22b2c0c98ac304d208742458abf078a0eec53e42eb8006025c07a837906e617d4145828705d611ea2fac003012e03d41bc83730826326c142847b841e) (ReplayFast.packedGroup 6 0xa3a537c2810f0129b666c835f19a911f67118e6d1b1600d2185c69506150d7e2e5847c84ef0b241bd427384ee0d7c1394a5f8b92096252cc9150a8e3882528c0330271291e2e2868a931f0e9c15583c6927f0d341f644f58c8a13d2122c38104890bde002813a807f0bdc01f82f492630a2c143805b1c15247e1c986870ac61b62312c625123d21ee5d680808c4b189443d491f8c4a2a5a48dc2a5054629aa2cfc5a70b3e1a9248bc4c9122b0fbc6ec427f8db609fa488c1cf039a0a1a487ccd518c609045bf427f84fe0c8a13ec27d1731240e264856107de137a460c59f0c65058e0b1815f004122ee2b08dfa9163001406d478181161e02450c5b701011fb634d893e8b271f3c4cf447b858611ea0f8c1310fd907be0f881ef0b25227602c816890630b0c418489b8c86364a44cc6a50a15225e1d48d9a8bff17942ff46fd84560aa412b415982b21bf23f7ce6d1c4615ec2f587ee8d0b0e44342862b0da522562bb86f3191d0c8616183208b6f014c2db445f895e117a447ce1b00b2366a446c37504a922260188080910f133c2a6488180a605ba43dc337133505b60f3816c90eb0ad46c848538752364202ac21f00aa39aa3f8c3b50fe120de1d98db09063059c1924821828a0c3240fc6a30dd11ff61c089dc8fef055c0c847f3826a0be23f8c6470c8a17d23f7cdb902811fb60f182f88fbb0dc412e41298c761a5428541278bfa199a000c1290002049a3e6c53b0a8e12023e5c1d10c091f2622c8d148f5b08bc1bd425f82a6097a3d2c6210446090a3d0c643146502ce1db80b501651e1e0cc82c51b6119be06a866e8f0b1ed43c7848a8efb0cd4505477b83ca394a3b8cd9b010a170239bc57b1b4d1cd66cd808b0b81189619f83351325122e2ac862509151cae00d80d88e47059470d47118c0e095a387c4490b811bfe2ca877c8d770dec11786488d5b0dd41b582f48cdf034c010466b9c3636f40b746358c4229c2305c5591459181616280208beb0e446d88741058e16c22a4c1350a9108de2238449046d17ce1cd839914f50b861bd82e104a917861da8dda8bb70b1c1bd45d58b32165435245c19c36366c02c80da8b7b005c0b745b9806a39b22dbc0510ee9164664e84408aab079412c454987de1392285c57b076e1ba227ac6470b61135e31d866489170254244c49d1865121e253866289071914305447b875e0dea23bc61f18b50b96172825c86230c3c18840478362011a23ac3b11905119e0e18d8e88a30e445d7420b8202082a141c02f0505031e08a80c6887b01242dc44218d761812209c6bb0f4907f615481fc8813013c3d044058b861f2a1f6c38f18f90f3e1d48e2886bb0e0c6d7435b8d56391a174c1970f5901ae174806a86b310f438743118af6388c7368da70bd61a92187c3a9195507f61da864703fa36aa181c5750b110a3e0fc8b9884f31bcc711425385361f1a128c2b9079509261d687dc83eb05541d78320838f366c079419386ea0da40ee825682e70a1c145808516d905b61c88a5105e904461c1899e820f18bc1e740f586220d7418740ef86b60d6429b406b822219ba032c52b0a52146c55440638b963052023c1b511e10116028816c805b0114001804700ca105c23d8023005a05cc13c8df100c62d1c2128b3a80c7106c20f8b3c808f01140cb87fa808b11ec00181990336011c01181731ca211d402281cd00420f6c1078466808b011c01181971c16011c011847b0006094402284171ca211d4202819b015208e4227817306f206641b9828500c601ac37f87f10fe60082035c045082e000c23d8047004605cc1288e51089e11d40cd80a9047210140c983ed086e104c59f406388a20fb4204404780d6011600183790a8a0dcc2a480450046025c02b805500a2014c1428503008e018c07a8b2516422bcc07784ef126103d60228023012e0dcc02a837900a20a14031804700ae15142a480530a06000c0cb889501de03d4034824881eb2bbc1328ace81df05ec07a842b051d018e02b85450a92014c2818911122e01a428c88c8808f011401180570a8a152402985030006094c0318217008d018e1b9805506f20144142805716422c3421081f4808f008c02b805106e601541bc8285012e38340e38911122e245420185bc808b11ec00185450a92066c0b980a904a209e411c8063005a011402b805500a2014c2818025032605ec2f285e701de011c0834193833602a411c8e51089e000c128840507da0c0a031c00308f6066c13c825102e606642a2853f090611dc040846707b6018c010821f06a2161c0c944679ca2000c0cd80a90472113c128817b080a119c5838b3f07db17041f6447788f63944001819b015218a411c825102e6011402b805500a205ec23b80ef0809120e001847b1ca2066c054862d0c05081e10387e88327064c433447b800a00c4011425183360944054430396762cf4587830315ad119e0cd80ab089e02a411c84130b6a0fb439144138cba2cf21f6c02f07d910165808b1f005e1012147c28f1645071e04b837906da240410b825481df071c001819b0152094407741c78a96151429f8549162e2d0c5aa8b4d0be62b82077ce0d06f20dcc14381c7081211441f4872501be1c4c20980ef15a5114659e80ef15ad102609280ef15a105ce082817287d300bc2e08e2c83eb2c840278b29032e))) (q (q (ReplayFast.packedGroup 6 0x1afc4078b0b0a4a21720a4c0150b5a006c35d8b4701b234940a4882310fa06c440341499796166c2d6868b161605243f18511100505260a48819036221da0a4c69b169205240a58812969331040758bba968f0f6c1ef8b378ae2140a54bc17b109520961e780f282f7105c2d1859b0c060f6459b882507b605ec1ee8b46904b2a5c293852b10492a5e03c8a96967b15dc281479187521e4254bca97166d11be2d4859b08de2cf25a1ccf118ce09045c046df874e1b7a395c0150e552cde1ed8b371686106c21484251ab12d1e1ec8b470836108c6a94b4787b60f646a284291acd2d0e1ed83d9168634fc2158d3c9687108c20f8d4696830ecc655427f876209fa59fc5770a992cf62af863090c721ac28a886296770ecc6cd43dd87ba0f7c2c185850a992cde20b8b358b46166c3014b33856e077412c4b0b87b20f7c5854b318ae636e2440c18d11011b161c486210aa61b12597c5cb0d921afa213c455084d174627085d109c52cb63578d64833f2cb420f842b1896067c5f54b2d965a067c5f6842317d12cb6626842318912cae2b984c2965300ac2c4458f8b1e011c4784b278df60c844784b139a122c4a592ca8315c223c2591c3eb12b62c864e38b1f8366285a58dc4bb07f5010e2e984b700851cce6d183e8827704ec643813e8e1b188c31089388d7715d41d48e1a89cf0e446d886ba887b10f4273870d0e652c5e16a82d718552c5602880809627178c7224b1185ae3532587c9230c912c362ae85889617156c26f44d39af2134c6a44b039606361a584c56109bd2c1e0928d7f05ae34b217bc01105ed2c0e2698d5696030e3c369472387521c8a57fc55b1b311f7e6df87df0c612bf61c786f107952bee1d9857b0186386c0a6866e8dab0cbc1de448387421b520a7c349029d07c61a781f0846708cc241460b8aa6182a57cc55b060524461bc802d0c2a0db412d4173922205ca53cc38314f12afe0cc8abe95ef20ac0da880e82db17140b64613952a20fa104c209105500f62e3803c846b08d43094aef86de0d9c17a4113822604ea574c1cb15d11dee1c882570ef6096a575c08b06f5011e2be8046919f149c29488ce88f7065c23d403d807a0ff2574c1cf04ad2b7611e823b174d011e2c780470afa163c46d4047808e230a340c3930d021b6223cc56508f1221e16282c7110d2b4e2a9855112712b3e50681c311cd2ac628583b70eb2386a54ac1bb104d1f263e48d2687d70fac54a89bb07d707041f54a95836a253a165c3b10d3e0b2a549c095137d0436161810c951b062470d43218afa119c37d88e480b7016402d83209507300447281bb11b518163a0860506f524862d085950d11246e19a88ca8b7b0cdc490400f801e16f236ac56d02960682093c4a9024d09461d5838d04a119fe2b1867f0da922c61d58adc913b22745588a94913b19e454947d1868e0d2c1674281959e0a042d8478180b205aa2ccc11506f5035e06b889c863b0c6c1a94115863a0452218ca8315a62a32056c0ad10ce21ac57086fb076e15ec70d814d1c46030c7368d8b00e61f42056ce1101590d7e00388b08603001c00280d881af005c00880d6850310c400d80d6815b038c1408ae106be030c71186fb0af6369c05683b71c3632ac73685eb14de065c18086a50b3219cc1bd818d0f011f4633780348f030d940398db486cb087c03f860286bf2a0415e428186020a042c7835107d90c562bb8c8e85030eac180838f032e39b4711857b07da030c70d828114de0dec56e8115822a1e82140c2810f010c0618a835f15c2065c7368e230af60edc0618da71c36053453787d1069e0d944ee830114810d9657083b70af6386c0a680c300e621ac433866e86030e2435c8ae11c46030c05680b50c76246c07182bd142e27bc50585f304462cbc66e8cbb06020d923e8c3971cc91e8633982ce862b0d7c1d58c8713fe29044ee835f06a20f3415789ef04461e8418a435f8df6163c52089dd0c420a8c1d58add13fe1f444f78a8106bd1f46711863b04460c5631082a307121f42140c31506360dec14087748f030c5418d837b0f021dd2147c195138d053e0a7828e95c3285c0db89c694a70e0c1978a531b5a1f1a56fc3571b412b761a58c5686bf19e41af47238af21c8a56dc57917e12a4e33b8a9286bf34441af8d0e95af188456b4ad387722b4a56cc62106b917662ec85dd0cc11c3e1c186c48a87150c3874ad78cf21b02410c2bf0662208256ac35107992ab66ca86c105a71cf437a82d3048529ce29986c48c6b18d4556862314e518d630f8634820f0e540834ad395060cfc4c5432383be0c8a565c39506f507d60fc834903e911fe2b08481159611fa568c2550c0e173c3184acf8032004c06b47ef876e065c3a087ef0dad2b3600b801101b52b2e1f784c295931bb470847ef8c4e1fba563c5970d152ac633d8ab092770e7c49d4ac58d462fc2191c0a704a90b2e165832295870aa40fc83ad1b552b0621a8080957f0b341bd4abd802e00240554abb874a30b255cc12114712ade1c38476956b072c0e6821e8927111424e84929567077c0538258955300c4055476d87521db2551c6150cc503d634d80f4952f105c2614a8386760cf44cd4a819c4609ec061481f8762207a1e3c3a5068e0f1a53dc643092509fe0fc824905120dd413f4a7183da02d4142428f8592) (ReplayFast.packedGroup 6 0x32ac1d9883284970d24125426d8ae2153c2ab8859172a200c54b89628497092c52e885e8497092c4138aa704d31454433424b877201e444841c78cee34e20cfcb0f101502c60cb80b083030ebc0e681d102ce092a0bbc26d04d232e20b4c1cd039e0ecc16b40b1876e1d0200ec3ab0039008e25e868c803b06041c7801d06960f1200ec1810016006400981cf03a20e3c1bd8023016214fc01686150db22cc42a585a50b3a16bc347801d1b4a12e41f78478803b060400580190026073c0e8838f06f6008c0588b31105a00b41c783c50a7e185436c859d0b5e1a3c00980230a9615142d280f9020a0efc23c83ef038e37c41a881cb005a065c009801d068e05a40bb819f1021060657d818082ef205c11e8ae502ee2bb240bcae702ee2bca1dfc00b003a063c09c42d985b2090411f8c7085b32dec11e8b8a85af03441424181805a1d041c5888303020efc3f288390b3a16bc345882d05ae2cd40e58cb285af2cd42ce85af0d1616ac16b86331a190b5e2ce85af0d1607340e7823b176a03e41428297106506060c087e485ab31fc66a823b172d06062d5859d001600742d781cb03022ad403c8633148e04e46998c7f182e0b6c41c4181956a16ac2ce85af0c66291c03c800b003a04e416b81cb0302205c16a82d9195d0b5e0e582d7030e205a16bcc1718520b5c6034883805a1d041c5859d0b5e1a2c005801901c602a42d586331106343441c8b358cf221b2441c5ab0b3a18cc2d7868b01e20a8c4418bb09663002c00980190152008a58bc61310cd2c3e43381c1107d11c62388254961706f441f4b039122209a57ec55d16dd2bee436862110592bde34886491c45227e321889e952f16940098dfe912320fc0db87e49107220c33c889094bb074423a494189362de2485c66f01851c3638689050c3e242a145c4b30946234a062c28b018a0a12015c517005524d62ba87b891730ecc71448b785261f1a45ac3a7055e3642457c1410dc9227e05f8bf690471a8434e85b089eb08ac41182ad050a1c2427a8254911715cc37783ab0dc922062b9855f0dca05043734039897a1632006c085007200320a0c5eb0dae181c0a0487d876e36f243bc57119411ee62ae84bb0b15003600687b890e3003457d4723801a1c8a340c00d0d011f2e00687ca8c0b0034302467f801a19fa0b1c00d02c5097e006825e8cdf003433747f1801a1fc22fac00d0be905ce0068172818b00340624165801a0592435c00d1bbd218e0068c0490bb00347274857801a25023d9c00d0f65050600681408b6300342d84021801a0082428c9351419212e01b83f89087235c28147398c721ce4270482b9056188430f8a5c90572a3c3118a62803f007c4ee4825820a2222401c4c909bd168e006825b04ae02146f6436b86ea0dac1794209841227720e2c1c5024913d600685cf01890b2e00682cb09e908264d981bb13a1007e4d981b5128d003640185a3001a007c104482384560ab414548198af21f8a371c5730dc5200e0068802902715dc5ca480f8af61fa2403c38d0e8d1fa63768e128b47168c3f4880390d614a44074207818e0dea00fc01f0a1615ec10345a380f21fa42d147f5848208ec67d47e9803e38523f1c0d116751b7e3e8837a8b471fa443581bf0b46203c18788628d871bb408346bf8546198a2d4c2ab0dbd007e006886b152e007c2d4807b15ed16a600f800d10d6168e3f481b91055007e006886b0186007c2d183b7101e32ac43145a3837e1fa200fc5a90b46007a348c0d1018516b61c18476861736ac1858e088b370e5436b42079b4e081a269c3b10af6386c736831b079911be1d5837a87bf190c23943dd893630ca1edc2bb0ee50f6615d88528657192428542078b4616b40f5c6a502f70edc65541498af6153206cc67701570e0c361404b8ac6138200fc0d10c91006e06d80c2801b003400d85a30b36005603e8602801b02ac3758015003e12dc055801b0abe16a406c83730a8a0db400686d700961b9419582a9006903662af8b30802b2f14055400d802a00347288022815716a42cd85ad0ae603642c3868d0aba1a2431880ab10e1036600d85a30b3603640a484bd0c05052600d813b887e12fa06cc5a30036166c25b860281570f64428885710ba187c24d84d2803f2cd400dc17b109602ac00f83db07b211045e58843096e16a42cd86310fd212dc43882a5092e0e0c10383dd0036214463c8e2281570f6c1ec80ab097a1102055cbcb02f622e407981970b52168c2cd85ad07b22cc4587855b0aba22d471188b70d1222bc318849b07ba187c269401f8292166c00f800d0b5a1bbc2c683df015615d41d485890792157c2ad846f071a0e2c09d869110e2166c00681eb0fea0f645818cb11a6a2c5c44f40ab8dde0f7c395855f0b1a11bc35f801b81c6005400d80d910e2003400d80e30156039430f88508d7f1bbc2c68149079a05ec35f84bd0fd11cae3778c8081cb2ecc0728bf887bf1bbc2c6817b0aba0f7c25b85890fc615d439547f58c3e1884445414982f616a42cd83db0b5a0f640a484410b1a1bc41e188b901e6396c2ad855d116e1a2445786310cee187c6bc8d0d0cba360a0a4c21902911cae071872a8fc705ec41246bf8fea040441243df896e12ec3fa41498b360f6c00f801507be2a5c25e835106960d1c0a4888102d215c41d4850115fa)) (q (ReplayFast.packedGroup 6 0x1bac347882f015e02545d1842d173d19be2d284b7109e167443783830ab20f441ea84af0c3e2f7a2d2c5a50cde167433f83b7195606f4406467f8a6e20a223ac2c3068a11d2337c5730c671a34430850f10b5169629b87eb0aea1a3440085250a1e1f840bd88048b3b16942ce46138de216c62af83028b4b16944208855096e213c70a863b092e14dc41483d107a60f541e7886f016a156430f8491170e116a2d2c01b1081000615680008a6f2f2c43785a50a6e15cc2d745378a6e12f42cec59d0b1914de2d885370c26126c25387f88c2722f425787fe8a6f184c29b88a48c271ae40ca83d107ae0f542ac87a30f122f222d2c5a50b6315bc42a45a590de0e0c0ca85730b5e16c4309868d097a16941c186b9032a0f5c1ea87a30f9e06dc23b87f88c270f5c1ea88bf0ab2187c53c45b18d720f5c1ea85570b271e8c2c945af8aba378a2d5c6a30a0d16962ac81b70ff114de29b85a38ab2213a29bc6b9032a0f5c1ea85370e0a21541e983d518aa12322cec6ef1081152e2bc8b9486330e2c7214317862e0c646544337866a0cdc199898488f32b743fa43bf85520922165c57502c6386a14cc3ab071e159414c41ff876a0ab46d54001800207fa13bc00104ed0a660008478850300042a5426d8002184a006c0010019097e0008822828300040a041eb80020efa0e8c0011215073600085a28397000416541c7800221c20cfc0010e450606000868082d3000433f41638002058a0b2c00104bd03f6000866e81f7000443f40e180020592058c00110d500860008862803b00043e0401b80021eca00cc0010b610056000802080172bbc54682f88003000441f800b003a0e340e840018772006c00083b9002a00640c0401580020ee40c08001077202c41c9857b076e002c0b485ab0b4a16bc00a864906a607ac37440018fca07340004019801615ec6f58da7033e0a6418d8014802703f4061400b80160aec00585ab0b4a16740098019038e229c07d8879039622ac15b82b1110a18cc324889301c2188444f41cb97962c5c07dc1c7114e002c2d585a5039602c4061826d0d22040407d86491126190c14088a9094604945d482b7110a090437986cf1aed0a060e3800b04da1bac45585ab0d22229c4498643018603ec08080b50522167415b88850c66364c24d8afd114509a631081ce838f071c5e58000838f071c58b800b0b5616942d78deb0d2205ec0aa86491131073e251855308e5071e005819f00021bac13681c68137020c04d418180f2071a086c3910219002e005826910d903961da81808017002c134801b800220fa005c0130032002c00d800b039e0f04540400b84d2073c1c683c10fca0abc2ce85ab0c66002c00c80a90b4a16bc1408afb01c9073e0e782690b5616744058003056a18ca405c1971016188415a887290170abc0ce87e50b5616942ce85af050220cc05c81b910ce1bbc57181ce8f970cec05541e583c21bf20d1c1e50f95018e364806281af016406b80db03462baa27ac009000a05ba13bc19910c624420ffc3ad04560a140ff839509ea218c0cc827689eb0e541d6822b1222381427a47ed8aee1fb23fac7f51705200e2bd887c8fdf065c41b47ed82ba2b123aac2970ea90e161c6898e85a7156c40141ef870a0b4a0e4c1c903dd19ae447866a86ef0ddc44347a5870a2b5a3cfc2a115b11d6e19b87ec8eab0e243d247418af62ac20b6c5c302d91c5e6008ae08dbb0e84410468f872a1fba309c57710461b922a5c577071e0eac23cc6ed115e1fa2237c4cd09c10efe3758880860f0e543178b6085af157464b41d195d2185401681cf839e0744237409b804e026c71641c7838e20fa00ac5a50b3a005455a426d8b56169457b42698fca07360c58bcb0399092e1548254839b219c0e1883e83170eac376838f079608641e441818ae61b9a015c20b0b190006015886d0002202c19f83b90ae6062c42f81cd032e060441d83991616030c3f280d11066092c42c85570cee0a6c055424b8b5600642ad84c9118a2e320e6c001038f202c0d988268317000428d880a805700041dc819e8003092c41d886d077216740e685af066a062c01582690002071c42c86890cee32fc1838c4302ae01e458142698316092c41d833510da0e642ce81cd039e16bc0e388590d12155c33b8cbf1a7602ac36e86db052234dc14382671065071e015817b005613242bb818b049620ec19a886d0b3a16bc41381c70d1620e459a82bf03762ce4433855b15fe137c2a681190eaa156442684631735071e413802b077204d454a82d710cd0006015818b049620ec19a8175077209a416881c709a2132409a8c1900021c5c3cf826d0e7e184a136c4d109d6169400988670a5a1d6c43b41c790da16742d788590d12071a134c59d0b5e1a2c41c8b351a71062e0c5802b90be143c42c8269077200ac13688268057092c2d285af0d4a21b457c82990fca156c72d885f0706142c31d82a5160a00ac42642998b561694491832a84db217c448851700f6211a0c5c86d077209b40c58157104e2a5443382990aae216416bc8910b3a002c2ad84c9171a138425e8b1a84db09b443381bb02f6209a136c86d0b4a167400985af0ae20a642ab855904da2164426868b026a13245ca89151be10a661a7824b10760cd44368399077220e459a80ab00f222443f288270532) (ReplayFast.packedGroup 6 0x11fe0a88014861b23440da88fa85d3235c28241cd8af20c341d982e91956366c70d80d302c203842be8b2709ae06fc4aa82ab071a08ac45a81cd03be252c30a82550126029c4a9855109121e343eb87a912562572186cd550af211fc187838d07520ad470d8d91078a050c19684d7037e25244a6894b073e0afc495895d09660a742a987a90f9e1f5c105c7510f7e082c18644d78a52230a267c8d717e111fe0bd832085f30dac5db82f887af04a43768110825323bc094879506aa04421e4c6eb020d0d5637585b084e7190c0d641178ce2045c26742298c56189c00c420b8d2a1aac26b850a822323bc105811106aa09cc11481cf8522073a114c2a3045109ce1aa8111052224cc139435591de04441e482730222082c4778355053a201c543435591de082c139811d03722712139c11111de0a9450a4229854a29a2088c111147d073e3778ad4839315742c1854c823b0e3415a876c8223073c105811111de04740e48229138a157470a86ef0bbe18ec4a18a31092e276c05d8b62845323bc0e78111023a28ac377875c83931bbc5dc8a8115f211fc649411d839e044408e81238aba1caa08ec1cf041604444778e150dde222c5dc863b13da28ac4fe811d138a02e41aa411d870e156434a863b079e1aec5538af9016a050c5048a37073e0afc33e8d250cd20ccc18687530eae36ec6ca874505be0b74363827304ea048c08e85bb0c361e72088c1cf04160724477811102530f5c50a4111942a0e0c0e38aa70ae608a45188a09094e0e6419a83bd0ece1dac3b48d950f7e1c0c0888a3707ee04cc36784e50bfa19d433281290d6d08a65158aa704520e64504422987062a9c5048477066a08a21ebc1b7138907260e7820b142a0e0c2b988ef0f5e06dc4f689c507362a9c5048335077a1d9c3b58d950f7e044451b81710d9e07241eb8a308f5f0e0c0db89ed1456271423b8aa70fb6282438387a3866a094a0e7c1cf147911fe33c86771521073e3ca83b911de073c10584b3100e276c23f86210fae1efc33385fd00fe28823caca3d142a070c477447f8d8a276a0e7ca15147a23bc0dc89c511de12cc1d489ed04161cdc2bd80c3141202d41cf879514621dc42e08643011a147c51b847f0c2a073c56f86628f3b0894077479593da030c05a8a2b06aa190c518432b8f4216842d3832a841728fc1058958839312c42538aa481df03bc0e4476381de1ec23afc0ef0f5d082e10581bd11dd1b5e05e864306a9082e4ac820b142919be25b866e88bf187c22f43c98546276a105c6d711de1d7c3b186d711de0f3c35d8059016a0ea42ae8e150dde222c2ef863b092e28c45b189db071a29341e4820b0636003a3afc8ef14561d7c3b1c1b113891d7e1e780b51c2a1bbc31d835513da1d764a18a310f0a276a1aac61f095e0a74274866306ae0d546d047498c8602f45b241ef9b2a1ae43878e3d0a6607ba382c7870ec605ba36bc6d7147909a61c482688daf25640df88ee86230edc0cb838f101e1bb41888a6f1cfe39b234fc6790f951a0e1d988b91c36053407e457f872a07aa27bc22b1586092431d80b5128112362f5803509ce0b0c2cf43d78bfa36221e9c5f107a509b62bb826c87ab15dc26485630da21b5c341826d86ce0db41368d9d0dcd0f4e6ea841500ba1dd21e8c3b10d3e1ba21b1c64307463212077c0ef07a10c1637980ac835f15e407081ae81df15fc42a85670fc20f5c1e983d509461d7c24687930f2a1e64382879d0e0e1d2407787d9106a0d8c42081bb05361f1c414817b0af6030c6f588611b4e02d40a1883d04e60c1427b43638ace1f841b18829061e1e8a1b1c3ab07ae0f540ca83a3017e1d7435c836310de23e4376838f18b91f662b3875f091a1e4c1eb83d50fca21043ec8829032a06e43ae87e70d7230e443747d98fc20ecc65587a28ebf1f8431d8643106a1f9442087eb10de1d7c0ca882902f61e8e28a88608ebf1ae4251856707ae0f543ae875f0f261f643d186c5016a118441747eb8fca2104376880f153620a40dc87e68fcb070c0dd87e70d2220a23f0c5291019050636d81408a971dd42a5805d011a03f406d47c1810a014401880148f670edc3518830891b0f4c1ea84a309191e8e1e983d50ace123a3c4c0cd019200522a0c1651bd51376317861709ba15022d1c57b05310f461e888688a6f050c6f543d187a214dc2d1850d1091168e2d1886087a30f44420885b0ab61caa3a0c4bb1cb519be2ae85de888f111c00c45a387a2210429b86ef187e19bc424445b8abe1bc42c443d18b4615cc2ae85870976116c3a083d10a2e0edc65588608e830f44295880c8bff17fc301471581861c543a0445b88b620a21e8c53707a222b407985750d9d1c8e2b986cf8aba2ca42c34681816200541fb84e08cff02943178b328cdf148442d46338a0617c417e445b836e1f9a1e8cbcb10de14dc1e883d50c3e15641c184770fae1e3422d84a9093622ca2d1c5a30c650dce1b9836d03d518ce5e5886e8b4b0ed40f545a38b460e0c29b83d107aa212442784770c3e12a45e8459d85360e0c24d866e8a6f14dc41485730b3a169425e86328cdf190c274459d818602d42d285730fc612f43468bc502f616bc2ce886f07a60f5442d81110a4a1f3c40a881b103a1ddc321849b092116963f385a5096e19bc427855f0cfe169425b83d107a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc38d8109016a123c0d08401028613cc28189588dbf12a42fe865e8b83256c2e0845d0e1e25c436f89968e1f254c22e838308ee1f5c3c6861f0ab217bc1ee89548b83256c2e0892308ba1c3c4cb897112ee1dd4491897701861cd44cc470f92a6256c2e0845d12b6248c3c88948835b030c05a81ac835706ac61a45c18b82040a36fc6bd0dbd17064a9894f0f121af4117895b0b82156431b870f0fae1efc4a489470542049c07984bd056233ec24d89548b831e444b887b50fae1efc2e047918b3a25523c4c45d12b51dd614d829712e106ae0d587f483d70e4c0f5445d97962572103c45d040d15e62bc87f88e6b02d424d889a8d0b126c2b787e689c71a44591448d8ab6138a173c3b71c4639b40cb86850fe20b9c2464719855a1c22124c2b104911b6615082a5118d0eb61ca862b0b8a1b62164c22b075a0b22388c49b095e234a386c991066a266232dc65b12ee0a94464465b85360a7446645ef918602544a345c18cb62662101c391040516a63b28d9f035910e62d484388b730adc3d843df8af60edc39a400f8b8208b4086800e840f15ec1db888f1bd6030c0cb838f101e0fb45378206825f0b0c343812f05f50c963d6813784f21bcc2dc412f826e04bc0b187890ee9080e0ee824a83bf096c12c8375045a077c0b18324803f007c1ef8952803f0f7c00f8203103206fc47444b38ac636fc1ea43df896614a41ef8579003e0ecc6cd870d12aa17bc3c2857d164e09ec4ae45ef87be14a42598955003e1c3419085790766366c13d85ef11b11c360e689468dbf26644668785133917be3c288c281cf039c331427b901e09ec49544b387be15e43f1801e87bf011c186c5270ff50a0e06580cf00290a061c189c8803f1c4400f8283039a0c3422e828112f623444d489730e922692140c1cd08ba06fc4898719050224e41c4870d052e12cc1ef89368acf190c14b82688507007c38882830407254c0da89be803f1c4400f81cd0afa163c22e82030aa31f2c4a44203839a14a44a3820312b911761d585771c3605843c88197071e1bb41f687e90dca29bc34e86de8407080c461401f8e220a0c00f43c5895a0e7c2b384450c8617ba141c791075615dc70d816104ab01bc3c4401f803e25240da89b4803f1c442a785290e2225143f58551075615f44ae8255003e088c1c482290ffd09564ae861f095a0eac1c682b9078a08a41968239129a25742a8894b070e0afc3d486790ffe1f543eb82210e9e1e3416e851f03a6149c12a8283012611723f5c3ab0fca18ec2be895d095a1faa3ffc195074625744a6894b0d720afc5e147eb8fd6007c1c682b918590c3618681b9037e259a3f3c29704460e8c222864318bd1f2e0df88de8a9f0aec49542818a9e0a045694267812a26ca132c5270a5225920bbc26502ee2f6c1338bd48c23184422647b183ba008459987cb0f6108be30f862312e908a615d8d9083d30084114825b04b208bc42e81e9003119a646f809513951846308837a84cb33f4662826517dd0946376825087970f2c08087908cb7126c3f3445f8ab2117a2d4c2a50b51196632d8658896712cc33442e587220b9218cc3a506310b2e1d782ca8f3b0dfc3ce43bf84560efa01dc0e300750b866fc822b074e0aac488838d05c11c660e689048e231c4438c81c112a512964d284a511a11c4625687108e331c4425184ad15391c3e30f870e8da708b4117844c8d1f0adc12d42e79cda1a743508e23076e065c1ca87690d1e08a4369828d0ac6183c38c87ad05ce09723f3c6430fcd1da6051809d0ed102ce05989408fcf188c3f347f981c2386a3fac381116d1e6633c867713111c4638881c10afa2c8c4aa8953129235544a68335073611142b380c3016a0a6c321894111f21e641ab870704a51fae1c4829709d11c4629487108fcf0a5c331471186420fac0618deb019203842938071132917be111829711f116a614e82a314ad08d6225823488ff059c3518ada88c317a428043ff806e0ffa102c2b5071a2aea04bc38d055608ac19187ab074e11842d480970bde081455f8019045e1c42146c0350519025e2d481fb08fd00ee01680970c2a00ea2d5c15d0b55012e264804a8a73170c52f424f8a72093a3f2c577103d1f363e68b0886d70dac6e047398992138439c80808fb308b404844e1806e00cc270473980a6015c5ca42f983ba0be2318c25b0b9e18c2236c73909c506be2368258802f02e43ec4009802e002456681ae8f97172c3e544d98b2a13623f0c7cd0a01194e72b86591ade194c6bb46598c9e19646b847d981762a123e5c80904b11ec60ee86ad1b811ebe05c80bd12d1173e12d85cf04a91e761c38a18859f0584167473f8f3a1cfc525479d817602f4522479590ae328a3b6c4c90a0201845f8476981c237aa3aec5e90a0d1d5e26486c68e7f02e453e46c7818618ce0ab85790c661cfa35dc037134119c61c188f288ff11fc050801485d70bac4764669894612b449b462d845639da314c91b119916f619f85bc8c3718342d8c08d08990cde30d83370b61186e19b833f0676260a2ddc25904b608145bb45b1931a0cf454445818a761602172c37505c914163168629003111fe23f8014849708ac125447f90ba31a20adc15b08fd0b261648aca89af015c56040fd8af20ecc6cd8e1b02c203f20e6c1cd0afa2c94244cbbd0b1d) (q (ReplayFast.packedGroup 6 0x15f4100412b8382252201ac307076e15ec0d6817b0e6e030c6f5888f019205340958035018602d414d851503cf0e6c5188a0903ce276a0d6c1ad0653007c1a541ad86960cb41cd83290cfe0a6c0e0894d12aa251c19a87f50eca367c0d6432d876e0ee40cb857d0de6388c73685eb065a07044ae829b07ce09a435282c309cd0d2e294834a865b0ee42be86f307ea0a6c19681c104d110c62948e3687eb02947368e230bd61a742828b3286d7145428f8a36869714544ac4269928e09a44aa432d83822572194c3430f650c1e0e188df03860ee418381cd06231454094430788ce0e6c1dc84390e6e030c47588dd11c602d40f3c38103cd003e0078dea84d3190c13442fb8c6e31b201fc197076e388c73680c3007e37aa173c3a317810a7e2b0868084a339d42ca8dc4846f0e1c35c8aac8157155c05541ef81da35d41fa8446832707bc3b341018202030a059c39706f500fe5378598801b01c40338014800300fc00686c3007e00343178237060e08b414f83b700022acc2bc807d00c900860518554801b02cc006803f05ce0942006c03f016609441db857b056e07741ca80c31bd6223c1888b330326095c00680210da60bec36588028623030c06486270d9a1134401825484a30a7c128803e853f0004146c1751645050629f854502820a7a002c005027102ce01f8251016600043488b208167285c05989fe83bf1b4c2a640b3851a000419c837f016617cc4f789c70536065c3e387650ea2077c2b18a0b057e1d6c51e83b70af6030c6f584c9167e186c0a18c7683bf000419c829b02ea0d4c01f813d15720adc60640b3942e28b4000817508620c444f789ff01660a6c1cd837f077902ce01f876b0f7e28cc15b864309360a6c3318615138e0e541d880b30ed2059c35185bb03bd02ce3b28777138e28cc51e856b0c8602ca188cb1f00010a360d9800084e30a6c1384001851a000401f81070dda285a11bc2b7007d0006000828d12b605ec1948a3c80030004146803f072a02943178719138e00fc31780a50efa28cc4f780bf0c8608da000c0010e6e256a000c03f051a029431789c7146600044f78643017e08dc19d8310865300fc05285170a1e288c51c84b909ba296211bc29b138e0e7401f823704a60dfc188cb3313fd08de01f83950eca367c13a82210d1d06061a583ec807f153c01f8a16825f0c44061403f93ba04bc348812f007e0a843fe80c313de28cc05a839b067e0604129412f865200fe1e5803f0d22271a01fc28d0ffa11f401f812f03c737ac06180c900db01b40b2412f8be6030c05a82a112fe26ac0f38992807f030c06480b51bd615ec0cb85650542355439b816312fe26ac1cd82730e8a1dac1de832d06d60e4c16181e308f600fc09782370f8911f61e589c688bf1a1c0f843d187ce0f420d6c64303590c9e1a4832687970ee40ce807916450dae19d898a86530ee459041ab870206aa0a0c1410dc90b1e1b780c586ea0b1c06242c987060cbc0f78ca483cf088c32182750e8a1dac3d141818c8616a20b9c3950456095c38483b50f0e079c0b986470c8a1fc429f818084031bcc0f4411982322efa0ffc49b179d07a62bd83b708f900061da82ad04560e5400080cf04ee0b2470281e90402191c0ff4035804200d2146c079005508be3a8852e82630cec129412b825604c400a4059899212ca01ac2b703ba0d3c1b5402b92b60164015895300361bbc4ae861f1c2200d2084c7af12fa02ec4af40358c6e02bc2f78bb28057042402c895b006a254c54c828d0c6e0a341e780c90ae20ea44478e150dde00ac117428d875215c41c7855f0de20f2c2c54035953200d44b9801b1c2a0eac44586ef0c6e26a434e8c3f0c42269c33b8d870c721a241c5859712da0a3201ac01b0c6e00d4159822f845e1bbc4d18c3f071618e422f895c806b006c194822f0c6e385444586ef006a30fc2cb8dcf0576268c1c5845f8f32361a194c9ad12ea25bc3428980821301644ad8a9900b2256c08481a19246385444586ef0bd60f9c35282bb09a5042602c895b12a6042444586ef0d7a18dc1178955093635ec25e80f3065235ac20189588213006c4ae40ab898e164a02cc953129e256c2e081a10212030c1db857f12ba255438880ab12ae156c30f8559070611dc3eb878d179e0f842ba819700b204a46aa84c905a636342a6806b0da60234226837b0b4e165c1c8868a80b30e0c23b87cf0eee030c05a8deb00b20edc0cb84eb0ad6250431d850b070611dc3e787770b3a230c4a482a50e0a252c18e81fd055213dc19d86790e5a3362055c5590cee143c0948d55118625341528399066a02aa22ec61b0a1506864ad85c1021206841c184770fb61c1c30f80c312460edc2bf8deb00b211742ce894888bb0e0c4be829b0736094c1ae832d0e1a261c0af83910b7106861db857f12b9049e1c1845f0f1e11da084c103129e11744a98573070611dc3eb87bf0f1a1f54381861f0ab204244b4849b0b3a0f745e78949012608ac15681a1097a03cc2fe86df024e18ec1dd8e090d2a370435b867912c106862b9807d01e60f8c346896a82130e0c23b87d70f7e1e343e787770c3e15644aa8445093616742b78bcf12920ab408484bd01e61b7c31d85e1016a106c2474109832a156430f856f088a29e4262838308ee1f5c3c683dd0126126c1ce85730f9e) (ReplayFast.packedGroup 6 0x39ba095c12b0af6030c1c881dd069e185c0f882f50d5a394c2a0825d011a1b341bb41ad82f61c5a0cac29105aa08f411f8b70806b052c38d8751006906162ae8740830300245208db7138d059600489fe829f143c4ec414d8d2208020a0c6db046a097a08ec11d06b634bc3578d84823b19d4353835b0d6634c208cc009015903560048304815715d4341405d8176035201fc56d032a1ae40554035890629c4184400f86d60662004c035007e002402e800f0d22070a02ec03f00120172084c9290b5a249205cc1fd0031011e47f80b91491005e00b8310807f14a416880090afa00fc03c8b230af614543f18deb12b225240a18167066e011c1bf839b04a60a6c4a689550eca1dac15f84a30415011e004803f00f2253a01fc0090afa0c840d68b24803f15dc5624009807e0024348830c801300240e6803f008e0e340cb862d0af60eac6f5888f021237e2004c009006a06fc01f83ab008e065c2bd8deb111e007c1c681cd1bf218b4084c11d018d007e294803f008e002413d8109003e0992084c009007e011c13d895d0cf206044a3828b02120a8c293832d069610c44a886b51aaa245c08c894c8213002401f804704f6257433c8181030a10c44678d55122e232c0848118808f00fc2be80471bf20d442c740478012011a08ac2af068e30f455d41098666232a083c1f9039502f62fe8e3e807f00fc00780bd00f209240a682c6817b00fc00780bd029e06e201fc0bd0dda0eac0a0838f05a200fc05e810702ea24ac15d8046820f02f449582bb017a1bb42be8107022a099c26080dd02122fca08ac009159202f201fc80f0b4639b415685eb07da24ac6f580c3007e0c6c08a81cd0e5a2b2c1238b00820f02f4376857d020e00242c7414d836a26da05ec52902ca053405e85150532256205ec0bd039a099628a811082cb05344a482db029a02f41638047055a0ae4052891113ea1f3c3bb851502ca15dc132804712ae14743fd4265808e0ab445d8443065201f413243298ad2255405f84a314f50b6e16d814d977a02f6004814c817302f405c8a5486230c4448c416b80a605aa0a6c14d12910b6e4ae81b513910b1e124894a855b01e4194429f8cea1fca0b9c38317c900b615683b503ae1e1c0b982830c2a18ac163802d1b6102ce059829e84e30e6c138419986fe0662098c37f026109ee13d80c284cf0f6c01541d78146075a0a0c36d0281092616883c483d311e4092400980fe002412441b9936e06e447041bb8cf628ea0ccc3990da904be6b78d4708b22e9206ac2bf06661c7a059c19b07a5017602e89f2816304fc0cc8c5880bb06ec4db404b96ce0b6c5d54009801204bc18783f48013012c1db857b025e07a40cb80350162030c0ab87ed0992140c004835f15b601742a587a101b62cfc0458563016502c609783f480970e5c0f4804b01620fcc0e340b183d2030c05884c90c6502c609782670a262b3a025c1e9025e030c06980d50162012c1fac51504cd0e5e01a83970afa1bcc01f43d38ac21534224829e84d331442778d6083cf349c11e8cd0825f07a428a80c304d202d439b83f503ce04bc1e941e793b6285414981e687eb07a428a82690d2227b21b5cbff0ec909a603d875684cf04a40978110838723840e189f283d305ec1b54035806a07a419082d103d20f1401a857d09c507a613481e905a21a4400742498a4e03ca0f4c03505a207a401a8a8302b301cc0e34035916a0b4428a8034829f0b441f686ed069a0f1454d804681970d3c161814f02b201cc00a80cb04620922067c677142503161338a931485027e1da878707220ab4052809f122218b204fc39104560ab4052809f03ae096c2e780c50029027e11880cb0892027c04840c5819e03121f5cd970f010f7630f83dc87b712b425242f98af6225a0ebc2ad04560e440eb40c180c20302084c1090fa506062a9895c82cb27140da8958806b059417c8035001e27140da81b911de060415c8bdd12b106060c083d393b628fc2b38a30830327140da893f12b1059617c803503020f141d5834d07da06e411481cd02c9060617c8035001e0f6c0c0432d8e021b120c0c1cd03020cb44d943c585f2003c1ed8046865b27242b389c0862302fc05c893c85f3003c17c43078b3a270217cc3eb04d3149c0ed4207814a09620f4c00f150500d64f0800f006a0f6c4da81b911bd00d600789b50376278a007c1e9040e00d4007826914ea0c3c28a8a76840f00d400781e913c2278c1d48c87061e081a0f4c00f006a07a44f0826987b2278a0f4c551001f00d400782f904d227cc0f486ed023a030c05a873702f627e41838a8f15160f1453143078ace14545304273852e09ca134c2f9001e00d44f9811d04d10be6007852912950a6606180c9076e0a56037857884d315ec14c89cd1402159c4fc424d8cee27ea0e0c35f162906fe4a581bf11c1003e00781e3038103061e980c10a1504ae6e1813507220d3c09582f88383003c0bd83b70382321c103c51507ad070600781ad82f60c42007c035001e0edc1148529129d05364aa89470ace2572007c3210af60edc0cb814d039a003a0a6c207029a059647988dd0ace23aa0a6c1bf12ba251c14a826882571a1c48f824d0fe500d601a812b02f614544fe412b806a07044a54035860e00d409580c31bd603240b2814d08be147c4f5414d8772))) (q (ReplayFast.packedGroup 6 0x1a440d0832d0736006c1c180c3020e02d432182731b261d1424f876b00da1f1c03d825481930e6c11181930fe90086010806f000203240a6802a81930b6c348802100ca05d406482d500de09540f5860b07062f8c30f81c4819301941db80210d220b6c0378001032e1cdc01580c907220b0c19240c98706182c0a981c502ca0a6c1cd861f06722f8a032c06f03e90086037800104f215ec1db802100de1a4406180cd0192078c1248001026e0adc3068607156600542bc8dbd04ca158413d402180fa008415b81070d22030c06481eb00da1c5424f83b719da0a540c240218d220adc0f5806f0002125c25c806d0e2a09e401081bf020217941814021856e0b6c34884b9076e01b424b8153020e190c0f1820b018603240f583830aae143423982670c2a01942bc812b0042294c0b241018d220f9c0528e75020207ba032c06f00021bcc694806480df030c0648deb0532006c194806f02c50a661d48dd30532082c28d826686930adc422432d8d22054a194c69102a60b6c06180b507b2041c194839f02550ca6310838904460a5c13981650e8636545398236845b0ca424d822d137d0ca64e081b314210c8603680f2863b14ec284431186ce1f72187c55f07590c3668c8d2708aa2e5a116c1b3141d077e1bc81de840314f425a409d8b02258a048c22d013a0244225863083430684100829b05950c0e0808ced084633e213dc51104f50b6e00082c683e70b6c0f941eb8536054a0d0c297054203020c2c1070806099a080c0ff018501b60ee819f141a040406180c91bd60614036802a830b06140ee4101943a07740ba8039053637ac1db819f067e06845e286eb03d60404736831d19b906860ee8039144a16740c28a1a833f0f3c06481a100de067a01cc03903c6053e0c2802a8073248c295803913ca15d401140398072248c4f540398a1e00e40f18923029e14844bc414f8a1e00e4491852313c900e60f184bd0072258c2ae8525005500e649189ec803707e400d89b30aea00e437788fd13b2053c1878525128d053e0a789da8073274401c8947060606f446e4303803626cc0fc89d713a2248c4e583030dd6277c2ce818513a90c0e00d89b303f2275c49189cb13a224d44ea859d060500e60fc803906072f2c4ef4039803626cc1db81f91956276c55389cf066a0e641c180390f460ef44e582a51246237201cc1f9003626cc2ba87671b2a16b428b86cf13a9006e0fc801b007223743778302807300e403c8946803707e418685710622006c46e431183f223f42c689d9097a14844e9430d83f2276c2b988fd029d006e00d8303836e274200dc039128e07e418189d50ae6006c5dc863713be273430f81f90cf2361c47e863886070c0c0fc4039807214ac4e94039836627440fc86ef007206c446e42af8aae06fa128c2af04a2054a182c6ed023109461578251003627c2128c2af056a09444e543038aba3202128c6ef05760ad4157830301ba188435e8e1504a22fe446f89b5017627a2181c6bd0aea0ea43b88303161a18da181c621176619a44f383018aba0c0a16dc59511810ae64ea8621145d011615c82af008a0db40cb89a30b1d0ae61b6874684ab0954105426d964e09b4146c737164909b60fa833502550956146817505b60ae41368deb0186057c12a42b982ea1bea136c33f0571068e00086f281470e441bd86050346028c13642ad8cb2194c32a865d1b0109b61b4888c84bf0e0c5f1416988521e9c6e582ac80b313242af857106e60f5402c854d0c1209b412f81690dc617b4650400980122ae2000c009000100ae004802a85eb002444e428f80120a3a175c0090c690b6e004862485ab00242f942cb8012296a163c00914810ae6004892c855b0024296428b801226ba13dc009153d099e0048a3c84cb0024550425d8012271a124c0091335085600489b0841700244ad4201801229aa0fcc00913b907d60048a1683bb002451141cb801221920e2c009145906fe0048a3883730024478413980122aba083c009146503060048a7e817b00244d5407792423692025c20115860aa402585390372096410a8106809700241008ac3055207341c68369045637041df81f905fe012c0df80bd005607140e584c10182096463d85cb087610d403b80d31cb2365c09c84e5123a0bac6118c0b0a362c4a060c0c11585076e48e82488397034425e8b22838b03cc0688850837f0efc20b80ff097d012e561804b0183078406040d381a60b2a060c1f90426072a05ec1f503b5012e004820115860aa40e6838d06fa08ac6e083bf03f2096410f8c7b0b960d242e6802b0096034403e81dd01e602f4254849f144d02f606081b3017a26da060c9f3017b19e40df404b801207e410f83490056014431d8b270ae6082c0698deb1aaa0b2c0608111006601dc42881c503e202f40de8a19141e27cc27480f1009502f605e88ea84172c9c72c8d970602082c09c84170d1a24741758c0916d2304460f8427184d09261758c2a83e3092447381f111d109261238a1b0942289a123c4ab093a2872105c301010108061df80f9810a03e455441f18956126447541dd943206cc4e441cd84562b4438441c38ae216ba0dfc5fd1ae506e62e18c7a836b0ed43cd4153801227ba095c009141502b60048bbd0e2e37ac0a980c3035a0e440ee80e3015a1bcc09586c90dfa) (q (ReplayFast.packedGroup 6 0x7e40bd81b90af60edc0cb85a3032a025400485611176150c0788738812b37ac0b08d5502f6030c0dc8119032e09441e0826101ae0cac04a41958b4606e41db82c7020e214c128874910ea006a078c0f102f62c9a078c2611bd605840bd81b9076e168c1288d9104c209440048a51122d002631c8009027a0bd45b480f11821053e2bd820b005605c40a7855d0e561ce409a414f829e082a0b1c16303290a0e1518486842b0004141412382460d1410a4123824600aa1a2c20b067219bc015431b86f203cc1bb42f386ce3a22176c107038a0b2e3c2801a84d31b6446682a312e1073e13484f109da312209ac3390251043e3a6838b06de2bbc179813500ed02f60e7810e8113022405e428b80ea1c5a11dc3ab141d05be4e081b714210306118822b015101d603a816f01c60a440608439034a04a4106c07f067106966558cad06be2b341b38371034a1f0472041a599560dc465681570aea01443fb801500ce01fc0468dc1072e1d5c05841a1853a278a0b7c1cf018105ae11d82ea818301d40b58bbd054a0a74060416b80ea0a7415182ca80eb01d4087c2a3054a07d45de801a815708f400d40759682038c148807502520f5c56a4075815601d419c40bd88ca1132033c0851c1603f406d4025893623aa006c0bd087e31ac1d6800d17fa02f421f8c6b0d621aac63a8c7118e61b6c17681a518dd003605e807f001a12dc0c1802a801b02f403f8435004a019c00084b901fe0414015802102fa060c6178bfd021e05ac6f2800d06361de43ec81a0804b02f403f80250981027e04f81b8804b02f4227843f18d610ec632843518ce083462980250b6a013c2eb83630efe1e5c1b487a70d6213445fe8e8118e102f605e8c67065a31ac0b7821d18c505be05e8c67065a31ac1908c650b8e36a43578c72817b10442f485f118d61aac639405f8b2a1042012c3390a3600946358c750d5631cc05e807f0db600ac25b805e817b13ac0128c6b0d5631cc35a8c630a360ce428780bd051600ac1f7856102de30bc2778c670be210d42c8416f80a60c6c0b78e0108dd009619c843718ce13b463985e718ea1b6c01240bd817a30bc2778c670be231ac27586b118ea1ad463886db18c61cb46378345034b2cbc3258c6c817b31ac03f8759065a319a012c4ef185e13ac0128c6b0d621ad46388e0718c5009663784eb086e10fc012807f00fa0874633812518c613bc2428c2f07d606940c3802b0b5e02f21d6c6b518c5017e02f8124875726fc0db88e885b703540dc429985b60a621d4c23b052a3562104c299020d01ee00082c705220adc15882bb02a608240fc807b004209740838643017e0d6c6c942098042082200ec31f091a17ac00e43978a76160446b8b3682e715640b943939426270c0db88ec87130e2419483211a990e266a082fb1abd0dfe2ad85d086f715c418e884301390de6671832119dd0dde1968cde86eb32dc1908cb486db06dc12e436b9a360c846914369882e0f921b1c417080d03ce21480f286b7127c079434f8a4203ca1a6c4b101e50d2e28c80f28673145c079432d884603ca194c41f01e50c9620e80f28643106c0794305883203ca181c42b01e50b262ac83dc8147028c38b40598dd60162069c0d311710a6614b8362820305d414c404980920402103c2b7040d045e27e8116807300e4010404787320b22002c0110009005e00b804685f7109407942eb892a14d424842db8e420b9a16ac52301e508ce1eb8129191604420a8c4c90eda2fc40a880b2817308cc05c42cf80a203e425b88248567188c64642ad8c2215320a6c2ad0ca6053432986510cae342a14cc1970493396412488e4852b17f4079428d895203ca13ec4570f91016e000805a84db02c40c8423b880603ca0d6cb43035a2dd411e8ba0835b08ec11f8c90834f200c00a418589ea19b20aac5bd0c51022e1868b9108a62e4a02dc1b900b60c1437d405b872609f40d68345075e11ec0d381550116016c0c280da835b06b413e815902a506b60d68283037204ac14e826102320f5c136869b051a1b6c14a80ad05790a560dc826d053a0d3c66b8643020d0a3613081b9015a0d3c15e8cda85070c140dc427d927e2c920d6c1b9035a05ec1f68b24835b0d340d6427b87c603ca064c621019109e629580f284ef13243ef42738c4612bc35f41dd91c201b44fb40c5818a236a004c20b001205920cfc60f0f2903ce07981dd033e28942af85750b1207740cf86eb1449067e1398a0d03ba1bbc13b89bd033e288457c850f143d09de0ce80f2833f03cc0ee857104e628343678e61097e067c0ee427387720c8442881dd01e615d46d38a050732239c35e8db3054a0cd41de87671b2a1c8c2d68a1a84cb157425d85de849306cc46d41f9964e008459141ef876a30c20f5c35103af08e431082a314d9045608a81528147038c24481f8813f0f5c08c4091851a2c9a016c391056e075c1da809f045600b43c38283050a02440fd80a283c715641ee878f0b59028e13b80a283b7023c1bd41a185d60bea0c2c37504f903460688185032b04540c9c119037106160688737164d05a60d686fa82cf061c09b4163868e0acc55d8c3d07990536682864d1a0d04de0ca890e8203177461b404185a6010457f40cd8c7204f40ed409582ce0b3a036c0950035019626a81688043019416d802100de) (ReplayFast.packedGroup 6 0x171c2e185c50026008c08580ed089224f430b80e88047170c2e280211271004e300835b051a125c2e385c30b8a008c07b801280471804375835b1469008637580f680272aac12787b8801f004c0228021001e0aec50a81b31389003e022817500260aec15b807b0046016c033855d0ab6161431b8027045a003c0be8183189e30940388e2480cf01ec2b88587097a019a007c04500260aec007406784f2011202dc07b0dd6008e011807b0b1a011400982bb00f612f4007c2d5001d008e61f807a8043004c15d80671376019c022833f00b6004c14889c90042270c2ab80d90736022a010c07b0ae6004c02d89c9056e006c3108021008a0cfc011829501061f0c383825301170ac44da408380260a44333835b1381019e02281b300cd01be1ad816a80cf0aec03382b113c5019e15d82b7003601140a382991421016e5e5807a808b01ec16b8044808f06ec500404580f200aa013c2b7004d00e60ed854c806b0bc408e402d861a09f404540278036188c15c40218702006a007c9c30366284a004c00f001207d401083cb04b90086010800f837200245938b25004e00240b2816904ce37ac0a1873702560a2c00781f4804f06e40048b27004e02b400d4027804e04ac00481f5012200e40a9869104ba00b4004803502ca009c09580910072032c0a94039806a0594013812b068600d40b2805b0042097403d800903ea0a4c3798cdd04aa00e46cf8208807300d40b2805b058e188400481f507021cec3e78755133e1b040e9829f037d00d601a800903ea00040108180806b00240138091025500b60d9820a804f00240fa802705420b1c02d816503321dac3df87650ea21ddc19782bf000206e41cc81cb005a09841da8035178e14bc18482670d2a1a6434b85770dd218ec083836d0506129c061861d0c3202d43b182eb0e62102201ac00903ea009c1638001037214dc1b6402d85fe009c00482c7000206e40fa82a100b605940cc87650ea20cbc1c0823902a60af411181b704ba00d449d8b1906a614dc5e3802d15e100d600481f502ca06643b28751065e0bfc58e83530a6e00240fa8bc715ea00b60ab8266804f00240fa83350c4200240fa82a10d7a1ae41cc83810396322412f87650ece14cc2ac860b055e367c39e8d950d8200b401a81530356088c3aa826f004e05fc13885bf01060b0431f86410ebe1c2c06a8098806b19d400481f5073232243b587bf0eca1d441508261007218ec33080d503720a5448180348073098400481f5073232243b28751112a0b6c01ac03904ba099c0a580f4805b00240fa862107320a841ae81cb001207d401683810c420e6464487671b2a1b0433a876b0f7e0a8412f82af0c16059401a863b0cc6041c253835b0372152401c8b22806b01141b08221039600240fa802d02a60e6464487650d7a00240fa839901aa1bcc0dc8e23062a0ed403d825d006a099a022c1cb001207d41508621073232243b587bf0bb20e043b38d950d821cf43b2825f0a6614c435c8245008e05fc1218027058216fc02285bf03960764392875f0c7a041a022c5d908261d7c0fb402d854218841cc8c890ed61efc2ec83810ece3654360873d04be14cc29887650d7206ac06482230eaa009c0bf85bf05820764392875f0c7e1082004c02d00120ad400d4009801200b415d81b902320f0c1f682c701a2054a016c06f02561dcc0b2806704160cc4022892b058e0e1c15f800902a60e7c010825d012a025c00d838d0cf200b41108227044a029417187cf0faa1f5c3a8874f0f7e0c2436e82df04c609ac34b811f023619842fd80ee805b01bc095877302ca019c105800902a624ac16380450042025412e828f070e0afc35c839f0dea1c740164097808a0084147892b058e1dcc0b2838700de04ac15f86b90012054c1cf82230ec21f6c3d24067808a1dcc0b2892b0012054c5de801b004203c2022c1b912560b1c0048153008a082c04f858e808b1dcc0b2892b058e19e4037812b06662ef41a881d7003500b61738106801301bc09588b502ca0afc0228097005a1f543a783330cf20b7c00481830415002603c800900de04ac45a8165008a1af413082510372163c05183330cf207aa004c691032e01bc09588b502ca0afc0228097005a1f543a780c30b6e37ac199867905ba074c004838d177a37e4316824b00ce031a004c8b502ca01bc09580450d7a0ccc34881b90cf20984128801b05da075c004835104ce146c0914097808a0e1c06b404584c2094449582c6805b045400d822b1bf22ef41c6826104a211dc0e2802d02ca19e43d58323012e0b8c0228615014a18b405c858f059a0742016cbbd074e00b417087870b1e029c0e841158f4a035e45a8164813f146c04f81070dae00240e2406f842a01bc0b1815280df035c03787b703720e941a381150692006a052c07b0c2a187c12d80a50389045603783a501e208a40b240f184460a5c163862104ba0e8c14782370e86082206bc20b00f20b1c0dc8119022a06e45de801b01a31d24083406f820e01bc39b81b90416035c37682c701e2034419e85f702c903c612882b50e92006a068c0d700de06e42bd8347032e03c4068827e81e31bb4163810702a60f4414e864319ae1b6c37f819f0632379c0b240d780de064a04ac12b028a0972004c3b70af6002444780c300cf00c4033400982f6)))) (q (q (ReplayFast.packedGroup 6 0x2e12031c0790192022447488eb09362e12012c02511d100ce11d849d02dd002e0c4818f014a01e401980fd0352002c566813e807300e404c80ad01920224031403982c206440648089015a00e4045816502c6110404186b30711059626c807f0019058e27f811c82c302b403c811500fe0d44363815d869e0e4a041c15d0652020a0aecd15064234720a9c813099206240a9400986aa002200ec01d0011054e1bf800882970c7c00441478e5600220a2c301001104e60d28008826f0f24004412b8386002208fc2cf0011046e1bd80088217042c00440418082002208cc6130011027604e800880b301640044115863a0022083c2010011041647e800881ff24bc00440d381a6002207bce61001103d60da800881e315fc00440ef83920022076c373001103a6371800881cb116c00440e38b4a002206ec5af00110366445800881af21dc00440d585a60022068c9330011032e57f80088087010c00440c992c60022063cbc50011030661f8008817f2dac00440b99796002205acb9b001102b65c68008815705c400440a99cb60022053ce15001102962b880088147156c00440a18dd6002204fc4bd0011026e25b80088133163400440978b12002204ac587001102462c280088117157c00440898aba0022041c2fb1a2501ee2b9800880eb07bc004405b80120b5c0154051983a05e4623404f81ca0022022c157172900e62e683fe806316ac0ae8bf50d460c9a017c0011b5100a61b28001043d009e00085fe80470924015402180720ab200bc1bd141d004e14e8408801f1794006c6030003083c300859508220874000800d0b86003c69385c51af2172409285c71a9200bc37c872501be330c3008d5b0436013c20480130e260082007c00f001a18042ca84110002171c300821b002733841908cec801f003c2e48001001a049410e85c70b86171430085950b660a4411e841100261c9406f802301c6005c013826102ee037403a81c0804f0a4411e80130e4a037c01340178b2a104437f86db04c2005c65e8cc70d523322011c5b30b8a170c2e38001043a00342e48125052208f400987290e961c9406f85950c021044007864f0046352c1908d5c804f193c6ae84091989008e37f86db04c20a9c00b83bb1979005e2048d611a3a1aa46af4013802e07545888d14801f1724000800d024a08742e385c30b8a18042ca8013001e083c2088d7b1aa2332c6818d63002e1c9432780df004635f2010c2610dfe35da009c193041e003410e80010c02004a00bc02f07d2079c37c8cff047a35e2009c5c9024a171c2e285950b6635446658b07005e076439280df00261bfc13084090822358a009c0e51c4635f406e804917e500360098027001a06e42b9860100b5004e013800d0372180425f855d0b2a1044107821b0b8e170c2cb8029011200c400b80210026241c02280c311ea014421c8901017e01ea009c6010b8a170c2e385c9043a009c10d820f001a12fc0dc80290062165c04485830aba1654208816d061e011400986ff00ce1ba404181c916122474045408383720d3c13c833904660b4c27e826d11a9019e1b38a4e80431bbc0dc40178b2e00a40448027001a06e430080670b2a10442e385c30b8a18843778031037212fc2ae820f0436008402280c314320a8403d8051002d00a6033821b043a17242e185c5005204dc35982d88053180400684bf004e171c2e185c50f9a086c29c834f12110036006802900e31bbc0044029801a086c082853900f208742e485c3034612ec038802a801b086c082853901fe019c2ca86010822083c01385c90b8e170c2d98083012200a40068b8f17c21164120809a805302ac6308b7d17a6178c22c823f005210f2048c1ad0035020e0828ceb003608f411f8b7280cf165430084110b8617140338d6906421012033c6010b86171c10e859508221acc69083211a3101461da80c105090116018808500a20112013c09100ce18042e385950436083c208802706e9019e300821d0b8e17142ca8067012a0bf4041821b19ea0c8467440838b8e165417e821b0d66020a04ac60100ce171c2ca80950436104403d40958b8a170c30080e3098602440618095012e160c03381ed097e157410e85c90b8e165410d84110512020c00986db0dc209fc14286ad04620cdc03980a90fc20ce41194095812e1804033821d0b92171c2e285950b661bfc39f809500921cc4393841104360034041833b03b200bc64a40958822086c04a40978c02038c26186ef01210256679832119cd021604680850901024630080e3098612fc2ae8b2b0b11022e5a28321169d020e6668321199d01ee5eb832117b1019e0f6860101c62cac261802700b72c3425f40278c02038c261805b0dde0a442e1829d054a0a8c01389e280b7038c300821d0b920a4402885c30b8e12fc261855d00ce01d4412805b0e5609a4038c1670035019e7058df30901016e30084c3097e15742e185970a722acc0508089008b069c70540278026006a011c40904c21bfa009c2f303c9000600485c90026165430085c30b8e00040118207004e003c1ad8a1100360a843108ce5060a1044678402780260994011c60106b60a3451340138c020d6c146834d126e18041a681b9092e171c2e1824f0aba161c0dc40018c020d6c1a680130372000409c40138c020d6c146834d092e) (q (ReplayFast.packedGroup 6 0x28443c987770f1636543dd80d11422278c064864301162862068c3b501a2006c0788a1905922adc049820313e503462458273143218ec050804e8117022c3bb87bb095e09cc00d839501c602840d08aa30b35032e30f84af0f1a1efc07382c88193284436b89e2818b016c22789bb0b5a1f5c3c689c105921b5c04980c5040626d204bc0cb01aa0fcc2168693012d011e2928a3b019228a416880470c3e156419e863901a2281c0c18bbe81a30d1c10286371a65032633e812105a218e4058813d00e230aa05fc4330e5d02de26f84e5099a02b60528a50813f016c47681bd142501f623581ae80b701f402d4097815a2cf2048c05b012e02fa028c129002302c4091400d80220034002401180b601a2002c0910522049404f8005067204a41eb81110162048c1c783c7030a03ac0bc80c9065a0c840284005814a049404f83410122004405b834b07ae04440028dc305ed02de052809f024609a432d802b016e2942048c1250122027c09a4091863602c410c800b030e048a03fc2b501a101e603f809100f202c407481f0812301fc07b408d8a16030c7118117011a02440a440f780f202c4074810701f6040c07b4107831a015a081c079097d03ee052807901620874106812900be1fdc1ac808301f604ec03c80b119c2058460740fb80be01e401240f799f21ad466840a58312015a007c0a1001d0116058833902ba04a407d8133014a011202bc07f0003015c2008001081d03a602f813480af01e402b84bf00be02c409a405780f237ac08d80e9016204a4017805681d302c403c811b025237ac07481ce812f022404b405780ae03a61ad8054801f00bc00780e8816303dc03c8147011202c2032c5a7158d0036032800c81ff000420080a5014603bc2648ca1102606242364047808e19e412640fb814a020c1fb804481e7028c0a340ef80fe03cc077805b00be0ce41eb4045808a0542079c0a300b603fc6e18339022103be02d84bf0139039650881bd11d5036e03d80dc8193312c0798c448183111402a4025818212bc01240c1829a23a205ec45d018502d604480b4815b1324089409780f6025a04fc09f00b701e413c805a810f136c3684073814a028c6fd405787520152019c033001a02e426c4033815a00cc043805700e502ce04384be815b021c35d84bf024900ce04386bb097e0494019840e813b028c05a406388720af418d400b80c6002a043c079010d026646f82a513c501ce0408073010f09e40154085814a028c39c40698492040a032c5e701b1017e0008401014a022406e804909921384409804501ad012602f80710091018e03183211a2d018e2008325010d017e03c809d013101560b788ea809301e405e4045814a056c27e80c8806b02240a34001814a0004044809700e200d2000c00100fe01cc1fd83f900be054a01ac17b00d2000407d807f00f20574018c0ad0182132425f846301dd002e0978d1e80030004018800b00aa01fc10c88d70822047405c89208017012403f8079097e00c40348089001600d40a38062806b0294264814b025a02ca005c0a50112025c108821900d201cc03c87f701fa01140ab8cad0016141c06d8c03010900c60008049006201e401a806500aa01fc05ec17b02b902c603f84be80cb01fc03980a500f20d440c8815b09f6032425f403580e60294032854700aa14ec05884f9031e01fc5fa8035043d01960c4807f014a0ba202ac07f014a13240a58189099d00c601884c90296062440940318062084c02a8157017901560528b3d0a76025c038800100fe0c6c039807900a900c6000807f063601cc03c803106a2015603180fd027210e2018c00100fe13ac0ba80310a0e062403280551a861aac69f405581e62cb2018c00100fe00c402a8159017b018c03883cc80c701fc0b1400180fe000430185e9005e035c2d0806302ae087410b821b014a01e40ae80e5021e1a2408386af199e02f41b5410799ee35b405ec0bd1239027607f8089097d0126024807f013a01fc0838033021601e408a835103e2345435a8d46822b01fc08a86c7015a058e03c815c809301fc08a86c7006602b403c804902c5027608a809c82c7041c08580f70475053625384af144d04be0798d1280cb344c68f8065182501360268362824b04941818162824b049419482fb1a7d04960b38d4681d703ac19080f3184103ae60e832d1835021e1968d12809301e4024807f04f623b2024c07f089e212c03c8033048e012410d821701d609ec092806704b232ac554808704ae0e341c9412580fe00cc03c844f1096091c024821b042e0874075827b006202bc03681e9005a2e0c53280bd066a299a075c44f01d62e7412c806c81d7338407c80eb17cd012603f8247089e212c0348049024a326c0b1412580fe113c4258247009201a46a3832119363562024c07f048e113c4258033009203e409780f31a96192c6a4404980fe091c227884b00f20534092816500922fd40b1816786423562024c44f01e604bc6b88cc117da02bc02482390e6505966a3816311ae1aac6a7414d842205320b1c32d01e634f20b0c4d5072504fe6ce8234819302240cd86f68073029401c409d814a00340178460810713240a54063801a00bc3ae4039814609da019c0c9011602240b280ad007202640c78189013a300c07b8deb00f2032404480630066) (ReplayFast.packedGroup 6 0xfcc1f8800d0011003e264814b00d60352006c19700e60fcc1f8805902820382001c197076e0e4405180211c4639b43c1804305ca0072000c02900060a5400a801f006e00c4000803f0746190c00786650f761ef438d8d9f0eee3654173827500de0bac0a1835700a21004048881300e20284509899f14310006014803700220004015804d001a0062000c029000600dc000894f00e2024200dc33900be0142008c003076a009c0148015003e00dc31d80a7009e253c0508a1900220006001819d008a0002008c295009a00cc059861f1add000e014802d076a00dc00a819d002202c406d804d003218ec01780a11432012430f8559003608ac02582a91bc2038c02b8a030076015401e83a100e6080c06789f308d21e746ca800280af00dc02880150022036c02680b1005a0ed400c863b005e028450c8049003601d402581fd0552280c2ea859f007601742fa89f2805b00dc0148011006e00a401f80150c8602c400c802c807f252405889e2802300ac4a7812b002100b606d804c801b029c31d818b00e20054018800d003600b431b8057010228ba00cc015006215bc0438940802b00dc4aa80b1033a020a006c03f01b20e341c282ab039a00ec031800d0c59002606b84c901460024206801900f60052009c44500da01a2001c0130005021e0458002810b0324001405b818a000a028c05b00a1011602d804480f701ec09f4017802e000a02ec05d0005009e03d8026810705bc001402180f60082040c2b3000501b6036800280fb016c0ee407980f6077a03bc07b020901a6093800280cf016c1ef403b8076000a031c05b1579018602d812880b3016c2a5405796ca000a02ac05b1261014e03d866a80931e14001404380f63672020ce59000500fe03d8e12807b016c6f940378362000a018c0bb000500be03d86e6805b016c0574029836e000a012c1bd0005008e1528002803f129c001400f853a000a006c6730fa1001e02d8003037a039400b82cb14310016015805b000606f40728017143203243c282a90035000e00180f30196016c001818b00e202c4066400380b623940038003000a00ac1dc800b8a4a027a003c05b0006001401580070a3623ba003c07b000a132400380090d421402004c05b08160212003c05b0006001401583b9020202e4003807b00b60024001800500560cfc494838302121f6c3838253121a1f5c3c688e90ab2187c26480a3124e07fc1f08073076a020c06a806b00420bbc03281b30b62030c47b400780b6000c05c8005004a00e426480a300560cfc3f286a300e6007c1d8847f0c761e0c306861b01ae11343248007011e002c00684d71a55003602d800311d202fc217802c801701ec02d8003004a001401588e9062e0c4c142802105220df4274800e801302e4001800500560024292800a8013016c1cc800900360a8400688f2801301ec02d8003077200240948023032e00e426480a3073200a400682910536153446f822b0766366c07e85b10ef60194020402980b623ca011c05b0772000c0028022801f06cc47f400d80b6000c002802b067e05cc474400b80b623b2004c003000a146c015400580b6002c39b800311d2238c1cc80091bd605ec06f88f3028623bc2d680050d361f3c11788e08017016c00188e9077202e447985ad0fb61c1c3ea874f0f9e1d442ac80df11b60e7400588e10f3e0cec33c869f0262006c148809903fa012c47182bf1876074c02b8143061207b408380288017016c1dc88db073a000c47480b911e6037c0778393000a238c23a88ef018200fa002c05b000623a42d687db0e0e001419a87a31912237c101801a800b016c00283b90126000c47480b911e6078c02a4005800603e4061400380f6037406883b9007a002c00180050106029402d8084800701ec044809500b6002c235803100b600f400d80d10772002c00680030c4223ca006c07b011203b406380a1001a11ac2318086801b0164002c07b081e0014013805b076a0edc21c82bd00f20032005c0d1001637ac075400b80b6039c02d807b007a010c02480530102222401b800b0fc200bc00781f2805f016c068803d00360a841dc8063063603d410c8cd30239002e02d80d1007a006c15083b9005e1a8c18d81550432002a021c41500c2326c3f2850b00b6012443d403d80b6036c01e80d1077203a438a815c807b01ec02d80e901b604dc0218069004e01dc1b7836706e2114448e803d0712086c10b847100cd00f603d80890ba600f4188846b012901a602d808901b603a403e803707fa023406883b900d2016c06d805f01cd023602d8197114202a42a081c70dfe023203ec05b008603441dc80e901b60014005804902aa3554034404380b603441dc80e901b6087405a8043000a012403480c31aaa047c0e0820306a5010e07480b50086086403e40eb80b60ee40ae40e981b603a402d808501cd03a609b80db01fe016c07340318062039e19c88ee81c708ac0fd82a9050d037e02d867081a300d402d88e4815701ec055408d811a37aa065c071116101360588a0e802701ec0788a190fae1e3450882c9012612bc2ac861f179e032411c87d50e9e1d4c227804b0552080c50189f3057e19e41998c3b07d21c9406f8e39002618ec18540138c3e1ef43c98753095e032c331865f09260bac00985f9052a15ac02683088117))) (q (q (ReplayFast.packedGroup 3 0x1f45d94003801609e400283f3001e000c00680a10012034c0128017010a2862002c00704f2002c00680090006004400780a102ea012c04e843f1bd61bfc0f0850b000a1dba008c003001a02840048197001637ac0af80110586001c3f780670219004605180b7015a1a2c265814a800f003c00680a1000d003e00580ab04f1000e00582790156002c00480a302ea000c1db80c300a616c42cf80bc800700340058279001205d4001809d032e01cc0508097018601942d840038012002c00680a104f205d40018006801b01dc005400982ea0102001c3b70722065c05184c908fe00e403980790042176c1628003001e) (ReplayFast.packedGroup 2 0x405c89c90502008c003844f08ee1f6c383800b136a270402d8013136e012c004400b800202e44e48307000f000400389be801306644dc400781b6000c000801b1289001600180b1006a00aa001c00501e6000a002c001000a14944e14005800601c417c8119028a051c07c80a3008e01fc06586371056)) (q (ReplayFast.packedGroup 1 0xc10680608007001c001802a800f000400280b50136001c0bd833900c1001e0008003029e001c05a809b069d001e00189568003001400089bb000a) (ReplayFast.packedGroup 0 0x5000205ec0014005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23322 : (runProg 6 (evenMask 217) (s23322,get4 s23322 0) p23322).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h44 h56 h60 h64 h68 h78 h80 h84 h103 h108 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s23322 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4023,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z980,(R (R Z5125 u14 14) u78 78),Z980,Z980⟩,⟨Z1765,Z7206,Z1765,Z1765⟩,(R u84 Z2670 84)⟩,⟨⟨(R u68 Z189 68),Z4316,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1190,(R Z5543 u103 103),Z1190,Z1190⟩,⟨Z1975,Z7518,Z1975,Z1975⟩,Z2979⟩,⟨⟨Z389,Z4799,Z389,Z389⟩,⟨Z1362,Z6354,Z1362,Z1362⟩,⟨(R Z2236 u108 108),Z7665,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3331⟩,⟨⟨(R u16 Z577 16),Z4977,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),Z6973,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z7833,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4096,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R (R Z5151 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1824,Z7259,Z1824,Z1824⟩,(R u56 Z2749 56)⟩,⟨⟨Z283,Z4516,Z283,Z283⟩,⟨(R u56 Z1216 56),Z5738,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2037,Z7544,Z2037,Z2037⟩,(R u127 Z3042 127)⟩,⟨⟨Z475,Z4838,Z475,Z475⟩,⟨Z1407,Z6458,Z1407,Z1407⟩,⟨(R u60 (R u44 Z2256 44) 60),Z7700,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3465⟩,⟨⟨Z750,Z5015,Z750,Z750⟩,⟨(R u29 Z1565 29),Z7004,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2512 113),Z3729⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4147 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5185 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1865 u108 108),Z7341,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u56 Z2794 56)⟩,⟨⟨Z321,Z4596,Z321,Z321⟩,⟨(R u29 Z1267 29),Z6062,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2080 u103 103) u120 120),Z7606,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z511 u78 78),Z4887,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1434 u20 20),Z6550,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2318 109),Z7738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536⟩,⟨⟨(R u16 Z796 16),(R (R (R Z5065 u14 14) u78 78) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1647,Z7084,Z1647,Z1647⟩,(R u49 Z2532 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4167 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5437,Z1148,Z1148⟩,⟨Z1950,(R Z7500 u64 64),Z1950,Z1950⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R Z352 u103 103),(R (R Z4755 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1335,Z6154,Z1335,Z1335⟩,⟨(R Z2184 u108 108),Z7644,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3246 127)⟩,⟨⟨Z551,Z4924,Z551,Z551⟩,⟨(R u29 Z1477 29),Z6887,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z7774,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3596⟩,⟨⟨(R u84 Z922 84),(R (R Z5102 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1712,(R Z7117 u64 64),Z1712,Z1712⟩,(R u49 Z2590 49),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),(R (R Z5132 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1791,Z7212,Z1791,Z1791⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z227 65),Z4334,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1197,Z5587,Z1197,Z1197⟩,⟨Z1987,Z7523,Z1987,Z1987⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z403 u80 80),Z4806,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1381,Z6382,Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z7676,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3341⟩,⟨⟨(R u68 Z593 68),Z4984,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1509 29),Z6978,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2484 u80 80) u108 108),Z3671⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4123 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1065,(R (R Z5158 u14 14) u78 78),Z1065,Z1065⟩,⟨(R u44 Z1832 44),Z7284,(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2770⟩,⟨⟨(R Z294 u78 78),Z4534,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1228 84),Z5774,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 Z2042 56),Z7554,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z485 u14 14),Z4847,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1411,Z6478,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2261 44) 60),Z7709,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3491⟩,⟨⟨(R Z772 u80 80),Z5027,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z7012,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2516 113),Z3739⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4151 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,Z5233,Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z7362,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z328,Z4737,Z328,Z328⟩,⟨(R u93 Z1292 93),Z6082,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z7610,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3195⟩,⟨⟨Z522,(R (R Z4907 u14 14) u78 78),Z522,Z522⟩,⟨(R u84 Z1447 84),Z6578,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2324 109),Z7743,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3543⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5071 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z7089,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2552 113),Z3861⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4171 u14 14) u78 78),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1158,Z5458,Z1158,Z1158⟩,⟨Z1960,Z7504,Z1960,Z1960⟩,Z2893⟩,⟨⟨Z357,(R (R Z4759 u14 14) u78 78),Z357,Z357⟩,⟨Z1343,Z6202,Z1343,Z1343⟩,⟨(R Z2188 u108 108),Z7649,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z559,(R Z4929 u103 103),Z559,Z559⟩,⟨(R u93 Z1485 93),Z6914,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2386 45),Z7788,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3616⟩,⟨⟨Z928,(R (R (R Z5107 u14 14) u78 78) u103 103),Z928,Z928⟩,⟨Z1735,Z7137,Z1735,Z1735⟩,(R u113 Z2604 113),(R (R Z3980 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 (R u68 Z1027 68) 84),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨(R Z1814 u103 103),Z7235,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2726 113)⟩,⟨⟨Z244,Z4362,Z244,Z244⟩,⟨Z1201,Z5632,Z1201,Z1201⟩,⟨Z2000,Z7534,Z2000,Z2000⟩,Z2997⟩,⟨⟨(R u65 Z440 65),Z4816,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1385,Z6418,Z1385,Z1385⟩,⟨(R u44 Z2246 44),(R Z7686 u64 64),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3378⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4994 u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z6982,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2497 49),Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4132 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u93 Z1082 93),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1848 68),Z7309,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z298 u78 78),(R Z4558 u103 103),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u84 Z1233 84),Z5845,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u56 Z2049 56),(R Z7560 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z499,Z4862,Z499,Z499⟩,⟨Z1416,(R Z6490 u64 64),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z7721,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3500⟩,⟨⟨(R u16 Z782 16),Z5042,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7028,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2521 113),Z3767⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4156 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1140,Z5271,Z1140,Z1140⟩,⟨Z1931,Z7375,Z1931,Z1931⟩,(R u56 Z2846 56)⟩,⟨⟨Z334,Z4742,Z334,Z334⟩,⟨Z1307,Z6114,Z1307,Z1307⟩,⟨Z2136,Z7635,Z2136,Z2136⟩,(R Z3205 u125 125)⟩,⟨⟨Z542,(R (R Z4911 u14 14) u78 78),Z542,Z542⟩,⟨(R u84 Z1456 84),Z6606,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2331 45),(R Z7747 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5091 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7093,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2556 113),Z3874⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z4184 u14 14) u78 78),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1170,Z5476,Z1170,Z1170⟩,⟨Z1966,Z7509,Z1966,Z1966⟩,(R u113 Z2933 113)⟩,⟨⟨(R u16 Z367 16),(R (R Z4763 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1353,Z6245,Z1353,Z1353⟩,⟨(R u44 Z2199 44),Z7655,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3306⟩,⟨⟨Z563,Z4955,Z563,Z563⟩,⟨(R u93 Z1490 93),Z6948,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z7804,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩,⟨⟨Z954,(R (R Z5113 u14 14) u78 78),Z954,Z954⟩,⟨Z1752,Z7149,Z1752,Z1752⟩,(R u113 Z2615 113),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4076,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u68 Z1032 68) 84),(R (R Z5146 u14 14) u78 78),(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1819,Z7246,Z1819,Z1819⟩,(R u56 Z2738 56)⟩,⟨⟨(R Z269 u14 14),Z4388,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1209,(R Z5664 u103 103),Z1209,Z1209⟩,⟨Z2031,Z7540,Z2031,Z2031⟩,(R u60 Z3008 60)⟩,⟨⟨Z459,Z4824,Z459,Z459⟩,⟨Z1395,Z6449,Z1395,Z1395⟩,⟨(R u44 Z2251 44),Z7692,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3417⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5004 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z6988,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2508 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4138 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,(R (R Z5173 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1856,Z7314,Z1856,Z1856⟩,(R Z2786 u120 120)⟩,⟨⟨Z308,Z4584,Z308,Z308⟩,⟨Z1241,Z6046,Z1241,Z1241⟩,⟨Z2069,Z7570,Z2069,Z2069⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z506 u78 78),Z4874,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1425,Z6522,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z7730,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3517⟩,⟨⟨(R u16 Z786 16),(R (R Z5061 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1606,Z7054,Z1606,Z1606⟩,(R u49 Z2528 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4162 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1144,(R Z5423 u103 103),Z1144,Z1144⟩,⟨Z1943,Z7493,Z1943,Z1943⟩,(R u56 Z2853 56)⟩,⟨⟨(R Z348 u103 103),Z4749,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1323,Z6134,Z1323,Z1323⟩,⟨Z2170,Z7640,Z2170,Z2170⟩,(R Z3209 u125 125)⟩,⟨⟨Z546,(R (R Z4915 u14 14) u78 78),Z546,Z546⟩,⟨(R u29 Z1471 29),Z6658,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2337 45),Z7770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3581⟩,⟨⟨(R Z907 u20 20),(R (R Z5095 u14 14) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7109,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2579 49),Z3878⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4210,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1177,Z5522,Z1177,Z1177⟩,⟨Z1971,Z7513,Z1971,Z1971⟩,(R u60 Z2959 60)⟩,⟨⟨(R u68 Z380 68),Z4774,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1357,Z6274,Z1357,Z1357⟩,⟨Z2229,Z7661,Z2229,Z2229⟩,Z3319⟩,⟨⟨(R u44 Z569 44),Z4969,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1496 93),Z6953,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z7809,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3639⟩,⟨⟨(R u84 Z967 84),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1760,(R Z7166 u64 64),Z1760,Z1760⟩,(R u60 (R u56 Z2633 56) 60),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4024,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R (R Z5127 u14 14) u78 78),Z988,Z988⟩,⟨Z1770,Z7207,Z1770,Z1770⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u1 Z195 1),Z4318,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R Z5560 u103 103),Z1193,Z1193⟩,⟨Z1976,Z7520,Z1976,Z1976⟩,Z2989⟩,⟨⟨(R u68 Z391 68),Z4802,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1368,Z6362,Z1368,Z1368⟩,⟨(R Z2237 u108 108),(R Z7666 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3333⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4979,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u29 Z1504 29),Z6974,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2469,Z7834,Z2469,Z2469⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z4100,Z35,Z35⟩,⟨(R u29 Z1044 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),Z7262,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u56 Z2750 56)⟩,⟨⟨Z285,Z4518,Z285,Z285⟩,⟨(R u56 Z1217 56),(R Z5753 u103 103),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2038 56),(R Z7545 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u127 Z3044 127)⟩,⟨⟨Z479,Z4839,Z479,Z479⟩,⟨Z1408,Z6462,Z1408,Z1408⟩,⟨(R u44 Z2257 44),Z7702,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3472⟩,⟨⟨Z767,Z5016,Z767,Z767⟩,⟨(R u29 Z1567 29),(R Z7008 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2513 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4148 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1117,Z5213,Z1117,Z1117⟩,⟨Z1871,Z7350,Z1871,Z1871⟩,(R u56 Z2797 56)⟩,⟨⟨Z322,(R (R Z4733 u14 14) u78 78),Z322,Z322⟩,⟨(R u93 Z1281 93),Z6066,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z7607,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R Z3181 u64 64)⟩,⟨⟨Z512,Z4889,Z512,Z512⟩,⟨(R u84 Z1441 84),Z6554,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),Z7739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3538⟩,⟨⟨(R u16 Z797 16),(R (R Z5066 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1650,Z7085,Z1650,Z1650⟩,(R u113 Z2549 113),Z3832⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4168 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1149,Z5441,Z1149,Z1149⟩,⟨Z1951,Z7501,Z1951,Z1951⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨Z353,(R (R Z4756 u14 14) u78 78),Z353,Z353⟩,⟨Z1337,(R Z6166 u64 64),Z1337,Z1337⟩,⟨(R Z2185 u108 108),Z7646,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨(R u29 Z1481 29),Z6889,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2361 109),(R Z7775 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3613⟩,⟨⟨(R u84 Z923 84),(R (R Z5104 u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1723,Z7122,Z1723,Z1723⟩,(R u49 Z2591 49),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4050 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),(R (R Z5133 u14 14) u78 78),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨Z1799,Z7224,Z1799,Z1799⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z232 65),Z4336,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1198,Z5596,Z1198,Z1198⟩,⟨Z1996,Z7525,Z1996,Z1996⟩,(R Z2994 u124 124)⟩,⟨⟨Z406,Z4811,Z406,Z406⟩,⟨Z1382,Z6386,Z1382,Z1382⟩,⟨Z2241,Z7678,Z2241,Z2241⟩,Z3372⟩,⟨⟨Z594,Z4986,Z594,Z594⟩,⟨(R u93 Z1527 93),Z6979,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R Z2485 u80 80),Z3672⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4124 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1070 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1835 44),(R Z7291 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2778⟩,⟨⟨(R Z295 u78 78),Z4546,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1229,(R Z5794 u103 103),Z1229,Z1229⟩,⟨Z2043,Z7555,Z2043,Z2043⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z488,Z4849,Z488,Z488⟩,⟨Z1412,Z6482,Z1412,Z1412⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7710,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3495⟩,⟨⟨(R Z773 u80 80),(R Z5031 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7013,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2517 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4152 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,(R Z5260 u103 103),Z1133,Z1133⟩,⟨(R u109 Z1917 109),Z7364,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 Z2841 56)⟩,⟨⟨Z329,Z4739,Z329,Z329⟩,⟨(R u93 Z1293 93),Z6086,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R Z7611 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3196⟩,⟨⟨Z531,(R (R Z4908 u14 14) u78 78),Z531,Z531⟩,⟨(R u84 Z1450 84),Z6582,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),Z7744,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1656 u80 80),Z7090,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2553 113),Z3866⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4172 u14 14) u78 78),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1161,Z5459,Z1161,Z1161⟩,⟨Z1962,Z7506,Z1962,Z1962⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z361 16),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1348,Z6214,Z1348,Z1348⟩,⟨Z2189,(R Z7651 u64 64),Z2189,Z2189⟩,(R u127 Z3293 127)⟩,⟨⟨Z560,Z4930,Z560,Z560⟩,⟨(R u93 Z1486 93),Z6918,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2393 45),(R Z7790 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3617⟩,⟨⟨Z934,(R (R Z5108 u14 14) u78 78),Z934,Z934⟩,⟨Z1736,Z7139,Z1736,Z1736⟩,(R u113 Z2612 113),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4056,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 (R u68 Z1029 68) 84),(R (R Z5141 u14 14) u78 78),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1815,Z7239,Z1815,Z1815⟩,(R Z2731 u125 125)⟩,⟨⟨Z247,Z4378,Z247,Z247⟩,⟨Z1203,Z5633,Z1203,Z1203⟩,⟨Z2001,Z7535,Z2001,Z2001⟩,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z441 65),Z4817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,Z6426,Z1389,Z1389⟩,⟨(R u44 Z2247 44),Z7688,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3384⟩,⟨⟨Z618,Z4997,Z618,Z618⟩,⟨(R u93 Z1533 93),Z6984,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2505 49),Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4134 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1083 93),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,Z7310,Z1850,Z1850⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z299 u78 78),(R Z4559 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1235,Z5935,Z1235,Z1235⟩,⟨(R u56 Z2050 56),(R Z7565 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z500,Z4863,Z500,Z500⟩,⟨(R u60 Z1417 60),Z6494,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2301 45),Z7724,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3501⟩,⟨⟨(R u16 Z783 16),(R (R Z5058 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1593 93),(R Z7030 u64 64),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2522,Z3773⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,Z5272,Z1141,Z1141⟩,⟨Z1936,Z7489,Z1936,Z1936⟩,(R u56 Z2847 56)⟩,⟨⟨Z340,(R Z4743 u103 103),Z340,Z340⟩,⟨Z1316,Z6118,Z1316,Z1316⟩,⟨(R u44 Z2150 44),Z7637,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3206 u125 125)⟩,⟨⟨Z543,(R (R Z4912 u14 14) u78 78),Z543,Z543⟩,⟨(R Z1462 u124 124),Z6610,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2332 45),(R Z7758 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3574⟩,⟨⟨Z883,(R (R Z5092 u14 14) u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7094 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z3875⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4194,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1171,Z5501,Z1171,Z1171⟩,⟨Z1967,Z7510,Z1967,Z1967⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z368 16),(R (R Z4766 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1354,Z6246,Z1354,Z1354⟩,⟨Z2204,Z7656,Z2204,Z2204⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z564,Z4957,Z564,Z564⟩,⟨(R u93 Z1491 93),Z6949,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7805,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3633⟩,⟨⟨(R Z957 u20 20),(R (R Z5116 u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1753,(R Z7151 u64 64),Z1753,Z1753⟩,(R u113 Z2616 113),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4087,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u68 Z1034 68) 84),(R (R Z5148 u14 14) u78 78),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨(R u44 Z1820 44),Z7248,(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2742⟩,⟨⟨Z270,(R Z4390 u103 103),Z270,Z270⟩,⟨(R u56 Z1210 56),(R Z5709 u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2033 56),Z7541,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u60 Z3009 60)⟩,⟨⟨Z462,Z4829,Z462,Z462⟩,⟨Z1396,Z6450,Z1396,Z1396⟩,⟨(R u60 (R u44 Z2252 44) 60),Z7694,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3460⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5007,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z6989,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2509 113),Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4142 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5176 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u68 Z1857 68),Z7316,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2787⟩,⟨⟨Z309,(R Z4590 u103 103),Z309,Z309⟩,⟨(R u84 Z1244 84),Z6050,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2071,(R Z7577 u64 64),Z2071,Z2071⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z507 u78 78),(R Z4877 u103 103),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 Z1426 60),Z6534,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2314 109),(R Z7731 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3527⟩,⟨⟨(R u16 Z787 16),(R (R Z5062 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),Z7066,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u49 Z2529 49),Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4163 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1145,Z5426,Z1145,Z1145⟩,⟨Z1945,Z7495,Z1945,Z1945⟩,(R u56 Z2856 56)⟩,⟨⟨(R Z349 u103 103),(R (R Z4751 u14 14) u78 78),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1327,Z6138,Z1327,Z1327⟩,⟨Z2179,Z7641,Z2179,Z2179⟩,(R u127 Z3242 127)⟩,⟨⟨Z547,(R (R Z4916 u14 14) u78 78),Z547,Z547⟩,⟨(R u29 Z1472 29),Z6674,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),Z7771,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3589⟩,⟨⟨Z908,(R (R Z5096 u14 14) u78 78),Z908,Z908⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7110,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2587 49),Z3879⟩⟩,⟨⟨⟨(R u68 Z185 68),(R Z4222 u103 103),(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1184,Z5527,Z1184,Z1184⟩,⟨Z1972,Z7514,Z1972,Z1972⟩,(R u60 Z2962 60)⟩,⟨⟨Z382,Z4775,Z382,Z382⟩,⟨Z1358,Z6278,Z1358,Z1358⟩,⟨Z2230,Z7662,Z2230,Z2230⟩,Z3320⟩,⟨⟨(R u16 Z571 16),Z4970,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6956,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z7811 u64 64),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3641⟩,⟨⟨(R u84 Z968 84),(R (R Z5120 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1761,Z7202,Z1761,Z1761⟩,(R u60 (R u56 Z2639 56) 60),Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),(R (R Z5128 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z7209,Z1788,Z1788⟩,Z2705⟩,⟨⟨(R u65 Z221 65),Z4326,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1195,(R Z5564 u103 103),Z1195,Z1195⟩,⟨Z1983,(R Z7521 u64 64),Z1983,Z1983⟩,Z2990⟩,⟨⟨(R u68 Z392 68),Z4804,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1369,Z6366,Z1369,Z1369⟩,⟨(R Z2238 u108 108),Z7673,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3335⟩,⟨⟨(R u44 Z581 44),Z4980,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1505 29),Z6976,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2475,Z7840,Z2475,Z2475⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4104,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1056 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1829 44),Z7267,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2754⟩,⟨⟨Z289,Z4519,Z289,Z289⟩,⟨(R u56 Z1221 56),(R Z5762 u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2039,Z7552,Z2039,Z2039⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z481 u14 14),Z4840,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1409,Z6470,Z1409,Z1409⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7706,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3488⟩,⟨⟨Z768,(R Z5021 u103 103),Z768,Z768⟩,⟨(R u93 Z1580 93),Z7010,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2514 113),Z3735⟩⟩,⟨⟨⟨Z88,(R (R Z4149 u14 14) u78 78),Z88,Z88⟩,⟨Z1119,Z5224,Z1119,Z1119⟩,⟨(R u45 Z1873 45),Z7353,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u127 Z2828 127)⟩,⟨⟨Z323,Z4734,Z323,Z323⟩,⟨(R u93 Z1286 93),Z6070,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,Z7608,Z2083,Z2083⟩,(R Z3182 u64 64)⟩,⟨⟨Z518,(R (R Z4904 u14 14) u78 78),Z518,Z518⟩,⟨Z1442,Z6558,Z1442,Z1442⟩,⟨(R u109 Z2321 109),(R Z7740 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3540⟩,⟨⟨(R u16 (R Z803 u14 14) 16),(R (R Z5067 u14 14) u78 78),(R u16 (R Z803 u14 14) 16),(R u16 (R Z803 u14 14) 16)⟩,⟨(R Z1653 u80 80),Z7086,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2550 113),Z3854⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R (R Z4169 u14 14) u78 78),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1154,Z5447,Z1154,Z1154⟩,⟨Z1954,Z7502,Z1954,Z1954⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R u16 Z355 16),(R (R Z4757 u14 14) u78 78),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1341,Z6178,Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z7647,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z556,Z4927,Z556,Z556⟩,⟨(R u29 Z1483 29),Z6893,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),Z7785,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3614⟩,⟨⟨Z926,(R (R Z5105 u14 14) u78 78),Z926,Z926⟩,⟨Z1733,Z7125,Z1733,Z1733⟩,(R u113 Z2602 113),(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4051 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),(R (R Z5138 u14 14) u78 78),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1800,Z7227,Z1800,Z1800⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z233 65),(R Z4338 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1199,Z5603,Z1199,Z1199⟩,⟨Z1998,Z7531,Z1998,Z1998⟩,(R Z2995 u124 124)⟩,⟨⟨(R u1 Z408 1),Z4814,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z6402,Z1383,Z1383⟩,⟨(R u44 Z2244 44),Z7679,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3375⟩,⟨⟨(R u68 Z599 68),Z4991,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1528 93),Z6980,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2486 u80 80) u108 108),Z3675⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4130 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z7307,Z1845,Z1845⟩,Z2779⟩,⟨⟨Z296,Z4555,Z296,Z296⟩,⟨Z1230,Z5809,Z1230,Z1230⟩,⟨(R u56 Z2044 56),(R Z7556 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3061 60)⟩,⟨⟨Z489,Z4854,Z489,Z489⟩,⟨Z1413,Z6486,Z1413,Z1413⟩,⟨(R u44 Z2264 44),(R Z7711 u64 64),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3496⟩,⟨⟨(R Z774 u80 80),(R Z5034 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1590 93),Z7014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2518 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4154 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,Z5263,Z1134,Z1134⟩,⟨(R Z1920 u103 103),Z7371,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u56 Z2843 56)⟩,⟨⟨Z331,Z4740,Z331,Z331⟩,⟨(R u93 Z1299 93),Z6090,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z7633,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3198⟩,⟨⟨Z539,(R (R Z4909 u14 14) u78 78),Z539,Z539⟩,⟨Z1451,Z6586,Z1451,Z1451⟩,⟨(R (R u109 Z2328 109) u125 125),Z7745,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1657 u80 80),Z7091,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2554 113),Z3868⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z4182 u14 14) u78 78),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1167,Z5464,Z1167,Z1167⟩,⟨Z1963,Z7507,Z1963,Z1963⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 Z362 16),(R (R Z4761 u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1349,Z6238,Z1349,Z1349⟩,⟨(R u44 Z2197 44),Z7652,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3294 127)⟩,⟨⟨Z561,Z4932,Z561,Z561⟩,⟨(R u93 Z1487 93),Z6946,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2395 45),Z7794,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3619⟩,⟨⟨Z936,(R (R Z5109 u14 14) u78 78),Z936,Z936⟩,⟨Z1737,Z7146,Z1737,Z1737⟩,(R u113 Z2613 113),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1030 84),(R (R Z5142 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1817 u103 103),Z7240,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2734⟩,⟨⟨Z263,Z4382,Z263,Z263⟩,⟨Z1204,Z5645,Z1204,Z1204⟩,⟨Z2002,Z7537,Z2002,Z2002⟩,Z2999⟩,⟨⟨(R u65 Z446 65),(R Z4818 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,Z6430,Z1390,Z1390⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7689,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3385⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5002,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z6986,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2506 113),Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4135 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1088 93),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u68 Z1851 68),Z7311,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z2783 u120 120)⟩,⟨⟨Z300,(R Z4560 u103 103),Z300,Z300⟩,⟨(R u84 Z1238 84),Z6030,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2052,Z7568,Z2052,Z2052⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z501,Z4866,Z501,Z501⟩,⟨(R u60 Z1420 60),Z6502,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2303 45),(R Z7726 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3505⟩,⟨⟨(R u16 Z784 16),(R (R Z5059 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z7035 u64 64),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u49 Z2525 49),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1142,(R Z5290 u103 103),Z1142,Z1142⟩,⟨Z1937,Z7490,Z1937,Z1937⟩,(R u56 Z2850 56)⟩,⟨⟨Z343,Z4744,Z343,Z343⟩,⟨Z1321,Z6122,Z1321,Z1321⟩,⟨(R u44 Z2151 44),Z7638,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3207 u125 125)⟩,⟨⟨Z544,(R (R (R Z4913 u14 14) u78 78) u103 103),Z544,Z544⟩,⟨(R u29 Z1468 29),Z6614,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z7760,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3575⟩,⟨⟨(R Z905 u20 20),(R (R Z5093 u14 14) u78 78),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7099,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2576 49),Z3876⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4196,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1172,Z5510,Z1172,Z1172⟩,⟨Z1969,(R Z7511 u64 64),Z1969,Z1969⟩,Z2946⟩,⟨⟨Z369,Z4769,Z369,Z369⟩,⟨Z1355,Z6247,Z1355,Z1355⟩,⟨Z2209,Z7657,Z2209,Z2209⟩,Z3317⟩,⟨⟨Z565,Z4964,Z565,Z565⟩,⟨(R u93 Z1493 93),Z6950,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z7806,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3635⟩,⟨⟨(R Z959 u20 20),(R (R Z5117 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1755,Z7160,Z1755,Z1755⟩,(R u113 Z2617 113),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4091 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z1035 68) 84),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z1821,Z7251,Z1821,Z1821⟩,(R u56 Z2747 56)⟩,⟨⟨Z276,(R Z4392 u103 103),Z276,Z276⟩,⟨(R u56 Z1211 56),(R Z5717 u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2034,Z7542,Z2034,Z2034⟩,(R u127 Z3037 127)⟩,⟨⟨Z469,Z4831,Z469,Z469⟩,⟨Z1402,Z6451,Z1402,Z1402⟩,⟨(R u44 Z2253 44),Z7697,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3462⟩,⟨⟨Z724,Z5010,Z724,Z724⟩,⟨(R u29 Z1556 29),Z6993,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2510 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4143 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R (R Z5178 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u68 Z1860 68),Z7318,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u56 Z2790 56)⟩,⟨⟨Z310,(R Z4591 u103 103),Z310,Z310⟩,⟨(R Z1251 u120 120),Z6054,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2074,Z7580,Z2074,Z2074⟩,Z3158⟩,⟨⟨(R Z508 u78 78),(R Z4881 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1429 60),Z6538,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2315 109),Z7733,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3528⟩,⟨⟨(R u16 Z794 16),(R (R Z5063 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1628 u64 64),Z7082,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2530 49),Z3827⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4164 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,Z5434,Z1146,Z1146⟩,⟨Z1947,Z7497,Z1947,Z1947⟩,(R u56 Z2859 56)⟩,⟨⟨(R Z350 u103 103),(R (R Z4753 u14 14) u78 78),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1329,Z6146,Z1329,Z1329⟩,⟨Z2182,(R Z7642 u64 64),Z2182,Z2182⟩,(R u127 Z3244 127)⟩,⟨⟨Z548,(R (R Z4919 u14 14) u78 78),Z548,Z548⟩,⟨(R u29 Z1473 29),Z6682,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z7772,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3591⟩,⟨⟨(R u84 Z920 84),(R (R Z5097 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7112,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2588 49),Z3881⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4232,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1186,(R Z5534 u103 103),Z1186,Z1186⟩,⟨Z1973,Z7516,Z1973,Z1973⟩,Z2965⟩,⟨⟨(R u68 Z385 68),(R Z4776 u103 103),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1359,Z6286,Z1359,Z1359⟩,⟨Z2231,Z7663,Z2231,Z2231⟩,Z3325⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4971 u103 103),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1500,(R Z6958 u64 64),Z1500,Z1500⟩,⟨Z2435,(R Z7814 u64 64),Z2435,Z2435⟩,Z3642⟩,⟨⟨(R u84 Z969 84),(R (R Z5121 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1762,Z7203,Z1762,Z1762⟩,(R u60 (R u56 Z2645 56) 60),(R Z4018 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4028,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),(R (R Z5131 u14 14) u78 78),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z1789,Z7210,Z1789,Z1789⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),Z4332,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1196,Z5572,Z1196,Z1196⟩,⟨Z1984,Z7522,Z1984,Z1984⟩,Z2991⟩,⟨⟨(R u68 Z398 68),(R Z4805 u103 103),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1380,Z6378,Z1380,Z1380⟩,⟨(R Z2239 u108 108),Z7674,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3339⟩,⟨⟨(R u44 (R u16 Z584 16) 44),(R Z4983 u103 103),(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1507 29),Z6977,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7847 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4122 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),(R (R (R Z5157 u14 14) u78 78) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z7269,Z1830,Z1830⟩,Z2769⟩,⟨⟨Z292,(R Z4522 u103 103),Z292,Z292⟩,⟨(R Z1222 u20 20),(R Z5763 u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u56 Z2040 56),Z7553,(R u56 Z2040 56),(R u56 Z2040 56)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R Z482 u14 14),(R Z4841 u103 103),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1410,Z6474,Z1410,Z1410⟩,⟨(R u60 (R u44 Z2259 44) 60),Z7707,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3489⟩,⟨⟨(R Z771 u80 80),Z5022,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z7011,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2515 113),Z3738⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4150 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1125,(R Z5227 u103 103),Z1125,Z1125⟩,⟨(R u109 Z1905 109),Z7356,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z2831 127)⟩,⟨⟨Z325,Z4736,Z325,Z325⟩,⟨(R u93 Z1287 93),Z6078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),Z7609,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3183⟩,⟨⟨Z519,(R (R Z4906 u14 14) u78 78),Z519,Z519⟩,⟨(R u84 Z1444 84),Z6570,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z7742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5068 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,Z7087,Z1654,Z1654⟩,(R u113 Z2551 113),Z3860⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4170 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1155,Z5457,Z1155,Z1155⟩,⟨Z1956,Z7503,Z1956,Z1956⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨Z356,(R (R Z4758 u14 14) u78 78),Z356,Z356⟩,⟨Z1342,Z6186,Z1342,Z1342⟩,⟨Z2187,Z7648,Z2187,Z2187⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z557,Z4928,Z557,Z557⟩,⟨(R u93 Z1484 93),Z6909,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2384 45),(R Z7786 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3615⟩,⟨⟨Z927,(R (R Z5106 u14 14) u78 78),Z927,Z927⟩,⟨Z1734,Z7129,Z1734,Z1734⟩,(R u113 Z2603 113),(R (R Z3979 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4052 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 (R u68 Z1025 68) 84),(R (R Z5139 u14 14) u78 78),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1813 u103 103),Z7230,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z239 65),(R Z4340 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,Z5623,Z1200,Z1200⟩,⟨Z1999,Z7533,Z1999,Z1999⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z434 65),Z4815,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1384,Z6410,Z1384,Z1384⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7681 u64 64),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3376⟩,⟨⟨(R u68 Z605 68),Z4992,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1530 93),(R Z6981 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R Z2487 u80 80) u108 108),Z3677⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4131 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1847,Z7308,Z1847,Z1847⟩,Z2780⟩,⟨⟨(R Z297 u78 78),Z4556,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u84 Z1232 84),(R Z5830 u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 Z2046 56),Z7558,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z495,(R Z4860 u103 103),Z495,Z495⟩,⟨Z1414,(R Z6489 u64 64),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z7720,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩,⟨⟨Z776,Z5037,Z776,Z776⟩,⟨(R u93 Z1591 93),Z7024,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2519 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4155 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1137,(R Z5269 u103 103),Z1137,Z1137⟩,⟨Z1924,Z7372,Z1924,Z1924⟩,(R u56 Z2844 56)⟩,⟨⟨Z332,Z4741,Z332,Z332⟩,⟨Z1304,Z6106,Z1304,Z1304⟩,⟨Z2133,Z7634,Z2133,Z2133⟩,Z3199⟩,⟨⟨Z541,(R (R Z4910 u14 14) u78 78),Z541,Z541⟩,⟨(R u84 Z1453 84),Z6590,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2329,Z7746,Z2329,Z2329⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5090 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1658 u80 80),Z7092,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2555 113),Z3873⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R (R Z4183 u14 14) u78 78),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1169,Z5474,Z1169,Z1169⟩,⟨Z1964,Z7508,Z1964,Z1964⟩,(R u113 Z2928 113)⟩,⟨⟨Z363,(R (R Z4762 u14 14) u78 78),Z363,Z363⟩,⟨Z1352,Z6242,Z1352,Z1352⟩,⟨(R u44 Z2198 44),Z7654,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3300 127)⟩,⟨⟨Z562,Z4935,Z562,Z562⟩,⟨(R u93 Z1489 93),Z6947,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z7803,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3620⟩,⟨⟨Z953,(R (R Z5110 u14 14) u78 78),Z953,Z953⟩,⟨Z1749,Z7148,Z1749,Z1749⟩,(R u113 Z2614 113),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R (R Z5143 u14 14) u78 78),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1818,Z7243,Z1818,Z1818⟩,(R u56 Z2736 56)⟩,⟨⟨(R Z268 u14 14),Z4384,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u56 Z1205 56),Z5658,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2030,(R Z7538 u64 64),Z2030,Z2030⟩,(R u60 Z3003 60)⟩,⟨⟨(R u65 Z447 65),Z4820,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6434,Z1394,Z1394⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7691,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3413⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5003,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u78 78),Z6987,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2507 113),Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4136 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1091,(R (R Z5172 u14 14) u78 78),Z1091,Z1091⟩,⟨(R u68 Z1854 68),Z7312,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z2784 u120 120)⟩,⟨⟨Z304,Z4564,Z304,Z304⟩,⟨(R u84 Z1239 84),Z6034,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2067,Z7569,Z2067,Z2067⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z505,(R Z4868 u103 103),Z505,Z505⟩,⟨(R u60 Z1423 60),Z6514,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2312 45),Z7727,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3506⟩,⟨⟨(R u16 Z785 16),(R (R Z5060 u14 14) u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7039,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u49 Z2526 49),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1143,Z5420,Z1143,Z1143⟩,⟨Z1940,Z7492,Z1940,Z1940⟩,(R u56 Z2852 56)⟩,⟨⟨Z347,Z4745,Z347,Z347⟩,⟨Z1322,Z6130,Z1322,Z1322⟩,⟨Z2156,Z7639,Z2156,Z2156⟩,(R Z3208 u125 125)⟩,⟨⟨Z545,(R (R Z4914 u14 14) u78 78),Z545,Z545⟩,⟨(R u29 Z1470 29),Z6654,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),(R Z7762 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3577⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2578 49),Z3877⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4208,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1173,Z5515,Z1173,Z1173⟩,⟨Z1970,Z7512,Z1970,Z1970⟩,(R u60 Z2958 60)⟩,⟨⟨(R u16 Z373 16),Z4772,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1356,Z6258,Z1356,Z1356⟩,⟨Z2215,Z7658,Z2215,Z2215⟩,Z3318⟩,⟨⟨(R u16 Z566 16),Z4968,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1494 93),Z6951,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z7808,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3637⟩,⟨⟨(R Z960 u20 20),(R (R Z5118 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1756,Z7163,Z1756,Z1756⟩,Z2628,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1037 84),(R (R Z5150 u14 14) u78 78),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u44 Z1823 44),Z7254,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u56 Z2748 56)⟩,⟨⟨Z277,Z4444,Z277,Z277⟩,⟨Z1215,Z5733,Z1215,Z1215⟩,⟨(R u56 Z2036 56),Z7543,(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u127 Z3038 127)⟩,⟨⟨Z473,Z4836,Z473,Z473⟩,⟨Z1406,Z6454,Z1406,Z1406⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7699,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3463⟩,⟨⟨(R u16 Z729 16),(R Z5013 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1564 29),(R Z7000 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2511 113),Z3726⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4146 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,(R (R Z5181 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u68 Z1863 68),(R Z7319 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u56 Z2791 56)⟩,⟨⟨Z320,Z4595,Z320,Z320⟩,⟨(R u29 Z1255 29),Z6058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2079 u103 103) u120 120),Z7585,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z510 u78 78),Z4883,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1432 60),Z6546,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2317 109),Z7735,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3531⟩,⟨⟨(R u16 Z795 16),(R (R Z5064 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1645,Z7083,Z1645,Z1645⟩,(R u49 Z2531 49),Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4166 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1147,Z5436,Z1147,Z1147⟩,⟨Z1948,Z7499,Z1948,Z1948⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z351 u103 103),(R (R Z4754 u14 14) u78 78),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1330,Z6150,Z1330,Z1330⟩,⟨(R Z2183 u108 108),Z7643,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3245 127)⟩,⟨⟨Z550,Z4923,Z550,Z550⟩,⟨(R u29 Z1474 29),(R Z6686 u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2358 109),Z7773,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3594⟩,⟨⟨(R u84 Z921 84),(R (R Z5100 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7115,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2589 49),Z3974⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4314,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1187,Z5537,Z1187,Z1187⟩,⟨Z1974,Z7517,Z1974,Z1974⟩,Z2978⟩,⟨⟨(R u68 Z386 68),Z4782,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1360,Z6350,Z1360,Z1360⟩,⟨Z2235,Z7664,Z2235,Z2235⟩,Z3328⟩,⟨⟨(R u44 Z575 44),Z4974,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1501 29),Z6971,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z7816 u64 64),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3644⟩,⟨⟨Z979,(R (R Z5122 u14 14) u78 78),Z979,Z979⟩,⟨Z1763,Z7204,Z1763,Z1763⟩,(R u84 Z2664 84),(R Z4019 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23322 ok23322)
