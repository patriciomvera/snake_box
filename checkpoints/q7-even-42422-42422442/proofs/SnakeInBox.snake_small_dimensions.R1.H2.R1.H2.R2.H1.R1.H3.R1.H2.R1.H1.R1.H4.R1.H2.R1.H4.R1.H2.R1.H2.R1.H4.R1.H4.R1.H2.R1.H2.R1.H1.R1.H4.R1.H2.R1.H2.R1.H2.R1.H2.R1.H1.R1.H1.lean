import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30540 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 95119098552453) (lf 117659019165736) (lf 95119098552453) (lf 95119098552453)) (node (lf 2056371) (lf 1130534360702631992) (lf 2056371) (lf 2056371)) (node (lf 16443547845) (lf 140749300858916) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 810742501865848876) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 7896161322331974303790) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 891787497707929608) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 24696963180) (lf 1044949475108126776) (lf 24696963180) (lf 24696963180))) (node (node (lf 18143082815497) (lf 6641584550441164013584) (lf 18143082815497) (lf 18143082815497)) (node (lf 8781505959233624260750) (lf 9371909876321398472788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 747675606019473422) (lf 51132995510293) (lf 51132995510293)) (lf 14093884496544365527102)) (node (node (lf 14429905047) (lf 6715425574329711493144) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 138000521674774) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305045) (lf 140748494503968) (lf 15101305045) (lf 15101305045)) (lf 3359023))) (node (node (node (lf 1335435) (lf 3211639) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 7896026213243641315372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8523358271) (lf 1130533262130511942) (lf 8523358271) (lf 8523358271)) (node (lf 16577847527) (lf 1153051257985663012) (lf 16577847527) (lf 16577847527))) (node (node (lf 84122371432581) (lf 954870335466537012) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 8265006135112823734324) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 8560036922513145774088) (lf 14027399367) (lf 14027399367)) (node (lf 1103514964915290292) (lf 1153049061109858372) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936828446616682632) (lf 8264952072126085890064) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446778294416) (lf 137997836353544) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 65426780905495) (lf 828743699054985236) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 10330428896601853558792) (lf 9371810764144247308312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 16846028832) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556818524) (lf 135251742343200) (lf 193520556818524) (lf 193520556818524)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 878285499884830736) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 1130537662458789992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638012073) (lf 1153051258119880742) (lf 15638012073) (lf 15638012073))) (node (node (lf 9597722763) (lf 13087801408) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 7896107283534492270646) (lf 103915460010125) (lf 103915460010125)) (node (lf 614411) (lf 8781478916191355863048) (lf 614411) (lf 614411)) (node (lf 140204310421687) (lf 140753327751276) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10182981059645284720644) (lf 116557896908816) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 137998104789004) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843415) (lf 1153051256911921172) (lf 1843415) (lf 1843415)) (lf 3391755)) (node (node (lf 12684796045) (lf 7084333443002902364200) (lf 12684796045) (lf 12684796045)) (node (lf 12953526455) (lf 1130531060825522212) (lf 12953526455) (lf 12953526455)) (node (lf 106994141370981130044981282) (lf 1062958370958917664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357))) (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402149) (lf 9371765740242601426990) (lf 128104447402149) (lf 128104447402149)) (node (lf 581699) (lf 5534689829625983565832) (lf 581699) (lf 581699)) (node (lf 8523735147) (lf 127557308907624) (lf 8523735147) (lf 8523735147))) (node (node (lf 11611021453) (lf 14362632278) (lf 11611021453) (lf 11611021453)) (node (lf 11142328850567594852366) (lf 116561118134336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123709085524113) (lf 738667307118886924) (lf 123709085524113) (lf 123709085524113)) (lf 2007225)) (node (node (lf 47832446984211) (lf 9371702677753190219800) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424645268) (lf 138002669092878) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 936856484699471894) (lf 680011) (lf 680011)) (lf 3424537)) (node (node (lf 53330676293657) (lf 7379562412976084877352) (lf 53330676293657) (lf 53330676293657)) (node (lf 516147) (lf 140754334040102) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 1108015258624950304) (lf 1876069) (lf 1876069)) (lf 3391835)))) (node (node (node (node (lf 155659) (lf 3342697) (lf 155659) (lf 155659)) (node (lf 125905424130181) (lf 139649252048936) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362575925) (lf 891820483057057819) (lf 4362575925) (lf 4362575925)) (node (lf 7449944167) (lf 1153022670682914852) (lf 7449944167) (lf 7449944167))) (node (node (lf 22541666230281) (lf 1008913530458210348) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118009301034107016) (lf 117659421818926) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 963880284776317062) (lf 1071931485487104008) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443662515) (lf 140751448506424) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 7822176171160722800656) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 106114751783081) (lf 139652339056726) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916741) (lf 1062927584633028622) (lf 14295916741) (lf 14295916741)) (lf 141304358887615)) (node (node (lf 13745439023113) (lf 7822230218754297856024) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 1130538756467507222) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 114360349671456) (lf 6510338135) (lf 6510338135)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3342711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 8265006130714777223212) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953575607) (lf 140754334302278) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1098975077242667046) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001391241) (lf 878307492667850806) (lf 92919001391241) (lf 92919001391241)) (node (lf 11068532857727317475340) (lf 9371846808334429126708) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512009) (lf 882802293115224072) (lf 13490512009) (lf 13490512009)) (node (lf 13798732086116386390102) (lf 1071971073811923014) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1543675923) (lf 7379517363785671557136) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1130504670667014152) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 1107966880112705556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3293443)) (node (node (lf 101715094462613) (lf 1143997876692156440) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 138004682096672) (lf 35737953542169) (lf 35737953542169)) (node (lf 193520556818464) (lf 1044936275599491104) (lf 193520556818464) (lf 193520556818464)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 963877532305375248) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 810743595539005486) (lf 31338833174537) (lf 31338833174537)) (node (lf 1441187618913452064) (lf 1130537662727225452) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 15906726059) (lf 1062950678941237304) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 963880284506996808) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486564) (lf 12214435894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59929625468997) (lf 936857583271591944) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577896681) (lf 9076861061328427384936) (lf 16577896681) (lf 16577896681))) (node (node (lf 14295408787) (lf 9371954874934276915216) (lf 14295408787) (lf 14295408787)) (node (lf 103916265447573) (lf 1130511268005314572) (lf 103916265447573) (lf 103916265447573)) (node (lf 1745097) (lf 891795194289324054) (lf 1745097) (lf 1745097)) (lf 3440913)) (node (node (lf 14765490324) (lf 7084360464600666636328) (lf 14765490324) (lf 14765490324)) (node (lf 106115288703129) (lf 1130538757407031332) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876163) (lf 127557308317728) (lf 1876163) (lf 1876163)) (lf 3440975))) (node (node (node (lf 4764917767) (lf 864783498371137576) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 7896071250339426730030) (lf 128104447402121) (lf 128104447402121)) (node (lf 1728707) (lf 8707529810309797806088) (lf 1728707) (lf 1728707)) (node (lf 8523735147) (lf 140753059053672) (lf 8523735147) (lf 8523735147))) (node (node (lf 3154255887) (lf 15033172035) (lf 3154255887) (lf 3154255887)) (node (lf 105015240155303) (lf 123158187999296) (lf 105015240155303) (lf 105015240155303)) (node (lf 15034097808) (lf 114358604791820) (lf 15034097808) (lf 15034097808)) (lf 1908921)) (node (node (lf 10256777044238889312262) (lf 774702703892070424) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 65424767508519) (lf 1130494775867523092) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 9076861016248450646038) (lf 1810635) (lf 1810635)) (lf 3195173)) (node (node (lf 303139) (lf 9371810772940340330536) (lf 303139) (lf 303139)) (node (lf 417835) (lf 16846028976) (lf 417835) (lf 417835)) (node (lf 7047258149) (lf 1108019656671526944) (lf 7047258149) (lf 7047258149)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855906) (lf 95669054717996) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559213) (lf 1130531062973005892) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 1062963872275464228) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760533807327459983364) (lf 819750800632234030) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7181033515) (lf 139649654702126) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 792723703497785352) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 1153051259327840312) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015049) (lf 774698305845559312) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390276241) (lf 137999849668635) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295802005) (lf 828759097989333006) (lf 14295802005) (lf 14295802005)) (lf 9445881521099197104318)) (node (node (lf 31337759301641) (lf 9371756720948718764056) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653869361651925142) (lf 11811422235) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 140748628738080) (lf 8523604055) (lf 8523604055)) (lf 3473719))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 127004935774343) (lf 954857684640301100) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819292335) (lf 130855843356782) (lf 12819292335) (lf 12819292335)) (node (lf 7047274569) (lf 8560118003799113007142) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379382255801213173892) (lf 900827140743299136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 117659824472116) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 1062946278210371592) (lf 15638012101) (lf 15638012101)) (node (lf 13798732086115580952630) (lf 1153052359779008582) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14161191059) (lf 864770298393133072) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 1130531058946473992) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14967038103) (lf 140749300727828) (lf 14967038103) (lf 14967038103)) (lf 3514795)) (node (node (lf 12416393367) (lf 123155503644696) (lf 12416393367) (lf 12416393367)) (node (lf 11511056563710617518104) (lf 1130494776941264932) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101305041) (lf 140749836845088) (lf 15101305041) (lf 15101305041)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 774708756306296856) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 9371756733043346669614) (lf 57728185999397) (lf 57728185999397)) (node (lf 141300197728433) (lf 140754334613612) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315497005) (lf 140749837828152) (lf 7315497005) (lf 7315497005))) (node (node (lf 42334217707533) (lf 116561319460940) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601103884) (lf 1071971069651173384) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105591) (lf 9076897092324469669996) (lf 2105591) (lf 2105591))) (node (node (lf 99516071190661) (lf 6641584554839210524696) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915996881045) (lf 140754333827084) (lf 103915996881045) (lf 103915996881045)) (node (lf 1646745) (lf 936838892513165334) (lf 1646745) (lf 1646745)) (lf 3522835)) (node (node (lf 14966513807) (lf 98967321215016) (lf 14966513807) (lf 14966513807)) (node (lf 12416622745) (lf 1130511269750145062) (lf 12416622745) (lf 12416622745)) (node (lf 1892547) (lf 135253889826848) (lf 1892547) (lf 1892547)) (lf 3424597))) (node (node (node (lf 11208302727) (lf 900827139132686376) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 900815588086579246) (lf 101716168319113) (lf 101716168319113)) (node (lf 97926681115941660810297348) (lf 6789077433839769534472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203773452463) (lf 140753864360052) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745239183) (lf 6198790635077291409424) (lf 11745239183) (lf 11745239183)) (node (lf 131404458762415) (lf 123158724870216) (lf 131404458762415) (lf 131404458762415)) (node (lf 7718232147) (lf 936838891842076684) (lf 7718232147) (lf 7718232147)) (lf 1007731)) (node (node (lf 10268893319) (lf 6641611576436974796824) (lf 10268893319) (lf 10268893319)) (node (lf 93694038668630720082395158) (lf 1130512368053829652) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 828752495148040224) (lf 2056415) (lf 2056415)) (lf 3211559)) (node (node (lf 1400995) (lf 8265042157312772997160) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 138005085290612) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 6789149506826970382372) (lf 7852564517) (lf 7852564517)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8264952087519248678956) (lf 1368103) (lf 1368103)) (node (lf 1548461) (lf 1130538759554515012) (lf 1548461) (lf 1548461)) (node (lf 16040927463) (lf 140751448342564) (lf 16040927463) (lf 16040927463))) (node (node (lf 79791760605869320014209028) (lf 819754099167117364) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 100067638165556) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 8707601867903835865096) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724904574675183108148) (lf 1044949475913433156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697043081) (lf 8264925050528321617936) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446912544936) (lf 1130480481410842632) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1761367) (lf 9076861011850404134926) (lf 1761367) (lf 1761367)) (lf 17248821441)) (node (node (lf 31338296188937) (lf 8264961083723387158552) (lf 31338296188937) (lf 31338296188937)) (node (lf 1515577) (lf 138001863180320) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 13960085536) (lf 17114587351) (lf 17114587351)) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707362447522) (lf 8265096202707324796972) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114325167) (lf 17181573147) (lf 17114325167) (lf 17114325167)) (node (lf 13282128667113555558440) (lf 1062963872409681958) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793767399556) (lf 963877535526600768) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 139650057355316) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035209) (lf 7305739390291907379208) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114783959) (lf 1108013065641574504) (lf 17114783959) (lf 17114783959))) (node (node (lf 1220629) (lf 1008885487811264528) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 1130538755527983112) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116066455) (lf 936856484565254164) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 12416393353) (lf 774711499985092648) (lf 12416393353) (lf 12416393353)) (node (lf 101717107974297) (lf 1130512369127571492) (lf 101717107974297) (lf 101717107974297)) (node (lf 843877) (lf 1107993268392067104) (lf 843877) (lf 843877)) (lf 3260743))) (node (node (node (lf 1006706695) (lf 878307490654584856) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 7822239238048180518958) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1153027620231151792) (lf 140754334629998) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906717868) (lf 1044943977013116998) (lf 15906717868) (lf 15906717868))) (node (node (lf 95117487743115) (lf 1597516) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 139650191573046) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262754990112838) (lf 8781713103371979554824) (lf 1504262754990112838) (lf 1504262754990112838)) (lf 17248985321)) (node (node (lf 14295670933) (lf 756688305382555672) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 138000521609230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1007709) (lf 1107982275423682582) (lf 1007709) (lf 1007709)) (lf 3162391)) (node (node (lf 14899724430) (lf 7896026211044618059816) (lf 14899724430) (lf 14899724430)) (node (lf 12416524441) (lf 1130533259983028262) (lf 12416524441) (lf 12416524441)) (node (lf 1925283) (lf 1108013059601661984) (lf 1925283) (lf 1925283)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 11275624488) (lf 13355835527) (lf 13355835527)) (node (lf 128105521225897) (lf 954858784151928878) (lf 128105521225897) (lf 128105521225897)) (node (lf 8412670170696942895236) (lf 747672307484590088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139654017663150) (lf 8560172056890246201400) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1187857) (lf 684626313297985552) (lf 1187857) (lf 1187857)) (node (lf 131403384938639) (lf 14362001484) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1062963870664851468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2089087)) (node (node (lf 12282159251) (lf 7895990173451506008088) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957927) (lf 1130534358286712852) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1062939679260966944) (lf 1810525) (lf 1810525)) (lf 3457321)) (node (node (lf 88253503491431971867082756) (lf 11274911784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564851) (lf 1130512370469748792) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 1153012775078117412) (lf 15638241477) (lf 15638241477)) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 125905692598437) (lf 9371909852132142661672) (lf 125905692598437) (lf 125905692598437)) (node (lf 2056363) (lf 1130537659237564472) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 936849888569131044) (lf 16443547813) (lf 16443547813))) (node (node (lf 13745036271623) (lf 864785697394393132) (lf 13745036271623) (lf 13745036271623)) (node (lf 8560081976655523119240) (lf 8265096203806836424750) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127007083520135) (lf 114358336356360) (lf 127007083520135) (lf 127007083520135)) (node (lf 24696963176) (lf 1062963873617641528) (lf 24696963176) (lf 24696963176))) (node (node (lf 10035172900632860393480) (lf 6715371526736136437776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 97318524526761) (lf 123159530176596) (lf 97318524526761) (lf 97318524526761)) (node (lf 64327135043605) (lf 96766552965134) (lf 64327135043605) (lf 64327135043605)) (lf 115457101795695841518534718)) (node (node (lf 7896026202252887867526) (lf 7084360455804573614104) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 138002669158422) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843421) (lf 96768163627040) (lf 1843421) (lf 1843421)) (lf 3408175))) (node (node (node (lf 1597579) (lf 3252619) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 8264961094718503436332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228309039) (lf 1130534361642156102) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 1153052357497307172) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 1008905283517022260) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124849165) (lf 105565196386356) (lf 33538124849165) (lf 33538124849165)) (node (lf 128107132035271) (lf 8707610875103090622472) (lf 128107132035271) (lf 128107132035271)) (node (lf 2023543) (lf 9076861041537218084932) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248256136) (lf 98965710602256) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1466419) (lf 1130493675550572552) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672326) (lf 114359141662740) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3219847)) (node (node (lf 10330428900450345598984) (lf 109961363914776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 138004279394336) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457348640) (lf 17181311008) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 9371954890327439704108) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806208975238779568160) (lf 1130538761970434152) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1049465172316979368) (lf 1153052357631524902) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11476770955) (lf 1144019869408149568) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884133) (lf 109963377180726) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 1153022668803866632) (lf 15772246155) (lf 15772246155)) (node (lf 140204310192311) (lf 1108016364176457838) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10268876947) (lf 9371900831738748370960) (lf 10268876947) (lf 10268876947)) (node (lf 99517816152213) (lf 1130494775330652172) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761481) (lf 747680004065984534) (lf 1761481) (lf 1761481)) (lf 3195149)) (node (node (lf 14832607381) (lf 8264925063722461151272) (lf 14832607381) (lf 14832607381)) (node (lf 12416639145) (lf 1130533259848810532) (lf 12416639145) (lf 12416639145)) (node (lf 1892581) (lf 1071965570347876384) (lf 1892581) (lf 1892581)) (lf 3539277))) (node (node (node (lf 2617368583) (lf 13087473688) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222823) (lf 7379562416274619760686) (lf 101716705222823) (lf 101716705222823)) (node (lf 1614019) (lf 666607513789169672) (lf 1614019) (lf 1614019)) (node (lf 1040495) (lf 129756332163180) (lf 1040495) (lf 1040495))) (node (node (lf 11610988677) (lf 1144031966183538774) (lf 11610988677) (lf 11610988677)) (node (lf 11142328850567594819598) (lf 8265105220901695832128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097864) (lf 747674506507845644) (lf 15034097864) (lf 15034097864)) (lf 2105577)) (node (node (lf 10256632912558071889926) (lf 6641602569237720039448) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 1130531059349127182) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 936857584211116054) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841)) (node (node (lf 53330676293649) (lf 864783492532666408) (lf 53330676293649) (lf 53330676293649)) (node (lf 516139) (lf 138001058758712) (lf 516139) (lf 516139)) (node (lf 7315726437) (lf 140753326932000) (lf 7315726437) (lf 7315726437)) (lf 3440987)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 6715398563727063498796) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575917) (lf 891820486613844036) (lf 4362575917) (lf 4362575917)) (node (lf 7986815079) (lf 936856485638996004) (lf 7986815079) (lf 7986815079))) (node (node (lf 40133852274697) (lf 11544059948) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 9371909855430677545006) (lf 1400875) (lf 1400875)) (node (lf 1035937878814244998) (lf 1107960283042938888) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577880275) (lf 8707908139066776682552) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 8264898028930557345808) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524493969) (lf 139653010145376) (lf 97318524493969) (lf 97318524493969)) (node (lf 117112149942421) (lf 1071934784021987342) (lf 117112149942421) (lf 117112149942421)) (lf 9445881521099734106334)) (node (node (lf 31337759301653) (lf 7896017195049270280216) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968320663) (lf 140754333909014) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 1044926379994693664) (lf 794719) (lf 794719)) (lf 3391797))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 105564659515436) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953575599) (lf 138004280246376) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 1107982276497424422) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 900827140072210486) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856059404) (lf 1008905279020564532) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 891809492369981448) (lf 128106595147913) (lf 128106595147913)) (node (lf 13798732086116386390070) (lf 140751448621126) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 82814444134824463330082835) (lf 8264961079325340647440) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308936883) (lf 1130511267736879112) (lf 16308936883) (lf 16308936883)) (node (lf 14430134471) (lf 936838892378947604) (lf 14430134471) (lf 14430134471)) (lf 3318163)) (node (node (lf 10268893333) (lf 116558433779736) (lf 10268893333) (lf 10268893333)) (node (lf 31339638497305) (lf 138005084799008) (lf 31339638497305) (lf 31339638497305)) (node (lf 193520556802080) (lf 1062950674377408544) (lf 193520556802080) (lf 193520556802080)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 10939924496) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 7896017207143898185774) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691389105) (lf 1108015258624950299) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040943819) (lf 1071957878195994680) (lf 16040943819) (lf 16040943819))) (node (node (lf 909820592747806859) (lf 1008916278633300040) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8707655931444491223180) (lf 1144014369366573110) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1153030365385375752) (lf 59928551661581) (lf 59928551661581)) (node (lf 2023669) (lf 1153051262549065832) (lf 2023669) (lf 2023669))) (node (node (lf 10268876933) (lf 139647641436176) (lf 10268876933) (lf 10268876933)) (node (lf 101716973625493) (lf 1130512367516958732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1745049) (lf 114359275880470) (lf 1745049) (lf 1745049)) (lf 3457297)) (node (node (lf 14765490316) (lf 7379508369780556333096) (lf 14765490316) (lf 14765490316)) (node (lf 12953526453) (lf 140754334023716) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 129756331606048) (lf 1876131) (lf 1876131)) (lf 3457359))) (node (node (node (lf 4765048839) (lf 900812289282998307) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222821) (lf 8265006131814288850990) (lf 101716705222821) (lf 101716705222821)) (node (lf 1613893) (lf 675614713043927048) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 1108015262517346412) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239495) (lf 15033983072) (lf 3154239495) (lf 3154239495)) (node (lf 97318524477583) (lf 9371954901322555981888) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159329702032) (lf 1062926485121400844) (lf 123159329702032) (lf 123159329702032)) (lf 1153056760913526968)) (node (node (lf 10256777044238822162438) (lf 8264916047727113371672) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424767508503) (lf 138000521658388) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 1153051257046138902) (lf 2056413) (lf 2056413)) (lf 3260709)) (node (node (lf 319523) (lf 900812289551695912) (lf 319523) (lf 319523)) (node (lf 352283) (lf 138004279984232) (lf 352283) (lf 352283)) (node (lf 7315693637) (lf 140753863868448) (lf 7315693637) (lf 7315693637)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3424627) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 9371729710346070769708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581245) (lf 1130533261996294212) (lf 1581245) (lf 1581245)) (node (lf 7986798663) (lf 1071971071530221604) (lf 7986798663) (lf 7986798663))) (node (node (lf 79791760605864921497911300) (lf 864786796906020910) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468587) (lf 7084369478396991160372) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 6789140484234552836104) (lf 57729259987013) (lf 57729259987013)) (node (lf 64329148440629) (lf 1153052358839484472) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 114908697059465) (lf 94567664025616) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 16846028827) (lf 106114751766673) (lf 106114751766673)) (node (lf 16443416725) (lf 140749300678670) (lf 16443416725) (lf 16443416725)) (lf 9408965512754617893054)) (node (node (lf 18143619751945) (lf 7084369463003828371480) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076626847213796245654) (lf 11812167712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1040479) (lf 101166881374240) (lf 1040479) (lf 1040479)) (lf 3178809))) (node (node (node (lf 4630585349) (lf 3359103) (lf 4630585349) (lf 4630585349)) (node (lf 100617059360903) (lf 963864884029259820) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564855) (lf 138004682899566) (lf 1564855) (lf 1564855)) (node (lf 7047274537) (lf 8707691956389057855526) (lf 7047274537) (lf 7047274537))) (node (node (lf 7379454313395251101828) (lf 105564055633984) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304007577771) (lf 9371909858729212428340) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495625) (lf 1071953477465128968) (lf 13490495625) (lf 13490495625)) (node (lf 17114783987) (lf 1062977069367787624) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013723795) (lf 105562780467216) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1130533257969762312) (lf 1482805) (lf 1482805)) (node (lf 16577650887) (lf 7231952420594004721684) (lf 16577650887) (lf 16577650887)) (lf 3547567)) (node (node (lf 101715094446217) (lf 9371954879332323426328) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710483300376) (lf 138000521789476) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 17248821469) (lf 891820483057057824) (lf 17248821469) (lf 17248821469)) (lf 3293509))) (node (node (node (lf 13221798021) (lf 810737553325326360) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7084369475098456277038) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197695665) (lf 1130537662861443182) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906717924) (lf 891820490170613828) (lf 15906717924) (lf 15906717924))) (node (node (lf 9887652990688889487364) (lf 123156241842252) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 9371909859828724056118) (lf 1433647) (lf 1433647)) (node (lf 7449698375) (lf 140751448113160) (lf 7449698375) (lf 7449698375)) (node (lf 17249001657) (lf 1153056760375722092) (lf 17249001657) (lf 17249001657))) (node (node (lf 117110136316053) (lf 6715371531134182948888) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 1130484879860072462) (lf 134702859460773) (lf 134702859460773)) (node (lf 1008923978503880856) (lf 792724803948953622) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3195157)) (node (node (lf 12751913102) (lf 9371756729744811786280) (lf 12751913102) (lf 12751913102)) (node (lf 106115288604825) (lf 1130512369261789222) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892515) (lf 17181573152) (lf 1892515) (lf 1892515)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 92369916100648) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160357) (lf 7822320302841473335342) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276696404162) (lf 936831194992132104) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139654017663206) (lf 140753998577782) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11745222795) (lf 6346364587667236257808) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221903) (lf 139651399532616) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 828759097855115276) (lf 14430150867) (lf 14430150867)) (lf 2089211)) (node (node (lf 12282175639) (lf 6715398552731947221016) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 138002669142036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056403) (lf 891802890870751264) (lf 2056403) (lf 2056403)) (lf 3260711)) (node (node (lf 1466531) (lf 109962437656616) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 138005219508342) (lf 1548467) (lf 1548467)) (node (lf 6778560549) (lf 936839992964333604) (lf 6778560549) (lf 6778560549)) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 98967589650476) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564735) (lf 140754334285892) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 8707908128071660404772) (lf 16577798375) (lf 16577798375))) (node (node (lf 92918464454791) (lf 864790095440904244) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772016811) (lf 9371765743541136310324) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614661) (lf 1153011673687425032) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443662517) (lf 1062963874422947908) (lf 16443662517) (lf 16443662517))) (node (node (lf 114910844559501) (lf 95667175669776) (lf 114910844559501) (lf 114910844559501)) (node (lf 797232803100295312) (lf 1130481580922486792) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 65426781003847) (lf 675621310113693716) (lf 65426781003847) (lf 65426781003847)) (lf 141304291655872)) (node (node (lf 84626873552489231146975240) (lf 100065759117336) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558581) (lf 138001997414432) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 127555160834080) (lf 1827031) (lf 1827031)) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 116559775957036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 2089151) (lf 17181925584) (lf 2089151) (lf 2089151)) (node (lf 15638257865) (lf 8707908129171172032550) (lf 15638257865) (lf 15638257865))) (node (node (lf 1138699) (lf 1008911880586788928) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 864791189114060854) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012041) (lf 936849886690082824) (lf 15638012041) (lf 15638012041)) (node (lf 17114783927) (lf 1071986467645800556) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801155093) (lf 9664299024) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 140754333794312) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 936857584076898324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 828746454143238280) (lf 7822194198753371848744) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639157) (lf 114360215437339) (lf 12416639157) (lf 12416639157)) (node (lf 942181) (lf 140750642249760) (lf 942181) (lf 942181)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 900827138058944536) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824421) (lf 7896026214343152943150) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231119024) (lf 1130538762775740532) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307833233580) (lf 1098987172541661254) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11610988683) (lf 139651063988300) (lf 11610988683) (lf 11610988683)) (node (lf 11142112669538808283150) (lf 109964048269376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1504253957554880526) (lf 9076861008551869251592) (lf 1504253957554880526) (lf 1504253957554880526)) (lf 2105589)) (node (node (lf 7822230218758660702340) (lf 7895963151853741735960) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 1130504671069667342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 140749300744214) (lf 761883) (lf 761883)) (lf 3211543)) (node (node (lf 122058542596238) (lf 8264961092519480180776) (lf 122058542596238) (lf 122058542596238)) (node (lf 7084382990303170461848) (lf 1130534359494672422) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1990851) (lf 140753058463776) (lf 1990851) (lf 1990851)) (lf 3473751))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289417) (lf 1008901980485681198) (lf 128104984289417) (lf 128104984289417)) (node (lf 1026937276495052932) (lf 96766150311944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139654017630382) (lf 1153029269094957112) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9346855575561) (lf 8264825971336519286800) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 15033172044) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 9076861010750892507148) (lf 1744981) (lf 1744981)) (lf 14093884496544902529118)) (node (node (lf 14429642899) (lf 8264925054926368129048) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957911) (lf 1130537656821645332) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 1071946878649925664) (lf 6510321749) (lf 6510321749)) (lf 3375405)) (node (node (lf 88255274378863047984037892) (lf 8265096200508301541416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564843) (lf 138002669436984) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 828759099465728036) (lf 15638241445) (lf 15638241445)) (lf 3162467))))) (node (node (node (node (node (lf 286727) (lf 3260777) (lf 286727) (lf 286727)) (node (lf 99517145063557) (lf 123156577386536) (lf 99517145063557) (lf 99517145063557)) (node (lf 1126004373065187498) (lf 1130538758749208632) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15369543845) (lf 8560118002699601379364) (lf 15369543845) (lf 15369543845))) (node (node (lf 22541129293831) (lf 900827139401121836) (lf 22541129293831) (lf 22541129293831)) (node (lf 8560118005452542083208) (lf 116559910174766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 127008023044231) (lf 1044909887320227848) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986913395) (lf 1071971072872398904) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971784716) (lf 7379454313390888255504) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 106114751783085) (lf 139652204838996) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200348022960848916) (lf 891790796242812942) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 141304358953199)) (node (node (lf 1253401) (lf 7379508360984463310872) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1130531059885998102) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810645) (lf 828753594659684384) (lf 1810645) (lf 1810645)) (lf 3440943))) (node (node (node (lf 1335443) (lf 3277175) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523341879) (lf 1130537660177088582) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 828759099599945766) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 12080930868) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 9371810779537410097204) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 1153012773199069192) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826975260759) (lf 1044949476047650886) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 936845489248239752) (lf 9371756716550672252944) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691421747) (lf 1130494775062216712) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 1062930883167911956) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3260675)) (node (node (lf 10330428900450345582600) (lf 954846689524023320) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772715033) (lf 138004547862560) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585320401457348640) (lf 891813885987192864) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 900827137522073616) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702560) (lf 140754334580840) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 7449976939) (lf 891813893100847160) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 1144021520621748288) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 9371846809433940754486) (lf 130303739076749) (lf 130303739076749)) (node (lf 128656485138570) (lf 936856483759947784) (lf 128656485138570) (lf 128656485138570)) (node (lf 9372058511608756486326) (lf 140753461969006) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516071190675) (lf 117657408552976) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 138000521592844) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761433) (lf 96767089836054) (lf 1761433) (lf 1761433)) (lf 3244301)) (node (node (lf 12617678988) (lf 9371729708147047514152) (lf 12617678988) (lf 12617678988)) (node (lf 12416639129) (lf 1130534359360454692) (lf 12416639129) (lf 12416639129)) (node (lf 1925349) (lf 1107994367903711264) (lf 1925349) (lf 1925349)) (lf 3359055))) (node (node (node (lf 4764852231) (lf 774711505823563816) (lf 4764852231) (lf 4764852231)) (node (lf 97318121824393) (lf 864786791067549742) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630403) (lf 792714907404632072) (lf 1630403) (lf 1630403)) (node (lf 8523735087) (lf 130855843790958) (lf 8523735087) (lf 8523735087))) (node (node (lf 774698310208405636) (lf 15033172003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318524510375) (lf 117660629778496) (lf 97318524510375) (lf 97318524510375)) (node (lf 123159329702032) (lf 96766418747404) (lf 123159329702032) (lf 123159329702032)) (lf 17248886969)) (node (node (lf 10256777027746147745798) (lf 6715389545532692463640) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772796967) (lf 140754333843470) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 1044949472826425366) (lf 1827037) (lf 1827037)) (lf 3244321)) (node (node (lf 1297071879269580816) (lf 7822284270745919422504) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 516123) (lf 138001864065092) (lf 516123) (lf 516123)) (node (lf 7852597349) (lf 1108016358136594464) (lf 7852597349) (lf 7852597349)) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 7822203208151649861676) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 1130512371275055172) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 936857585150640164) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926082057) (lf 13087637548) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485291) (lf 123156980039726) (lf 3154485291) (lf 3154485291)) (node (lf 8486466154191170060422) (lf 140746615422984) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577880243) (lf 1153049060304551992) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015053) (lf 92368640737296) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783057) (lf 137997836312584) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804037) (lf 1107963581577822222) (lf 14832804037) (lf 14832804037)) (lf 9445881521099734106302)) (node (node (lf 18143619768329) (lf 8264952076524132401176) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 137999715434528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 1071947978161569824) (lf 8523620447) (lf 8523620447)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 100616656707719) (lf 900814488574951468) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581247) (lf 138004548681836) (lf 1581247) (lf 1581247)) (node (lf 9076870068535266164902) (lf 140749300875302) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110512261243017) (lf 1008906383028650038) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532865973856010252) (lf 12080218164) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027399365) (lf 114361021562888) (lf 14027399365) (lf 14027399365)) (node (lf 13798732086116386258998) (lf 1153049061244076102) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1130512367248523272) (lf 12282388627) (lf 12282388627)) (node (lf 14430134423) (lf 6789149498030877360148) (lf 14430134423) (lf 14430134423)) (lf 3449251)) (node (node (lf 101715094462601) (lf 8265105198911463276568) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953443865) (lf 138005219033120) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101321425) (lf 1098979471933243424) (lf 15101321425) (lf 15101321425)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 13087408144) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 8264952088618760306734) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197744817) (lf 1108015258960576620) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040943787) (lf 1098979475960266808) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 13423370312) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 116560447045686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124496039062568972) (lf 1044949471886901256) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577896633) (lf 1153052362060709992) (lf 16577896633) (lf 16577896633))) (node (node (lf 12147957909) (lf 6346436649659320827928) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025317) (lf 138002669076492) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843401) (lf 1071939182068498454) (lf 1843401) (lf 1843401)) (lf 3490065)) (node (node (lf 120958896734348) (lf 810740297004122152) (lf 120958896734348) (lf 120958896734348)) (node (lf 101716973658265) (lf 138000521805862) (lf 101716973658265) (lf 101716973658265)) (node (lf 1925351) (lf 130855843250208) (lf 1925351) (lf 1925351)) (lf 3539279))) (node (node (node (lf 9597689991) (lf 900812295390167080) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 105564793733166) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734412161093) (lf 6124994647185017716744) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523735087) (lf 140753327489132) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731956875) (lf 17046986878) (lf 9731956875) (lf 9731956875)) (node (lf 131403519221927) (lf 139650862661696) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159329702032) (lf 1098955282677235724) (lf 123159329702032) (lf 123159329702032)) (lf 2056315)) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 65424633258023) (lf 1130504671472320532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 747687700647411744) (lf 1827027) (lf 1827027)) (lf 3309861)) (node (node (lf 1351843) (lf 7822320299542938452008) (lf 1351843) (lf 1351843)) (node (lf 1007659) (lf 138004548419692) (lf 1007659) (lf 1007659)) (node (lf 7315693605) (lf 140753998102560) (lf 7315693605) (lf 7315693605)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 7084360466799689891884) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685058221) (lf 1130534361507938372) (lf 12685058221) (lf 12685058221)) (node (lf 7986798631) (lf 1098992669294493732) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869319544422404) (lf 11678277678) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 819754093328646196) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 936838891573641224) (lf 40136939708425) (lf 40136939708425)) (node (lf 1675403390463279188) (lf 936857587298123844) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 114910844559503) (lf 9371720687753653223440) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751733905) (lf 138005084799003) (lf 106114751733905) (lf 106114751733905)) (node (lf 134704470204565) (lf 1062963870799069198) (lf 134704470204565) (lf 134704470204565)) (lf 17249067233)) (node (node (lf 31338296188949) (lf 7379517368183718068248) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651826838) (lf 16845766688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 107763951239200) (lf 17114603743) (lf 17114603743)) (lf 3211577))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 1008900880974053420) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325175) (lf 138005085552756) (lf 17114325175) (lf 17114325175)) (node (lf 7047258185) (lf 1153022670817132582) (lf 7047258185) (lf 7047258185))) (node (node (lf 7379454317793297612932) (lf 107215269232704) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 123157382692916) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638077641) (lf 140749300629512) (lf 15638077641) (lf 15638077641)) (node (lf 16577880247) (lf 1071984268622545000) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 109960827043856) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 1130534357481406472) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430036119) (lf 936849887495389204) (lf 14430036119) (lf 14430036119)) (lf 3178761)) (node (node (lf 10268876937) (lf 139648178307096) (lf 10268876937) (lf 10268876937)) (node (lf 106115288719541) (lf 1130504672546062372) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821457) (lf 114362363183136) (lf 17248821457) (lf 17248821457)) (lf 3162439))) (node (node (node (lf 7231862348606289805445) (lf 819744752580083736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728185999369) (lf 7379517380278345973806) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305118384) (lf 1130538762373087342) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307833233580) (lf 1044942877501489220) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 81000834017446539126980612) (lf 123158389325900) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 123157516910646) (lf 25841409253391) (lf 25841409253391)) (node (lf 7449862215) (lf 8707908112678497615880) (lf 7449862215) (lf 7449862215)) (node (lf 2023657) (lf 1153055660998295662) (lf 2023657) (lf 2023657))) (node (node (lf 12147925125) (lf 7084306412609045069848) (lf 12147925125) (lf 12147925125)) (node (lf 134702322458773) (lf 137998239006734) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 828759098526203926) (lf 778333) (lf 778333)) (lf 3277077)) (node (node (lf 14899396750) (lf 7084369471799921393704) (lf 14899396750) (lf 14899396750)) (node (lf 12953526441) (lf 138002669289510) (lf 12953526441) (lf 12953526441)) (node (lf 1990891) (lf 1062977062656868384) (lf 1990891) (lf 1990891)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 107213658619944) (lf 10134610055) (lf 10134610055)) (node (lf 128104447385737) (lf 109962840309806) (lf 128104447385737) (lf 128104447385737)) (node (lf 954873085387358340) (lf 8781325793804024987656) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1144045712696983726) (lf 7305793459875714990136) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 6641512492847125954576) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 14227767372) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 114361021595660) (lf 14295916691) (lf 14295916691)) (lf 2056435)) (node (node (lf 14429659287) (lf 7084333434206809341976) (lf 14429659287) (lf 14429659287)) (node (lf 93696104703966975552176150) (lf 1130531059751780372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 114360215437344) (lf 2056395) (lf 2056395)) (lf 3309863)) (node (node (lf 1351717) (lf 9371846801737359360040) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 17181925552) (lf 1548459) (lf 1548459)) (node (lf 15906709733) (lf 8560036937906308562980) (lf 15906709733) (lf 15906709733)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 9371756731943835041836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4362592311) (lf 138002669551686) (lf 4362592311) (lf 4362592311)) (node (lf 15638257863) (lf 1153049058962374692) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001325703) (lf 900827139937992756) (lf 92919001325703) (lf 92919001325703)) (node (lf 8633859947400709554314) (lf 864790089602433076) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512069) (lf 792724803009429512) (lf 13490512069) (lf 13490512069)) (node (lf 16443547829) (lf 1071971073677705284) (lf 16443547829) (lf 16443547829))) (node (node (lf 114910844559497) (lf 9371729694952907980816) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544912) (lf 1130484879457419272) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 6789077440436839301140) (lf 47834326425623) (lf 47834326425623)) (lf 3162371)) (node (node (lf 10330320810210796666888) (lf 8265006119719660945432) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772813353) (lf 13958905883) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089183) (lf 129754184122400) (lf 2089183) (lf 2089183)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 117659287601196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1581121) (lf 1130533264412213352) (lf 1581121) (lf 1581121)) (node (lf 15638257833) (lf 8781713119864653971494) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 1008913531800387648) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 8265006136212335362102) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560226109437932765320) (lf 8560117987306438590472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781943) (lf 1099008065410072684) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 1143993478645645328) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93089501971846011145191444) (lf 1130481581190922252) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101255893) (lf 1044949472692207636) (lf 15101255893) (lf 15101255893)) (lf 3293449)) (node (node (lf 221203) (lf 94569274638376) (lf 221203) (lf 221203)) (node (lf 106115288719529) (lf 114360216150052) (lf 106115288719529) (lf 106115288719529)) (node (lf 827459) (lf 114362497417248) (lf 827459) (lf 827459)) (lf 3342663))) (node (node (node (lf 2617319431) (lf 89620398833688) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 8264961095818015064110) (lf 101716168335525) (lf 101716168335525)) (node (lf 1153027620096901296) (lf 140754334679156) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15906668716) (lf 1107994371796418630) (lf 15906668716) (lf 15906668716))) (node (node (lf 9731940485) (lf 1008922875703066708) (lf 9731940485) (lf 9731940485)) (node (lf 11142328850567594852390) (lf 954868679756578880) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262754990112782) (lf 1153051256106614792) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 17248985273)) (node (node (lf 1237015) (lf 8264898033328603856920) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 1130511268139532302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 936849887629606934) (lf 778315) (lf 778315)) (lf 3277079)) (node (node (lf 35736342700049) (lf 100066832859176) (lf 35736342700049) (lf 35736342700049)) (node (lf 516157) (lf 1130537658029604902) (lf 516157) (lf 516157)) (node (lf 1990819) (lf 1071986461069115424) (lf 1990819) (lf 1990819)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 1144021519011135528) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 11677564974) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 828737101985218568) (lf 1630279) (lf 1630279)) (node (lf 1144045712696983726) (lf 936857586492817464) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 18143082831885) (lf 83572547584016) (lf 18143082831885) (lf 18143082831885)) (node (lf 8781505959783715651750) (lf 17046683724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135158341) (lf 675618011578810382) (lf 64327135158341) (lf 64327135158341)) (lf 14093884496544902529086)) (node (node (lf 12282159239) (lf 95667712540696) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091751) (lf 1130538756333289492) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321741) (lf 1098968476816801824) (lf 6510321741) (lf 6510321741)) (lf 3391789)) (node (node (lf 88255274414891845003001860) (lf 116559507521576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2056383) (lf 1130531062167699512) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 114361021792292) (lf 15906676933) (lf 15906676933)) (lf 3195235))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 548871) (lf 548871)) (node (lf 125906229469349) (lf 9371954888128416448552) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548349) (lf 140754334187576) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 8707691955289546227748) (lf 1892455) (lf 1892455))) (node (node (lf 40133315338247) (lf 1008900885470511148) (lf 40133315338247) (lf 40133315338247)) (node (lf 8560118009301034123400) (lf 9371900848231422787630) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1035945575462789314) (lf 1062924286098145288) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 111830139851395719213236274) (lf 1098992670636671032) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224996691971784712) (lf 756683907336044560) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 97318524526737) (lf 123159664394326) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308438262509879316) (lf 114358739009550) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141304358887647)) (node (node (lf 18143619768341) (lf 810731500911099928) (lf 18143619768341) (lf 18143619768341)) (node (lf 135801968418967) (lf 1130534358420930582) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 891803990382395424) (lf 1826911) (lf 1826911)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3309943) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 9371765739143089799212) (lf 100617059377319) (lf 100617059377319)) (node (lf 8523341871) (lf 1130538759688732742) (lf 8523341871) (lf 8523341871)) (node (lf 16577781959) (lf 1044931881714122790) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111941) (lf 864791194952532022) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068316684945203691532) (lf 109963242962996) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638012103) (lf 828759097586679816) (lf 15638012103) (lf 15638012103)) (node (lf 69826975031351) (lf 1062963874557165638) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1204243) (lf 7084369458605781860368) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 138000521560072) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1098959680723746836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3285391)) (node (node (lf 84122774184073) (lf 10201169944) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 130849265942555) (lf 35737953542185) (lf 35737953542185)) (node (lf 1585320401457348640) (lf 114361557778464) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 107212048007184) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 7379508373079091216430) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669792) (lf 1130534364192292972) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040960235) (lf 1044936280431722552) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 109964249628744) (lf 11476787339) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 1008906378532192310) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551710789) (lf 1153029265873731592) (lf 59928551710789) (lf 59928551710789)) (node (lf 17249001717) (lf 8781713156148537688168) (lf 17249001717) (lf 17249001717))) (node (node (lf 12147925139) (lf 123154966773776) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 1130504670935449612) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843413) (lf 828744798566613014) (lf 1843413) (lf 1843413)) (lf 3375377)) (node (node (lf 14765162636) (lf 6715425583125804515368) (lf 14765162636) (lf 14765162636)) (node (lf 106115288703145) (lf 1130537657895387172) (lf 106115288703145) (lf 106115288703145)) (node (lf 1990885) (lf 140750776483872) (lf 1990885) (lf 1990885)) (lf 3408207))) (node (node (node (lf 2617434119) (lf 810740302842593320) (lf 2617434119) (lf 2617434119)) (node (lf 128104984289447) (lf 7822284274044454305838) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663171) (lf 6789068426640514777096) (lf 1663171) (lf 1663171)) (node (lf 909359) (lf 17181573296) (lf 909359) (lf 909359))) (node (node (lf 1171471) (lf 15033720928) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 9371909865326282195008) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027391120) (lf 828739301008474124) (lf 14027391120) (lf 14027391120)) (lf 2105529)) (node (node (lf 84023517546404981246148614) (lf 7084324427007554584600) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 1130493676355878932) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 1071971070590697494) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 1297089471455625232) (lf 8265006128515753967656) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1007679) (lf 138001998282822) (lf 1007679) (lf 1007679)) (node (lf 7047258181) (lf 140753461166112) (lf 7047258181) (lf 7047258181)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 6641602578041397330052) (lf 7895990184446622285868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559221) (lf 138002669535300) (lf 12953559221) (lf 12953559221)) (node (lf 7047274535) (lf 1044949473765949476) (lf 7047274535) (lf 7047274535))) (node (node (lf 79790579942186610048679940) (lf 1144008874291871788) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154468875) (lf 9371954891426951331886) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 6125057697579801018376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224480056519836713138) (lf 9076861034940148318264) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059469) (lf 9371702673355143708688) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766697) (lf 137998641618964) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443416773) (lf 936838891976294414) (lf 16443416773) (lf 16443416773)) (lf 9445881521099733975230)) (node (node (lf 31338296188951) (lf 98966247473176) (lf 31338296188951) (lf 31338296188951)) (node (lf 9076653869361651925158) (lf 137999849668640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 1107976775717404704) (lf 778327) (lf 778327)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 127005875314855) (lf 109962706092076) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114341567) (lf 130855843250203) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 936849888703348774) (lf 1908841) (lf 1908841))) (node (node (lf 6198790635083801870468) (lf 12215148598) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292645) (lf 1144013269854945332) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1044931879700856840) (lf 114912455598217) (lf 114912455598217)) (node (lf 13798700558169410289718) (lf 9076861042636729712710) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12013707411) (lf 9371765723749927010320) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 138002669043720) (lf 16308953267) (lf 16308953267)) (node (lf 14967038151) (lf 828759098391986196) (lf 14967038151) (lf 14967038151)) (lf 3482023)) (node (node (lf 10268893321) (lf 117657945423896) (lf 10268893321) (lf 10268893321)) (node (lf 11511025036863824265240) (lf 17181925408) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 17248821471) (lf 1107986671322202144) (lf 17248821471) (lf 17248821471)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 756694357796782104) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 98967723868206) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 1130538762238869612) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 1107986675215024184) (lf 1941613) (lf 1941613))) (node (node (lf 42332338626571) (lf 1144024269602144328) (lf 42332338626571) (lf 42332338626571)) (node (lf 8707709974640019669132) (lf 9371900852629469298742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 1062963870396416008) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17249001705) (lf 9076870070726705397868) (lf 17249001705) (lf 17249001705))) (node (node (lf 14295441557) (lf 6420223625954293252120) (lf 14295441557) (lf 14295441557)) (node (lf 134702591025301) (lf 1130531059214909452) (lf 134702591025301) (lf 134702591025301)) (node (lf 1843353) (lf 1107967979624333334) (lf 1843353) (lf 1843353)) (lf 3522833)) (node (node (lf 12819030159) (lf 8264952085320225423400) (lf 12819030159) (lf 12819030159)) (node (lf 12416622761) (lf 1130504672680280102) (lf 12416622761) (lf 12416622761)) (node (lf 1990887) (lf 134154378182688) (lf 1990887) (lf 1990887)) (lf 3391829))) (node (node (node (lf 10134560903) (lf 900812289283219496) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289445) (lf 9371810776238875213870) (lf 128104984289445) (lf 128104984289445)) (node (lf 97926681079912863791333380) (lf 792716006916276232) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203773485231) (lf 140753461706862) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731956871) (lf 17047249022) (lf 9731956871) (lf 9731956871)) (node (lf 105015240155279) (lf 13422395464) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 1107962482066194444) (lf 5839167571) (lf 5839167571)) (lf 1040507)) (node (node (lf 118207768879251) (lf 9371720692151699734552) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 1130511268542185492) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 96768029392928) (lf 1827019) (lf 1827019)) (lf 3162407)) (node (node (lf 1368227) (lf 7896107275837910876200) (lf 1368227) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 138004682637422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564549) (lf 792724804888477732) (lf 7852564549) (lf 7852564549)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3195253) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 810742496027377708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548469) (lf 1130537660042870852) (lf 1548469) (lf 1548469)) (node (lf 6912794663) (lf 1107999868549251108) (lf 6912794663) (lf 6912794663))) (node (node (lf 79791760605869320014209030) (lf 1144021519413788718) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 8264961099116549947444) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 8560027915313891016712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1675403390463279156) (lf 1153030369411907652) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 97316510998665) (lf 783705505100316688) (lf 97316510998665) (lf 97316510998665)) (node (lf 7084346957107568115856) (lf 138005219033115) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9003002017000365523092) (lf 1153049057485979662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249067201)) (node (node (lf 31337759285257) (lf 819738700165857304) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 138001057775648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 108863462883360) (lf 1843423) (lf 1843423)) (lf 3277113))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 6715398561535624495238) (lf 11543347244) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1564847) (lf 138005219770486) (lf 1564847) (lf 1564847)) (node (lf 7047028777) (lf 936857585284857894) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793767399558) (lf 954870336271843392) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915728511141) (lf 9371954894725486215220) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399305) (lf 7231952413996934955016) (lf 14027399305) (lf 14027399305)) (node (lf 17114783975) (lf 1099005866386817128) (lf 17114783975) (lf 17114783975))) (node (node (lf 945853788350218387) (lf 954842291477512208) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 64325255864357) (lf 1130537656016338952) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650839) (lf 8707691946493453205524) (lf 16577650839) (lf 16577650839)) (lf 3211529)) (node (node (lf 12416393365) (lf 7084324435803647606824) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 1130511269615927332) (lf 101717107974313) (lf 101717107974313)) (node (lf 1153045214564942032) (lf 1044942872669356064) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211591))) (node (node (node (lf 1105927) (lf 864780748853870616) (lf 1105927) (lf 1105927)) (node (lf 10920724715757726105608) (lf 819750794793762862) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1153027620231151800) (lf 140753461166107) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307833233580) (lf 140750643134532) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731940491) (lf 1335372) (lf 9731940491) (lf 9731940491)) (node (lf 34637770711055) (lf 9371954895824997842998) (lf 34637770711055) (lf 34637770711055)) (node (lf 7449665551) (lf 1153049057083326472) (lf 7449665551) (lf 7449665551)) (lf 2023609)) (node (node (lf 14295408773) (lf 7379454317788934766616) (lf 14295408773) (lf 14295408773)) (node (lf 6936804533563976614036) (lf 1130494775464869902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761931) (lf 1044931880640380950) (lf 761931) (lf 761931)) (lf 3293461)) (node (node (lf 14899724438) (lf 7379517376979811090472) (lf 14899724438) (lf 14899724438)) (node (lf 12953526425) (lf 1130531060959739942) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 1071984262045827104) (lf 1925315) (lf 1925315)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 954870334661230632) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 9371846805035894243374) (lf 101716705222793) (lf 101716705222793)) (node (lf 1026930679425286276) (lf 738665108095631368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407344877742) (lf 936856486981173304) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 783705509597364358) (lf 7379382255796850196496) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971407) (lf 1144030862041055308) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134419) (lf 936849886958518284) (lf 14430134419) (lf 14430134419)) (lf 2056427)) (node (node (lf 118209782161559) (lf 783709903146827800) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407757334) (lf 1130533258775068692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967398977738) (lf 1044925280483049504) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3326247)) (node (node (lf 29140078370853) (lf 1008898681950797864) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056381) (lf 1130511270958104632) (lf 2056381) (lf 2056381)) (node (lf 16443580645) (lf 8707610890496253411364) (lf 16443580645) (lf 16443580645)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 819749695282135084) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4362592303) (lf 1130531063107223622) (lf 4362592303) (lf 4362592303)) (node (lf 15638257831) (lf 9076861023945032040484) (lf 15638257831) (lf 15638257831))) (node (node (lf 110512261111943) (lf 98966985867316) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 7896071253637961613364) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 6789149491433807593480) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443416757) (lf 140751448604740) (lf 16443416757) (lf 16443416757))) (node (node (lf 792713258540826760) (lf 7084360451406527102992) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912512144) (lf 1130485978969063432) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 52232641372183) (lf 96766955618324) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 10330428900450345598996) (lf 105563317338136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 13959651360) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843297) (lf 134152230699040) (lf 1843297) (lf 1843297)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9371909854331165917228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11806208975238779568160) (lf 1130534363923857512) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241449) (lf 9076861025044543668262) (lf 15638241449) (lf 15638241449))) (node (node (lf 80396297311661228071944203) (lf 12886237248) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 630859) (lf 8707691939896383438856) (lf 630859) (lf 630859)) (node (lf 16577650871) (lf 1108015264664830060) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 8265096187314162008080) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 1130484879725854732) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761493) (lf 9076861015148939018260) (lf 1761493) (lf 1761493)) (lf 3326217)) (node (node (lf 221195) (lf 9371720700947792756776) (lf 221195) (lf 221195)) (node (lf 106115288719513) (lf 138002669273124) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 1044943972181000224) (lf 942183) (lf 942183)) (lf 3391821))) (node (node (node (lf 4764803079) (lf 10200834072) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 100067235512366) (lf 92919941079177) (lf 92919941079177)) (node (lf 565315) (lf 140754334695542) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 140750777352262) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 1144030866671910996) (lf 95117487743109) (lf 95117487743109)) (node (lf 11142328842320922066958) (lf 12885524544) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1504262754990080014) (lf 1153052355618258952) (lf 1504262754990080014) (lf 1504262754990080014)) (lf 2007273)) (node (node (lf 47832447000599) (lf 92369177608216) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857884217955877012) (lf 1130512367651176462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778267) (lf 8781478923887937257494) (lf 778267) (lf 778267)) (lf 3326231)) (node (node (lf 53328528744465) (lf 9371765736944066543656) (lf 53328528744465) (lf 53328528744465)) (node (lf 499755) (lf 1130538757541249062) (lf 499755) (lf 499755)) (node (lf 8929278100447367282850) (lf 1099008059235991584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359067))) (node (node (node (lf 13356032135) (lf 783720904101576748) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 1144009971320061998) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5839069255) (lf 882780298318970888) (lf 5839069255) (lf 5839069255)) (node (lf 7449976937) (lf 8560181064089500958776) (lf 7449976937) (lf 7449976937))) (node (node (lf 18143082831881) (lf 9371630615761105649680) (lf 18143082831881) (lf 18143082831881)) (node (lf 8781505959783715651726) (lf 117661971955796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 46734814781461) (lf 738668406630514702) (lf 46734814781461) (lf 46734814781461)) (lf 14093884496544902398014)) (node (node (lf 14429642887) (lf 9371729699350954491928) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 140754333892628) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241820749) (lf 1107975676205760544) (lf 6241820749) (lf 6241820749)) (lf 3522861)) (node (node (lf 99517413531813) (lf 8265105207707556298792) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466539) (lf 1130533261190987832) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 1044931881579905060) (lf 15906676901) (lf 15906676901)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p30540 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14cc2434fcd8812102c50d4fcb808202bc00b80e49f933f247e58d77049e36a27e5c25304aa35c27e4cc8518fa094463b4fc783da012c107465d87560e741d389928cb319742e286588eff1eac3bf4fc58c1a18e27e1c28d05c13f0630282169f7f0fc47dec59703b13eee0688cf89f7310cc21b823e9f6f10c41c64fb58b86171433a4fb3900220b47d8c76f01d208827d7c6f30cf13bce17086ef1de538de306860f1c6d07ee0f48037054a07ea7d6c12d02b53eae06080f69f5303040724fa79cc63994730c67f1cc13e6e1878411085a3e6a787cf0f0aed3e762b28f9c9f4b18a411f4fa381ee0a5406082ce9f4310b422a4f9f86e620e43c7c82b0f1d3e7607b81d89f370f5422a4817905e205a7ccc1f1052a00a27cbc36904453e5621584549f27006c2ef4f9188c611dc00784c490331dac40588189f1f0c9c2024f8d83de18942ef4f8b8cf61cd27c4c1350a5a13e2383c7070cf13e1e04987698ed23e1641787369f0719ec4004f8185260bea5bdcc03066a2dea3e8c82b0fa13df623184b3008e11e2345c5df0dea1a2c2bb4f6b80161d9c416871c9eab107c2204f1d88be11ba77cc82d0f69370e6b78d9b048e360a6e0c36913ad365e0f481fa99eb040467a4d1d832606340cc8d1c9b0f19dc14984049ae70cd42f4803b03f935261d7876f105a1e4a6a2c1d71a8710ec21b86788e23167421d87109a1710cc77c4d0583c634062d3844509a31fd43fb87a6899b13342ab84d0929b15940ec445d83da0114301834d04e2085222dc94d0832071205cc45d07e2116a05bc0b9001a02da67ec06f016d258602884748e47002c390c7230e41253e32584c48f2f0314072408580fa02123b0c5a70e021c9e77287ec83a30c1478e408790561d82042c4650a72189c247408388723db2002c05b00ba017c02c80f9010e020c04281011b8233f46828d491b2e361c02b82eb03de2e6c39386070c5218946e18005046e0e240e847138bd207ea0e8c1d102e61c4c4a7866d12c1001602b8f7b1b7e0014000825b04c635cc3cb8da48e4f015c7bd8dbf03de00140008757047608fc6d2825b071635cc6e285e90c161c9a67ec10100b6017402c805708ca340467e8d431a8a0bac315848f1e7a166c21981d68eaf07bc3ab4d0788ca3d52680c4650202017402c80571a0e3dac6cc8d891a0218ac7be8f3c9a03342c68082f31b19342e17682eb1a153dfe17c8f7e9a0f370408080850106021c07c805d00b2015c00280011ed636646838d8905d607bc3158f7b1e7a08ec6e4837f04b618246d38d750f2f17a4393c6391006201439187270ed21e5c0fd83b1053e10f418e4f7f9e7a18ac2328f7d8302123a3abc26306fe08f2395c76d027a1cac3ab4f7b83de187c133823a9ef31abc2dd86389eef0c9c1c74f7580a2056a3cacf5f0f293dce41688009ee30a7c18e4f6f825a060a7b6c6f30e253da640587969b83040402d805d00b2015c1b18dc11ed233f46a18d4505d63cf26e0c36302020214043805d00be016402b8005000234146cb8d8705d607bc11f82370b861734303861f04b636fc6b985e90c72200c391876903f60a7c15286571b813dae02b8f5a9ed33da402e810100ae36247adc4651eb53da61b1810100b2015c79e8f691b320bac6834f698c56015c2508f4e86a7118c0f6805300510d161a2835308093d9e7b286388ea720bc3a9481b8e56206a7b2cf5f10053d8e302805308ed3d863f587b29ebf20bc3b44f5d873625427adc535094212227acc4a31eaf18747a74f558a6a128424642e9825e1012172c2e905ca10127a9c46509113d3e232848a9de311947a747cb9de21f2a7a8c6f3047e189431487129e9f18ac2454f4d8c5208f27a5c1ef047d3d262c18ed89e8f0a4c18182fe9e8b106422347c58f8a20d43f6414982ae052401444478b0a111a7a1c465091d3d062328f3f8c56123a79ec1ef0c5608fa79dc7150e2e2ba23a2c8230e893ce641a87c48eab202c3aa4f37905e1eba79ac62b04791f5641a87d48e5f1cbc3e5477d90621df23eec7f70fb91cb639687d89e67104c0e54edf8b823b7c3d6470d8de61c32003c0070002179c2378f318c723cbe3d7882f10053cb60448c909e57191c32a4f1b86123c6a419c8330d013ca614982fc9e4f173c2ea86729e4b170c2e286729e47198c78f8f218d0620ce41988351019203e397880e9e3f1bbc2c986630df53c7620884549e370f4c22a4ee187923b8278cc1f103e6101278bc29305993b7637786631db93c561238d7e9df7107477d474d8f4e0414398c7310e993c4e0ff8415058d3c4607a81d89e1f04d40eb478b90621e2a786c46708d215da785c4ef0a0d3c2627785269e0f01f42454f05864e3c0e149841508093c0620b8eff829a072277ec1cb038e105c0ad4efb864a0dca77cc17303ad3bde13c831e9deb180423c47fb8ece19ee416876e8cf319e42e6867a8f5320fc22087338e661ea23c4c7330f111c7e38f87fb0b813bce77687009de3204441d4eef85c23bb641d878790221e1a775c667051a1a04170880d0f0320d43c04ee9825a00a2773c20505093b9641a88329dc70f1c770c40f08a93b7e41687fa9dbb10842c98701088a3b6e41988350f3d3b6620c81ca8893162c2d34447829e07221eec44907ba111a2d5c6670d0516a62d585550b513b5e1d1841d088d) (ReplayFast.packedGroup 6 0x884169867d1c22199c70986211edd16f664a805f0322417c1b3905d00061dcc2ddc80b0eba058a11fce03192a017c707860d08c216ec28c84810f761ed43f5882d100e1cd411f8e171f8a16f47d2423f9c1e18342308c9500be16ec28c84810f72202c3ae87b5105a1cd40f7823f1c0614dc3148d5103223fec04b809506c600ac7f9900b047916ee11f8e03192a37f44ad8d5100f6401c70b909303de383c3068809105240347e2823b046e16ec31283630eb21aaa4adc23f1c0632540c890911c2e14844f7855112b542460f7823f192a017c6fe862921221e7439f8097012a00ac7f9900b212b403411d50918c5207bc707860d1012403411d80771a1e135c709867d1ede38427d2cd5100f6424211fce0f0c5e0a147018c95047e01ec7d290938f3a1cfc848cfb1177d408e07d8092977f017c5df5007a01a1ac27d2ce0f10121d0483d47598cc6384a358c07b03de0e2c7d2423f9c1e18bc1428e03192a017c2308d510322424404b80950056000c019802f1fe6382c69586b1047e385c7f79007212508fe64a819103de017c6fe86290eb2402c11f900d85d60bb4811500b81f237f47078017201a402c383475986c6424c400882d0eb2058a849c4631c1e3f142f0847aa12332546a88e0f00be118439f879d0f7a20247f78e171f8a1794847c6cb1c293de640488291ef1423639f875f1ff542060f79080977f025c5df8094891f189c232848e9e7f015c02e8f3f1be5422e70b86d11c31422603e8488a10f383c03f900f1be6405c70a508380ba420c0f78df2891f01fc24750858ac61f663ec882b0fc5420e02e805b1be63544840c37f1e6941fe0628576a0fb01e47a1507b9c2a1b6c70c47418bca3f1205fc4dd017e1f1c4188740a04f34ac0179027012940be3058ff48d63383c24b846109f614448178e0b006611c43588094a0cf06cc83350798eee17043ce87fea0ef12447a744a780fa129a783cf071aa141d6232807d0a721232828c24900ba1854828448b88ca01fc24550738c32190a838c197067241b2837c5ef0a061a62836c24920d70da46a48098a0d306d4833c04301693ece2fc8fb2903b1ddc34c879d103940c603590309f6714447d94799906a1e641f74f7da05e3df470550658c9a19da82fc19120bd418e2ea86769fe314841b58ff0a0c310b40e9505f849202547c5905d86ce408282dc1b5008602c282cc6410161415e695812902c54156232861d0956122a829c1ef1e69414604c86850d5e40b43bb504f834e02d2826c043015d412e6958e031c2a0d7419c8984a09334ac0c38d74a08f118c23c50459a56410e0ca8d74a063408404c83632062385a820c585038d40fe2e28676a07b104c0e2503b905a1d6281cc367044540de231804d08ed16f62de85bb0b7214847f7836b20571eec81586aea05f1444289902f1c150d26173840486830d241a08404813307ac04c4edf8c8a3b7a81ac12902cd129e30e8465094e3f6a7bdc2eb1ef540ce16980f6a02711841b78fef2042404c3dd50318a6e060a159c2e70566031c14e502f8bde3852359c6b30bbd40b63ce88288ffb20bc3fe85c0a0571fac413481b83de08f23d9c81b0f65207e40a882d103d40a66959027832635d2812c0c1021a03da7cbc1eb00ba026630a8f96812f025c0008098a03f117c01984709edf191c33b41a983523dba7d9c4631f653e1614d84048d633e143d746ad8d6216fc3564e0fa03e383a811ce1309ae343a7d9c0511f6540860f586170445407e3718e189f6712c423c4fb1833235d271bc2ed1ef51e4e176823a8e0f03e47d98d750e0e124471b8c9500e237cc6fe8d451c06092c7fe8e1500e237cc0378d51001a00641b3818f202e3f5c695876f036a1444416815b0f260ccc1d74e3781fe125c68780791c191c1e7d980f900ae1c1c64a807300e201b46f98e371a1e3ec4120824b1c0606e425980b69f633ec441688010c7135160dc8277016d1c1e6ba8e1101fe343c6fe80750cfe384c70c82f30e0e351280ec43b203716740eb4fb183d63ec280cc8070c71405e1b383391a923f5a807c00d003a18047f5c50f08f13ece02b8e0b1f66325401984991aea03fc687807700f201d46f98e371c1a3544126900f031a3faa80ac2bd056210127e9c1eb031e0d9c12581631fa6088a809c7eb0ee93ece02b8e0b00e638340388e371be601b46878fb3049640468018e029f6707ac7d9900f892618e2806c00d002e178c708900b857e039233ec5e30c7114c631086c50baa19f2296c5310a5a15da804c639200f3be44005005879e0c5a801c6e71c312efe6ba802f1a5604b40198e0b08c63fcc0158bbf01fe343c060802903e607c40e081cf0809400603f8ef09fe33fbc7f881669fff380c0c78d749ffb18042878f7c9deb118c77a4ffb80b6059c00180949ff306346ba4ff786de3f5a7fac491093a18e42f38e0a9fe700c40168cf09fe33f443dc4fef8c2614842404fed9f8a017c7f5c8071fd302547f3c7eb0e793f960d7806f01690e56313807309190e4e1c983f907293f8e020810b1f513f8603081649fbf018405e800a9ae707a46b94fd783d63f5a7eec2d30cf13f6e29a848c9fb307ac12482211f1602527ebc60f00ce088a7eac465090d3f4e3b98fd190161d7213ec27d097602da1b0c07909150d761b083f306b93cd603f8f349f9f)) (q (ReplayFast.packedGroup 6 0x385c254877700e6383c3c981eb06de20241209069016a02dc6fe8d2b0056011c02081110252382c6788d751a1e117c7ef81870b761c92404c60b12b63fda3c9c00308de12a403987928f6b383c001846f072a385c30584a90eee01cc7018c950f273bc46f943958952119429983948ec318343b08f731f8911be801846e89ff10c4782446f88de38347078e0309fe12442498e0b208a000c023850188c6144423a44ff8a02380c2378e0d09fe4112280cdf30f26000c695804300e211bc0c285011c191ebe31286728f27400c23790431c051dde0018e0f0bca179c70a8ffd1c151dbe3ce87768c93092c324476183d611843b787b5044612041b1875f8a32060a357c43703b111be2378e0d1c1e1abc24884931c161d6623187588e0f0de420246af8d5e37cc80884ff89fe000c0da8e0f0c1a092c31c8801105a1dbc3248d5100de04b481846af800601c40da80430a0337f413280af02221e4a27fc0031c1e17842f38f7c88f3011c2598fe488df400c23740838b32020a238c58d0ec111be7018d2b1c1e3834306800308de124c7058ffd1c2a11c40d78d51025211e484544878496405a23cc68506d614840b386af205a1d7a238cd2b1c06000c7078e0d0926382c7fe8e1506720d740238463092218bc2388df30496405c4a88d51050201bc0588117208211d2238c0030922383c70684931c16011c0388487016911be7018d2b1c1e38343068003177a2eec23c8d51035e1c1c70585e7101237cc1258c951f8a00f42308803100220bc41687af0f6a11bc23884810a0213fc2c784bf0fb3158c3ec8526992b092c04c895b9f0618e2404c00308f235440d7806f1c1a1cf46fe88090f271e4c6874809800601bc08882eb0f9f02bc00780f68f7307bc1c58f4c8f2707bc80684d704761894709473d890e000a383c0031ffa12cc82544799c0634ac706800302521e4c70b84791be601c4383873d1bf911e6707824b08f11cf670686290e791e4e2308ff08e7b07bc84a47079c1a000c6958e03048211e46f9848784ca37f223cce0f2026405c8478e16847f0dac2908ac08007383c64a800304aa404211ec1ef047a08ec1bc82e480073254707823f0922126424b8e0b1c1a118c001805700ba016c6f98d510c563f6a001cc951c1e08fc24c8e0b08c6125c70684911bfa000c383851100a211e42e585c30bfa18047088e15090e146429985351c2e354430587b90d0a1abc412880b0ee63f5c6f9867f04c601fc3c98e128e0f3254707823f0932382c24b8e0d09221c1c29a846321111c1e64a8d2b005e000c707823f092e38342488dfd1aa204a40c487070a3214cc70b87b902ce1d7440587731fae40046f947079c1e325411f84971c1a126470584910e7a385c3e78079201e01fc6878e151be617943838ff68f9f383c64a823f092e383424884991c16118c244473d88c6189c7e747078ede20b439a808f0e0e03ec2fe903719e1000e64a8e0f047e12647058463092e3834248873d0a22014423c85c31e0e3254707823f0932382c231873d0a22124402884790c0238542e184971c1a380c00185190a66385c1b59051091637ca001cc951c060644707823f0932382c231873d0a22124402884790bfa170c2f084971c1a123403f87071be6183c324876f105a35d439a808f00063f4a39ec23f0922325470784991c16125c70684630e7a14d4844473d9c0632546958197047e383c24b8e0d1aa204a439e85190a66385c305836b02ce1d7c3ce88290d5e1a1483d473d847e12447078c95092e38347018d2b032e12647058d51210e118c317848d0c4e18ac70b8393050a0dac0dd89528b7b20c43e7448f84c642021c0c2eb1f5508fe6fe8c951c1e08fc1c085190a6614d470b8d510b7a380c3dc848f0f3a1cfc3af873c8f730d8c1b78df304c6414a39ecff91ff516f61b58191091e1e74846448f8c163de21c0c23f1bfa3254247838100ba420c1318df28703123c11f8c951c1e256c6a883810b7a385c305902700fa383c0d4836306fe37cc0f587b9044516f61c0823f12b6354403e848f192a0e0c2de8fa4870308fc4ad8d5100fa123c0d884651c1e1cfc39e83810f3a1fac6f988090eea07ac307822306c6060c00886391fea17842f285e71c2a3fac7054f3f8a063cd622f84708f731ddc3ce88090c7217943dc495b992a256c7fc8fa492b7123c707873d0fd61dd41c08df31fee1b5c70b43818e7e1e74404848f047e11946fe8e0f03de01fc3158263091a3cd41c0895a891f08fc2328c951e7e380c2478c951f623e9611f8465192a0254019802f1c1634ac24e87598a222582247c23f08ca37f464a8e0f0e7e123c3ce805700ba016c02c88091be63544687862b05d61234358895a891f08fc2328dfd1c1e1cfc39e879d0fd620243ba848f00fa1d6470b860b01323fd46f9862b09191d66707862720ea3fd4304860f1c261d646f94bbf83d6088a247c73d0fd61dd439f879d101208fc2328e0f1aa219246f9807f0c56123c246895ba05e385a324c1eb0c1e40e2247c48f047d0ace32482b2847f3834801823e8f731b8470a475985da1ac22dec1a9205108fe11f8df31c06325402f85bd0e7a1d643f58e170eea02622dece03192a3ec4701823f1be616f46a88c9500be2efc04b8095001a402c7f9475983d6383c306873f0e7a1e743f588090eea) (ReplayFast.packedGroup 6 0x1b405984910703044403683811d9209ec25d80b287031c7422f83810bce33ec01c81b5037206bc69f8e8f1ad204a43908e3f072607ac03386490ee23cdc3918f1d019e38646ba47219c321c8277ac6070c1e0b4471f471d822201b405780b104f609947648e3f0e3a183c00f8fd1100220947e08eae9c3312dc75f471d8e3a3afa289c51302b51c76088838119f6099413b826d1c3e00dc2f48e3f1d1e01b470c84a5015a3abc0358ef50e3a1d846b44e198bd2183c0588e191a7e3d9c4a64e19834e35a403383671c310e061c08ebe9fa735a469f84871da10e06060804102223f4c1c08e1f057203921c0c06d0222091c1c04fd3822201b40208fd71fa602ca7ebc0c1022201b424884a5095e3abc7518ef5104a0e061c08e3e9deb179c77a4fd3818201b41328e3f0c1e04747e984911f8212bc7578ea3104a200477d4fd3823a3b4c2da84ea9fa309b470f8fcf8bd218e27e0c4a51d7d3ee67358fb185e640927d2c60f049a088270bc67b104a2eec00f8e168e3b185c03581eb08c219ec77c88251776120405d81610e39209630b806b0cf640cc1104793825a1e4a17cc2f91049058e094818b02c53e261df84549efb169439287ee9ef704b47ba4f798c5208ea7b9c29b0bbd3d8e2e686529eb710b422c4f51886a10127a6c3f503950dee1bd81829e7b019c3244f118c463d0a783c43b1e0b16740ec4efb8bce18e277ac8011f8938662f382229c2f0d8c0c14e158bca18e2709c5ef1e69384628890469c1f17e423b4e0d88260722705c329026d380e2a590469bfb0cb409b482d905a37ea6f9c26500e220aa6bac3670496275c05489289ae7165c0ea4d518a2a3bd2695c0731ea5343e2ce81da9a0f2ee42bb400b9fa2002a67ec5f50c8533c62fe84768d1f18fc36a86df0d1e177a64ac0d700512ef62198fbc906b01bc418c1af016120be2c181c6905b37fc1258dee90570bb4412c6250475208e315848c847b098c11e481380ba3f62408c4971fd9202e3078c948fff017483647f783de3d42390c0770e411dce03687728feb017483847eb80d6404a3f4c4611fdd1f9e035905c8e2707a438941f983d207e20fec1e903f91f961cd8efa844b07ac112421d83d60872240c461090108860f58220843f07ac10f47ab886e3c4237ec6ef0df91c0e37787028dff1bbc37f46fb8dde1bea380c6ef0e0104ae3d5812a8ec71eac3b1474f8f561d3a3a8c7f70ea11e763fb87f48e7f1e7439f47298fd61ca23ddc7eb0f751f0640887c08ef320443bc474b90221d2a343c82b0d0d1c96418872487df20c41f747bf90621efa3cdc8350f351e3641a878c8fc7202c412476590461d923a1c82f0e851c76416871c8d0f204c34345c18ffe17022b1c7e90ac51f863f185628fbf1f942b1479b8fbe158a3a8c7e70ac51c963f0856287df1e6c1f7412b8ea204aa005c72500151c7638e800a8e531ca4005427d837209f25ddc06b20410d86232836093db07bc7dc497383da3f020fdc5ed03f525862348f88929f119c4a7494d84a235ca478c46312c12026216894c83a310ac0e847b980fa3d6a3abc07b0ead1cf603e8d068d1f1bd4347429d83e20a72385c6f30e151c3e379870e847707bc11d423983de08e2262c4670989085e0f68216842b07b410a421183da0842109c1ed042508de0f7823688eb118c23a447b88c611ea246c46509190cc60f9833089f311a427c420f83da083a23bc46308ed11ce23184728e2301ec3dc45bb8c4e41d2159c1f10565122603b8f7a88df1bcc388406580fe3cf2003c4631ec5000e2448e0d08de019468780030e7a23c400185bb000e0904404854319f923c62448e0d08de019468780030e7a1224706846f00d637cc00185bb00de001c120880900ca343c057800f0022010c0208183071237f41758f9d038d001e00184891c1a11bc0328d0f000e1cf60888dfc88b700a42e8823a800f1cf424880030b7601bc22d8809015e011c7058543000d1cf622d88090912383423780651a1e000c2dd806f1c1e33f405a810b008e010c7058d2b0926255c82081c513da105c09d89ca88b71224706846f00d61cf46f940079aea20242448e0d08de01ac6f98e0f0c1a000c2dd806f015e00440218041030634ac678837f1c06065400388f101a2116a4a8c265022233f2404c003035e16ea3dac16d00511c861328111016512263908465000616ec037853509111e4e07680288e4312a400142238c1e07ac4ad822285a301c40f7826505d608ea165c2cb07ea0b422ddc793000616ec0388d5100d21c847064793800616ec038846f0e4318ac2548f4e8b7735446f987210b751dce13b8111015d1c86001806708de01cc25487211bfa000c13b906720911c86001806708de12a43908d0f1bfa1d760888d448e43000c033846f072a385c1b781eb1bfa000c0dc846f095201cc13b8d4520ce02d408b8d2b0056011c67881291c16117c0b18fdf0e421d6a2ddcd511be6380c707824b00ce16ec248846f00060e541c98fff0eba06d4695901720f51d766f98e0306ce383c1258fd70ee6202c3ae800300ce11bc039862f12a60a043c98d0f0222416c82b47938006019c23780730f261ddc709479386ce383c001806708de092c4a9807305b225cc70c830b0db6416c70a90171a5516ee6a885bb0f691dde3118f4e8b77000c0dc846f072a))) (q (q (ReplayFast.packedGroup 6 0x178431c44d58016336c75f90391d9e002c66d805f0f9e3b243048de10e7e13542698481019a0bbc6258c4d0f7a34fc0c980950e6e3cdc7af88bb1d463ea414f84190e26072470f85850c0a11ea3dececf0f9e3b24304800b19b6017c6f0873f090213542698ebf019a0bbc6258c4d0f7a22f475185e71e6222ea45ec4ad1aa122ee2f3902c8f7b3b3c0058cdb00be1f3c76486091bc21cfc26a84d309021f3c7648ed10bca3afc0668c4b189a1ef44018f37205a3a8c25687588f7b1f3c7648ed10bca3b3c30482ef0c711cfe75f80c10016336c02f82ef0f7a1cfc8218093012a06640c6819303ba077c7358e8f1ad234fc03a812d1da616d422988bb117a00a2821c00b19b640e601880331c3e3a8c819c605095a40da818c26b20263a3a817c0511aa140b679a8f1d0afe13bc26787c10fbd40a613985fb204f0d2c10a5021866e4082801c00b19b6024c0478191032e35a469f84a71f663abc24a8ea29eaf01f47ab49298c3a400a308c611005a03ec49450218be207f280bc33513951e5619383908e4307f41d7c795075d04fe390813e9ee33dc40fc50138016336c808c1991bc13fc610c8e8f1ad20e4c1b389d69f1717e4751492985b2024c7c5822085df3b3c49482ee9fd7046c19049299cd63fac764800d0016336c4948ff0a01b064c6f0500b8016336c803c1011bc1400e25183609253122468c84d712523aba7f5c02b001a003c0058cdb049a094c71f8e6b1c3e014c027804b1d4634fc67d8feb1d5e135c75f8d1905d63ffe08a80f69fd7179c0058cdb0932094c70f8e6b04aa3a3c1268e3f0482313c7f590810c5634646b4823d00b203ec0c482b7068e024410887370c063cdc79fcf3f1da10bbe1778ece9ff73fbc7644ff98016336c0c881891d1e0d2c69f4ff39fea08f42e1821504260cfc15782e5080a0df411b42ef8016336c1208c4f05de3abc7f98ec9049a09541298e3f1d1e39ac70f807f0c5608f47fac2b7068e083a7f9c00b19b63fcc70f82451c7e01fc4944ff38c3a09042fd8ebf0946190a7f8ce3f04923fbe7478fed8dca3b4a7f5c0790482002c66d824d1c7e39ac175862b04750bbe120800b19b6313c75f84d71a320bbc764824d04aa094c71f8e8f1cd6387c03b82eb046e08ec1bc837d0b863bde10a8213068e112e157840485df09040058cdb189e39ac08a84891c7e09141248e1f1d1e17ec10a8213056e0abc19f840505de112c77b4fdf81fe37827edc00b19b63f660c68de09faf135c68c42c185820ae41098fc70b86171419f823d05ca005c11c829d06fa1012160c34705813f4e03880b4906301b408588309fa31b7c7684fc1807a0cd40fe4f5980ce0d9c5df4ef58a6a34aa3e8c7d10fc1265601f8493132a07f21c0c381100538662e18f4e9aeb170c109416f82de04da52ac5fb042526567af88031f8924a67ac8ebe8017002c735475b866a253438ec79507650b06160820e895f206c11d821509fe084a24fc6050429029e208845507f60b32005c49f1c7e37cc76780a71a32002c4ca4177808e12bc05940618c0a084a005c49f1c7e0994038800b19f6010408b8fc10165002e24f8e3f04ca414c1b180710e3a34fc0538d19017a00d475f811d094a208c05980b70a32011c022818502ee3a8c70f8d6908be07a403081290016059a395c2b9042506b603781ad015d127e70c849f0e551d56022820e8e571cac10c80a71a3235147478755016e06bc6b4839306ce24a40e9843701d229523aacd451d1e1cac38e8d3f048209ec1368ec91c3e183c4a685e91ecd1cae0538d1900c61c7469f84911d7e04746a28e8f0e563a8c01e87551c3e17cc121833503fa1d9c33d875b016e09ec764860f0c92124c1108d691d5e0b6439e86231d9d1d6e3aa8e1f0e563a8c2f984911d7e04746a28e8f04861c7469f803d066a07f43b3903b014e346403181af1ad2058e1b381628eab1c7469f872b1d4600f422f84911d7e04746a28e8f014e346403181eb008a09b40598fe500e635a4757812906ce124c0b18ec90eb617ec3918213017a0ae467d472b89221cac0038e1e8e571c7469f84911d7e04746a28e8f1ffa3b4419c80a71a32018c01d85f1048607f43b3867b0eaa3b2413d872a8eab1d54324806f1ad1265626b8eae8f9f1b8c769471d8e3a3abc03984a9093e416a38ec49f036a010c38e8e3f1c32416c05b8d4500de09ec74783931ad23b243e784930a023a8a3e7c367132a063c6f0471d80e20994057449f823a3afa1c0cf5f03f90b460399054814f029c120811100da0b447478381037202ba1c0c49f1c7e0e0405380451c3e091c76484b91d7d127e1688e8f014e0904088806d05d606e43e742d1814e09040368c4f093e387c022871d1d92092c71f82d105d6170c11b8213042a0c9c15b82af0ed710cc202471d89760e0224fc25104863b242448e3e814f029c1c0c11109ce3afa053c49f1d461c7424880a70701127e38e826d1c3e09ec76485e91dea09dc74782651c7e0444036876b092202b424f8eaf1fa201ac111880106ce20946b4801f0ec11dae38e82771d1e09ec764806d0222099471f8755808e02c40c28ffd20b606bc7e9471d822201b438e8ea3008e12cc059471d82221c7401580450086387c69f85f31c321cae05b8d45030a06bc7478d69066a04a439581fc8e431d543b5471d8222) (ReplayFast.packedGroup 6 0xa7c0fc8e1f057233ec05e80fb01a507e619a81f88f7b39ac69f86490bc2002c66d8f911d1e0b0471f8249005e346409f84910f7a3b2430c8fed0c861cdc39a826f1ebe19ec70f8f57066a0b4c7b847bd892217842f385e90bca3a8c70f87bd1da1192669f800b19b63e447478197058238fc124802f1a3201643248fdf011d19261608e3f1fc23b243078d3f0016336c7c88e8f032e09240178d1900b21cd47f3867b100e19246b4900310223aba801c13f0c4601f483b86389fc33afc7358d3f0016336c7c88e8f058238fc124802f1a323fb439b87351ebe19ec7f082d31ead3fb60058cdb00b23f7c8014f57858238fc0058cdb0492346402c8221043a185c1b38eaf1ad2128c7ab4fe1863e0c74137829f1b2e387a7c8cf911a7d3f5e7c58d189f23002c66d8d191fbe3fb47648e6b058238fc307800b19b609340178d1900b23e440498fe7100e3bec75186390bc217a42f28e1f1da2014c45d46118c0a18427c8c00b19b600bc02c813f0922125c75f8eaf0c461cf47ea8d690a3204a40c4808f0e6a40ec7f04f8b80163f7c66d42c1858239aa7a0c59b03b11a26202868906613cfe8108fd0895f181402984ae9e633cdc0058cdb005a3bdc3a18211053e034a77bc5e10c0a180c79f8ea29de3013c301835504293b8602684749c2312747084ecf8bca00bc71bc19710213546302805308f522f62148ee085df03144a742c185de0b021d8c64d05390bbe09f82ed0c4a40fc09f82ed0c4a090411d800d0472002c66d8c4f05de3b2412a82531d1e387c1be83791ded0bbe120800b19b604fc6278fed1d1e093c70f8213042a0adc1578327080a10d433c42c1827e0bb43128d1905de3b2471b8267001a01fc03d82391d5e122c160873b1ed222f433b86790c9a10d47f783631ad2002c66d839903220e441d883f3064e10f410a8319063e0b3c08d8ebe917b40fc09f448b8016336c24884951f16190a177c13f0c4a34640058cdb05de0b04248849709163aba160c00b19b601647698cfb0582387c0188fd6858304fc17686250016336c627825b0572012c11d8213058201ec3028e8f1ad23a8c0c8852b80660252177c13f05da189462782ef1c3e096c11d8239001a19e433b84350b8a19341098215056e3e3a177c13f0c4a17a40b58eaf00fe0bba098c577026213e2177cf430a863d3a0b5cfe7100e002c66d84971f8904fe45e816b1ad2002c66d8d510016336c177813f19f614ac4038fe71de122f676782ef0a561f3c76488bd1c3e17a430486389de300b439f4ed3805a016481148bd8a563b3c3e78ec90c120bbc45e8fe7100e3b4c77d8ea29da73b3c3e78ec91d7e22f47f388070a561824177860500a612b4823850f1c2a3b4245ec16b1ad2002c66d88bd1aa3017402f8e3f1d5e354475f4d758a6a12744114d518c561cf245ec52b0016336c09f8cfb005a0bbc39fd007012505ae295800b19b604fc67d802d05de016c39f816b1d7d22ee135834d042905ae0b58e6a8f7b143c308c053208d05ae39a867b0016336c02d852b027e33ec1778ecf0f7a346426b86111d5e38fc0b584a11de11ef608a84e90b6a3b4a39fcfd9012914ae3e78ec90e7e35a43de8e1f0bd214aa3dec00b19b612443e78ec90932001c751473f8f9e3b240058cdb1d7e125c3dc8eae8a5704fc67d800b19b6402c01682ef00b614ac297cfd9011d14ae0058cdb0f9e3b2424c8ea3092e3abc248813f19f600b41778c4f0e6e1cd47af867b03fa05ac295852f02ca3d3c2e185cd1f2114be286847311e2180469f833b1da105ae3e78ec91d9e002c66d807f00f205aa295c00b19b61f3c76484971d5e12447a9416b9c7e3cc468c41658a5e14ac2bb413f8f9e3b24177800b19b60594248849709323afc7578ea3009a22f400384750bc2170c3008e1f09f6144439e8ed1006234fc6b4833b031204a409f81fc82cb39ac0058cdb02ca016468c805d1c7e015c175902482cb05ac3e78ec902ca387c2f48d511d9e1824177800b19b6025426acfe7203105ae75f84d51d5e002c66d8de1031a1ee46b441659aa2135475782ef0016336c025816b1a7e059468c80590e7e02540c481971ad23a3c75f8e6b04d61cf415c8d748e7f059468c873f1cd505960b58d3f009607b46a884d51d5e11943e78ec905de002c66d80c100f200a409388bb06923d0404a87350cf640ec3de851902f605946b44f418016336c02d805d1ad238fc0bd8f408693002c8068cda82d740e468c88bb0016336c02584d51d5e11940f690391a3201e40608029025a35a402d8d5105de0d240498735207619ec09387cf1d9203dc3de82d30a3205947d2816b032238fc1b18e8f04ba414a3dec0790016336c07b8f4305a618ac3de4349809611940f68079018200a40978c4f01f203dc21b8e6b03820d2281cce6b0016336c02c8d5105de1cfc7ebcfdf01251cfe0058cdb00b2012c3e78ec91d9e1cd47f3867b100e1cfc71f8f3185b23e926a8c4d51d5e002c66d80331d4600c470f86051d7e22f624d903689ab3b3c26a84d71a3222ee0878ebe89ab1354015804d009601247518e1f1a7e0bbc0058cdb00be22ec7f3900d012922ee3e78ec91da639ac2f382ef0016336c3ba876d1f821c4c747829f08a60c8418e826305a61ef67d28e3e89ab3b3c26a8fd68e7f3b3c3e78ec90c120bbc15c825b0426)) (q (ReplayFast.packedGroup 6 0x336c02e82c11a7e00bc0a08e8f032e025439a8ef90902146433d8bbb06c61cdc79b82d5051e3b2405f8183068a3a8c1a98fd0868b17ec029834486a7140c70943458962380a160c28f1d9217ec09f8619017e002c66d808f03f238fc02e8141009e40a410a8e8f05aa0d0c1a8812d05821cd4809850101290b0609f808f03f238fc30b800b19b601740a08c4f0cf6088416981cf20ca1012147c00b19b605041d98345051e34fc0278ef106963b4410a85e505810a3e1a283b3027e023c0fc8e3f0c2e11840058cdb00ba050401780950e6e1cd433d8ef904421204169828f069a3b442f28810851f163c0058cdb005e3cdc77b80bf027e023c0fc8e3f01ce197c6258c4d042a003c029804b01ee3a8c67d80f90bce3cd479884ef00120a3a1a2c3b3027e023c0fc8e3f0c2e02fc0058cdb00ba050462782d50a3a34fc01780950e6e3f9c79b8753100e3bdc70a8ed10a3e179c7518053042a0ccc1a981cf06890d4e0058cdb005e0d4c093813c8a3f05040058cdb07660b5428e8d3f005e20421a2c00f018e0d1410a451d817e0504047800b19b63bc40968ed10bca2044280c033005a3a8c67d80c106a50ece0058cdb076613068088e8e8767002c66d83b30696403469f43b3830a3f6c6b483b306930d2469f43b3817e002c66d813f011e07e471f805d0282013c09682150bc21d8205fc00b19b6023c03a8d691fb202fc75f42c18c0a3a8c0b0c033102102fe0058cdb011e01e475782c11d92125c09f81f91c7e185c23080751ad201740a080e70cbe312c62682f90eea2eec05f80970e6e1cd477c84810a3e14740b0828f1d4612b40778904851f3cdc02e81eb0066179c3918f351e3a13042bf84dd019f1cbc3ef40bf827e023c0fc8e3f00f23abc0058cdb00ba050403a8d6905823b2424b82f90eea2eec05f80cf006612b475140cf8016336c24b861708c201740f581411896313404a87370e6a3cdc77c84810a3e058425687231d4613042f3902d019e3c7205fc13f011e07e471f80791d5e185c0058cdb00ba050403a8d6905823b2424b82f90eea08845dd846103d6039c32f8c4b0766025439b87351df2120428f81610e463784260828f020202fa1d9c00b19b600cc0168ea319f6181481b42f98282002c66d8fe7012a00cc0168ea3206633ea16ac13f011e07e471f8d690016336c02e81411d1e3fc43f381910eea3f9c04a80331d4612b475f42c1827e023c0fc8e3f00f23abc03a8d69001a05042fd821506663fe43748e8f0fce0d9c6a44141811e04fc12081f9028238fa0fcc07705f105060058cdb049209347fd408f8016336c1608e3f011e050412281f9009e387a0b4c60f0c7105060b4800b19b6346402c81411d4600cc7eb80931fce201c1d982d51df63b2216ac6e905a90ece16a82c11c7e183c16bc6e91d910b560b4800b19b6346402c81411d4600cc7eb80930e6a19ec1608e3f05aa0d8c1c98bbf17760eca16ac2d505ae14040ec808f025a05a40058cdb1a3201640a08ea300663f5c04987350cf60b0471f813f0b3a166c0c1807d1d5e185c297cfdd0441140604781ab05af074c16acd43027d05a668c800b19b63f7c09f800b19b6050475184991d92186424a8eaf09223f5428c84a71ad20b0471f8d1900b20b5439a903b1bc206340b483671fdd0b560a08ea30016336c24a8eaf09323b242538d690066346402c852e8283023c1608e3f0016336c68c805918963134028814103f23ecc2888ec90a02387c01882d51f16024c24888f085ab17a4018860f00b21cdc39a8f5f0cf61c4c0fe8fa5177e0c9420682d505ae1e643bd82aa8a03023c2888d5083f3023c1608e3f0016336c1228249049a387c74790291d91050604780510a020b0471f800b19b605047648d19049a12447698fe7100e07e228ac5cf20c507e61608e3f0c1e002c66d824d011e18e42f485e51c3e058e76885151aa105067d9808f858238fc0058cdb1a32016469f802f1f223a3c124819703f203e404781631ad2050430b83b38c1e3abc2538ec8828334640058cdb00b20b0471f8d3f005e3e447478249032e07e407c808f0e6e1d4c1d98ec90b720504751473b8096084a0a0c00b19b6065c0178fd10a060ce40a045b9858238fc0058cdb1f223a3c1248d3f005e346402c819703f203e404787350cf639ac1d98ec9177e1cdc7af85b91e7e387a1d9c2c11c7e3e44747800b19b6346402c8d3f005e09240cb81f901f2023c39a867b177e39ac39b8f5f129a387c1d98ea30b733afc30280530016336c0178059032e03e4047873b1ed21cdc3a98743023633ec05e80d3053e1ef423d839b1ead0ece1608e3f0016336c7c88e8f049234fc0178d1900b2065c0fc80f9011e3f9c4038fe082c71cd481d816283f3002c66d8d191fbe39ac69f81f90b7210f40058cdb1f223a3c0cb82c11c7e09240178d1900b2023c39d8fe71ed2201c7b88e1f0f7a3a8c1d9833306723b44301821104de3b243078fe189323bea3dec0530f7a25ca7b8c73b1ed2002c66d8197066a0eca7abc4fb02811ef619983b28c93113420241f98b7234fc0058cdb1f223a3c0cb82c11c7e09240178d1900b20a7c2088e6b1f16023c39b8f5f03f2387c15c81c48b733afc32485b91a7e002c66d8f911d1e065c1608e3f049200bc68c80591cd61ef404a88130e6e0b4c3a18f5f063a) (ReplayFast.packedGroup 6 0x40e60558282895f18ac03f84aea063110c3c787a2a05b1bdc3258576a053161406480c10aee0fdc0e5417f82f605fc014502386aa3fc280cc0890211400e14680e92005404e219859b0302075a573c5890b1a2b9a808c43302e6074a806c59b02ea0752805c4db0fb71cbc3ed50078b3605d40eb5003884e19b47794ffb886605f40e9474f8b520414156c74f0ff10aa615683df0551333674c8ccd092a3a927fccc991c3609346fb4ff18c06085a7f7c6b90b321c3a0a7c14f20813e2e20b8f8a9fdb13bc3cd4fe1844e0e4a7efc6511dd13f762c18f009ddf19b477787029fb718a411c4fd9819a071278dc42b1e353f5e1eb8f309fa3103c1e484569f7301dc11b4f9188560c3422a4f8b829a07127c4c5ff04253dfe17082d709b93dc61e584569ed301ec11b4f5789c63b0279fc42518953cc620984569def1e041704eeb8cca0b72774c4211da3198c2c9873e9d93110475fc79f1d5f3b946254ea384663eda747c4210dfd39ae1d38f549897164c6254e3f88523e2270fc7431079384e16a85269c07138c0924de18222032a69fc0df1a7d35a61d384409a9307e41c94d439dca312a69fc0d90051346618881ff04fd33ee116838c99b7198c39f4c4f8c4a08e2419c419106513d627a8136989b09147134c4b8cc61c02419c58305411f7e1eb84548fbb05341ad47cf83fe0d62251c411060a128a3dec0e103891e4625f84dc8f07054c1ad47538cca1cfa0f2c5c703c91d463c387908e871e742d0473f90661c0239ac42907821152391c4290782115a1a4c43706911a263138fd48b73164c25f851c8a3f19b4380451d8e021f2c26e450182b20722260c751107912c618684a3885611621d7c6a70dfd0d260788fbc81730f4c18a80b8868b03c417f42f98c3e08e216bc7890f990b563ee883c854713142bb42a181c2072a147c2c7052e194a0f2c5d50ca505ae027820e82c7089c17d41418bf6084209fc211041e170c006823a827b160c0e5412f80fa3d4a093c5fb008a084a069d021066e0eba004c7cf0011023e03a8ee88017185c1104009811e04fc0058cdb0012015c02d805d00be35a471f8f7f1d5d002600482a31d5d02fe097833080133b240058cdb0c1a125c0048033005e3a8c69f80d31d9218340058cdb092e00240198ea3005e34fc093848102d6387c40088070cf60a3c05f41278016336c76484970c1a1eec40380d382d6387c76481411c2a058a05fc2f91d7d00260b58e1f017e002416a8e3e80133b240058cdb092e05ac70f82a10e6a002433d80bf02821f9c0698e8e80133b24306800b19b6125c0b58e1f05421cd477c84811ad219ec16b8e3f1f4a1cdc3a187530e721d947f38807051e002474780bf01a709ac7354009828219ec71f8bbb06c6023c03a800b19b63b2424b860d02d6387c05f80e7027e313c1cc8e15050e3b447d8860319f6049c0e78de10202002469f804f06aa085c15782b70d11002621181e5073604f40048eeb01a5049e0478075017e050400f8011024e04b44128d3f06220d1410b42d782d6387c05f82d584b639aa147c51902d6387c05f800b19b60b5416b8d69051e0974260428f82d6387c005828f017e050471f828717760d8c0d4834885af02fc0a0800b19b606440af8e8f1776097471f42d58282023c03b80751c7e35a40af8bba854305040058cdb012a39ac147d031017d05ae7648141011e039c09f865f0016336c6258c4d00620a8c757805f092e05ac03b8e3f051e0a8404a428f8bd200c439b87351ebe19ec38981fd1f4a1034146828e8543023c03a8fdb1ad105ae0058cdb1d920a8c75784970c1a017c0188141011e0b5467d816b1c7e0a843b3876d0cf63be47f38bbb09020b040498519030a057c07c8e171ad105ae0058cdb0282125c7358031017e098c747816b20220b020b5c5e9028205aa16ac08f1f7204fa160c095000a025a151c08f027e01e416042a19d92002c66d803102821c4c15082a30bd207f409f808f01ce197c6258c4d00ba0a3c3ba8fe70e7d0a3e307805d1f4a128c5df40bf8282023c073813f0cbe002c66d8c4b189a07e471f805d017e387c018828f05ae01e425880930e6e1cd47af867b0a3a39ac8128cfb05aa3b2430785e90e263e945df81fd05460a84251c3250846140216ac13f011e0b5c16a84a31d7d147609f851d011d12c609f808f096214761798e6a8963023c16b80f900f2002c66d80f70182401c67d42d78962002c66d80bf1c3e00c40a0851f0ece365c14f851d01f204fc16b808e8a3f147407c8eaf027e023c0fc8e3f0c2e002c66d805d028219ec11082d31d7e19e421d859d0e1e16d4274451d9d5e12c409f808f03f238fc30b828f0016336c05f8e1f006201740a080e70cbe312c62680930e6e1cd47af867b1b2e07f45dd8221081a0c94211828d0a030fbc3c182e0896302fc70f85e91d9217c47e8448b8b2a1c3a1d9c0f909cd0b5e73582f306350a3e047813f0016336c24882d51d5e125c1478ec885ab01e43bb428f827e186424540bf827e002c66d80bf051e12443bb8eaf092e3b2430c85fb0c850a3e05f813f051e3abc160c6230eee150c7a1428f85820a3c16b42c18016336c1608d3f005e0a3c76485fb027e023c0fc8e3f00ba05047478197012a1cdc3a982d50022049c10a8345866604f216ac13f011e07e471f86170016)))) (q (q (q (ReplayFast.packedGroup 6 0x44f665a90e11c5944ce0ae8d0ea25b038c163512b8d7e06041c8510b82ba075a0acc58502b13dce222879f1dca147a3a3c327041a13fc37a874687d310741d1844285b70b6c1f4837092bb25741d683a313b525764cc83a112b9206640c86989e0b0bcc0414eeb8b3a10ec885480d865204b41ab47cf87462b523bdd13315a91b0e3618f6c8ce31644850409f8ce2108447388eb082e053404f8a41081644ec1e8880d064e1f3c1ab869d0d3607d43bd8a8d086208d437b85cd1ee51dee1468eeb0ef60a9a406c671013e29042058ad508421114895879e813f0f440a69129082e23ac473809f064e44b23a3c32709fe10c437b8234813f0f440a6841711d6239c33886f901f22b5438d8f0503fe0d5c1fc83ff06521d1c54683031cce3c4c27680db01c6190404f80288e8f23ac473866522561d1c40686810c9e0b3c06680db01c6041401480e702e2074a895cee5075e15145834f0595aa0f4407c8a05074213a47444eeb8f02429c10c8eea82a71a7c0a9835c8ce303e43388a4115f61964388c4e90ca2372a338d12b161623ac47390c50872449c1e886710d3a4494782467188721c44195c6710cde0caa895d12b161544ee0688afaa27308141ab513789d2369a3fbc43b0b3a313c3fb90daa26b0c7c6c950c58de62c2a859c47f15e10b8652082e1218a42ca170ca8d05c22902899ca0504362a32898c65f0d46436a28fc5930a3d447e21d859d223d06c60d881d69e0b440c782512f83e643ea77fc415086e3e2c77f80db01c615942b587ab224e00a2896c43302e60e4435a82978dee0a5a106c415041a1a741ac436d86da0b72398c731020d1ed60b887b4a25710ec2ce80f9223d434621d90d0a253083434e835ca24f0ca4781471188761bcc78183290526167423790db0d8e4494881871103b5440e07a9102a24b082c0a8835ca2470a040388288a243039c687511fa2363e2a88ec6850f65446e0ec80c120f5446603d823aa22f16746855115880a0764889c0c720f544460a381550051443e0bf81d6a21b060c0eb47f78d621fdc03b8d0ea2171fdc03b8f04a07f170c81f510980f6076a170c28d05c10a5e14b840485170a2c202510784360e84712510587fe0fd47b9409f8452027c142510381e600a2880c14500513c3e0eb8f0f03051ece3d9803ca1ff00bc7a3c19704aa2042444c35906b6013c1094887910e22242ef47119e8e1c4418040838d72020a87ec46f0da2436a87dc32900510cae20a8f031e320cac2ef47318e621e9a87bc2fd21ee0bfa87ac1c921ea072a7b9cf191ee6101287cc59d03ae0e0c7b650f1883e43c287bc077103543d602480e4a1e7072c0e480491f51340e68189e714d62af47dc821b1b0543c620e8a5ca1df0cac20246bd8d7a0d7a876c4051e320a5c2ef50eb80f61fda83dc1d703b201d407b4e39a0f638e2874c415067e112a873c01f030543963fd81fca1c731ec6c190e180e208da86fc4e91ccd43762748dd2a1b7167421d8f6c82b305640e650d98ce2177a86bc0e9020d42de2c290b6a1ab1b8c85450d38e66110a868c0e71e09433e35d90a8a19b1ccc22250cb886e0c02395c04b0e550b8607482e08a03105c28050c98cbe0b72863c3ad07b908d62ef86b5046a0e3a35ec3ff059d1ad635a86bd0bbd43163c0879ea187105c0e450c181a240623a9c4270ea53fce12e8ff288e31bbc23849958be62652855c60108e54286213851ea13710b485550578b123c22801c5e520ad3fd62f8909a8fbb164c80147cf882e1f72160c02d05811bc620a87ce86f704cc1bd412b837a04aa343c6f10d0d121e0c58486875f10941d74cfd80e642821a9c26719f9002e035800a807b00f41a942a188320a82280c5850a0138460288e109aeb09ac7fa47e980fa35d2034c0690fd142fe2168fbca17b104c223406180a60182093c275024d208e03f882292e7014c4b950bb885a401a85cc57d0b4d336e2c68cdaa16f07240e580c102913ede1138fb6875f16441d750b58b2a10d438750b3881610fa858c80320ad42be0708f8a8dfb15ac0e6455f8d760e421b6cee50e021bf42af836d0f3135262ce843b1eda0f140b98d491a1d42b60f085a8a1570c4c22c47278b4a1c9c37f41638862058a854c59d08761c3a2b1c4bf0afe158a853c173214b10cc1c646b38d6e1aca687c43b1a1d0f86038826501650dde022826d1f110dd61bb83e106e927b64f681d6a017163c277900b0a49428e01885e910213e9602e8fa4a1431294841509f80de04b40d38182a13b188c339509b867607f282fc5fd20bd4266135835aa12f0d9c1114f93803a3e4a7f4cfc1032e3fa43b64fc18be63f020b3c7672076059a84ac5e71e39424e24d8cf0a123126c003508d80964232837c0531f111ece3d9906ea11f069c057508d8bfe0b14109508b8c4219da7c4c2bb1f1122ee30188baa1131ba41ad50878bf609bc32147698ed22532841c119008202ca7c3cf871b2d42061228092a0f7091c00150778b92175c32b4cfd8c3e33f283ac6bf072141c60cb8335130941b62688448a047013c81150658a324172831c6190ce53bee7f388071df5417e256850f08e5417602f84808c8f191c7c650578c1618e282ac5fd095a11da828c33706d22262825c5cd0cb541262508776a08b132c24c8f1ca06b14641b1805b031240d2821c5330721) (ReplayFast.packedGroup 6 0x40440b98c9f214d0b7e17183e305bd45b62fd82caa06340c43f2516b82da0cc2746c2531d19127e029849ea2d301b407b439d873a2a5c1d38abc873b0e741d08aa0a27b004400c80aea1b310846255099a1320d7a337c66f21b1095e170825701c944ee0be8d0ea26f17a40fe50e586b6013c1ac4c89808609fa170c017001a039213cc04107c1027e17080f9013e322413c91351e0e0bcc8a44c898796027a0cdc43722d1027e1708437033629046448ae908163b74585859d0f5644ec04f90e515a9027e6448ae9013e26c407c83a3226d44ee6448ae9013e26c40cd8a4101f2281468183ad18fa3f6c89d8ce699130b8421b843d081e115c79d82e1081e10dc22a830911d6239c0cd80f91616198c8b5842515aa0c9c751913d1f0a340c11a8c88a2d72c2c33185930336290439f865115f5267620b899c991322241ad83591e4a013c0578c88a2d3435c07a806f03a5455e8ab804506ad43961138696933b053439d8f8a84f30b84169819b066603e438d91470642098c13c827704d609046c88ddb191a36047d285e9006243924aec95d157a26741d289e6a27b10c40b990a705d644f41725167883a10fa751c17d1d45458e38d8e50a2b707c40f782fc99e739246fd82a519e5455e1ab9165042544ae2ff86548e071a9c3814235864e1a7434d82349f0b1bdc7c250ef82fa05e40145005876201ec17d4c798dea43ba1e6c04900960d721d8c2ff05f6189440d42e185c20eec895819b05c203e4802912b079a0b841e783b098ef321463c824718ed44e621d911aa1c7003407b43b19a061dec87140c7818e0ec2681d15713610f36170819b01f2027c1e683171a0544ae1e582e0a243057489050c9882e055489c4e2988161112170c19b01f244ac54682e1063a2904574828d013e107c205844513621e7c3c0859d087643247148ad4a1931aec34b8f6d04324322170d12b0e2e0b82895ca8d2256066c520512b8fba2c2a785c69102723c2a709c4332255235646988d500511f3e2c886a7075e13bc0af8e128e77459439d835685c3456c867916322b2027c8ad819b08de197c87889b10f9e0b828b2c3570c060d6a8b1d15915d1458632c8d9ca2bf01f40c1515d884e03a43368593097e3dfa12cc43304b11dae193876aa2b7066c8ac80f922a1456620b91429ddf164c77751578112281231fc63f05090db6213878106d9455638b90cea2a701b40575151863a451e38d8da2a24710b40ec4ca58b3606040ed4ca184a2389a64fcca50721323e64f8c8f04a2328215fc0db057e448c0144e298746364a6ffc59d1e19186630c8e289bdf03a40824d0394d603a46814c4d9bde37fc6268cae9bdf451c12682531bdd14762c9851ca29f39bc6278e2ca29b03e489b514b864e10c4202514989d236628a3cc91048e32728a2c5d10bae19ca8a1c42d08ad45063128674a27f15bc06d80caa27b15c40ed513588de1b4c86d51339b220da46d851298926332288ac1d700ea0762874c41502aa038c0e250d7815e3f6c02181c4a18b3eac0e94fdb808202ba7eccb2717c609545f54fa384a22652714c61b1ed937e602080b08dfb105487482b906961bf267dcc07188a09445e54ca58c5201dc11d48e980da3eaa472c8e5049e09246b648e598f2090c63b4343868610123fbcf6f1f451de671a8ca5049e37e2386c415041605541ab46b584360e9464f4697864e1aec1c7420d80de060a0cdc19b15d20f2c10646338e96041a195c78f06e90c8e03d882a8517313c7ed870c84af00440c1420d8336083457484151f41083620a819b15d210b41918327052e095c47588e7060a404c5468b0706562c2c21386650b22083435a90a107220e3c41d817d043220ac3c382dd17520a2a195c32303362ba41828327085a105407c86f30b3a4452191c19b15d2095c191842d082a0cac22a44c380e2206a195cae9085a0c143bd8f3b065608dc7dc807b03a50cae5468b0b0cca19e46c64323885a105422b4291861e3b8a12bc19b15d20c3c2168ee28337066c1e7843d033623ac473809f1362105412b83a315aa0c9c378820d0d3610cc14b85df0d6a08bc1c7425982fa33ea12bc43d07ba1e7c3c08257151a107c0cd81ff11d6239c04f89b1082a0a4419386f1041a0d5c34d8155028e0964040808b15e219041428219045a08bc7cc80290bbe036c26186f701961014073843505c619945854291887a0f743cf8ee504ae2a3420f819b03fe027c4d882590102022c5788641050a3bac6258b0a84b30f743d2874b04ae435c5464257833610f404f89b10606364c47588e707461d1c56a419b8646066c546841f087a027c4d88a05075a0f743cf87a50f021de407c831f151a26c4502808911d2239419983bb0ef6095c12c86330bd20a4438d913c85231fdc6d186d30dba38ac86d8e290d0a197c34b82dd102a0a4438f419b887a027c4d88a05075a0f743cf8ee506460eec56a841d189610f404f89b1140a0eb41ee87a3010e1e943a5808911d6239c20a90c5161610e4893819b1fb20422191c43d013e26c450283ad07ba03e489a913f087a23ac473874715aa10743d180870f4a1d2c3cf878d013e26c41d68089218a2c2c21c8f03224e0c8c0cd9129020e039c687815d06e61a8c86d84390655066e09c81550336440c8995135936228141d6843d226944fe37c871b1b61)) (q (ReplayFast.packedGroup 6 0x124c7e251d986721eca8ebc453063135b663b8253049a35b28eac4d122cd474e3328470a3a3165c21681d69e07105478182970ced413e0378043209d1de63bc82490486326a8e7c2431c59473603680b0a10300c48404091805a040404844c386c6130a8e5cd711b0a091463e51c98b76208c1c64a1789960a9450b51c78236374a6fbcdf7193232fc1218ca29bef471c12782491bed471e70382451c65471632889bca21f10b4887517f864a45fa3c1c32707721e0a71fc30f082238fa8e1c4370b3a3c1c0eb816d220547063318449237f1a048dec80f0fe53b262108ec8a37713442d451b98736110230ec61d1fa9395672a8499092e394a34bc3bb0d2d428e12990a284f3045c13c451f884e147a7fac03b1fe9426e208909a8ec301ac3b04e1780ea385a3c9c0750f251a3e31e868ea36f1094529445b8a6a46da105c421083e10745304055841601520a9c3d102a505be0f7845a828b05140b751b780fa123273fc62b0bbd32e665b84931971395672a84951cb139e673c84951cfd1af635e8474a36b32bc6548493195546ce2d484d107b946b600f801101c933a62658ce8a29f07b48a7485983c621628d1c42108e146662be89f89f2b103c7ca4159882e05628b1d1110391453e0f882c895bb15f42bd8adc879b0f347d4416f89ee05ba49bc57d0af624da7a8cf511b91450e003847311e218041ae513d8bee17ec1ac46bd80a61af2468c57d0af62342393c58d0e4d44b620b8155009a0712656ccad1b31440620b912f06b60d640f69110a1f707b40f78284a1db107468049ed8c521ac44f64df583da37d2194c5cb0bb2196a0b7c32902dd412e2e1904a9ea3320c24c8db49c6315f449d4e27882a43b2702c049220137d60f7827e8bfb35c41528daa82a317f4239405582a20152516c4cb1459325e03980450165324e37983271ea1323e64b8df11926091c1298c8e9be3325c12a824b191d324e649824d1be1325e64b8df50486093c6474df59c62091465e4c979c0a37d41248c968d7b105402680510d79327687d8e251c4e095464e50fba1f632bc1258ca6a1f709341248e46a1cf102c44550e38afa2b7a86fc41721173c6487d84049c5f086c71750158afa15ec57a4fe98ace04da768c3ad0746240a744c79d0b511cc639883dc9a07005c873485983be216267bc58505410e0e1c18f5a87df0c941f74b939f8e05ac0e247f780663fa231fc58503950dc61b890de878f0804896437186e203e41e38ed1078e0dc421d859d0de603e43fb8d0b1a06075c8ba8eeb08322e4c475863e99eb038c0a581c48c7f45d421d859d03ae3c1c23790a90c7e33dc1c347f786e210ec2ce86f30fee44540eb8b93187310ec8678fef03052e4e20c8133025a40540e247f7878e0dc407c8d02870f0e1c61c47a9883a2e4a1e3c371215211bc310843b0b3a03e420991431e0e44548ba8383078e1ea437e87f6870742a42099143087616740eb8383222a3c1c23786f3187210140639015038a3fbc0d44cad99ea32b267bd0a908de18842ce843b222a3c1c20a81ff0fed1ace67b8101197518fe1ec843b0de63c6414b84051d121acc15780a50c7d3e7e00790e29dff44f41064ed1a2ea0c7a744d1032115340e8ba831c987304cc346c68d06611ea68ba831a86e30dc4585439d8b2603a48d143718dde46b407c8371073a0e6457481dd084226c43d48f4515f62c0c2bf8d03086e401c2748593189612fc5838c39106e13bc3924d03951a19941e283d9063e1dec8a747a988422904251c40b1d910e761b880f9094623ac4738ae908423e7c76891971a063bfc2748a051d121ea41ce4f9f86e22ba42108a8d0cca2bec07485b89a070c0c86f47a98cc605cc8088d0322c639bc0fc8e2d0f520e4a681c66305d60bcc72183931d261ea612586a31e451d463d483ae89470dc48d68ae903ba26c21b8cd032366128c5468665073210442168459061e0f0456a877b0ea20dc41eb89b08ea32b54192919886e3109c7cf8b070b36075c0ec815d01ce0dc43a882dea367340c20891429ddb3bb416f4d03a366340a798c42d1e61340e20991431a0646661e58ab49a0703e48cc84131eb60c6c0cd9143073210b41e089b11a062b5419286631f3e2c1c2cd81d905e613a4668510f8b36443a8d9c42d1fad46c602081baa35f13a466751ad81f2437286fc0f921bd1c0e2128702a3570b6471651a1865a46828d4cee521b1469e0268fa88d17189c34551a5851a45721f7c28d081a0fba7adc4131eb5468e3368790a3430f0c7db519f801e007c0ad519d8cf218b28cdc54309d94666209842d07aa115a8cbcafb0ca22902818c1af03ad2e4e1cd90308f332e4c3cc51958bfe194a8c9c01f003203da8c8c6bb1ed945f6687917d07250dce1cf8372a31f1d2c6f74f9f884a1c0c353815f1f3d456e21b85d30bb219cc8ad5059a0b209fa8c6c5d30bb219ca381c5910e05462e2048edca3130294144517d81ce45f28c3c1ed03de0a028c2c665230719e473747df885a1f7a8c0c6630cce2a3a8bfc15f1a9145f610c82de8e9b1d341ee517b8d4645e61e1838ea2ef1244275517588de0bcc78346c3886a1b0a8b9c61d0bbd32962198ca4a2e3190414342f785ee058a387c4350d761c5c38742f787fe3eda063c2f7018d45be3ee8a409a9310943538f9f075d327e35d8d4885c7) (ReplayFast.packedGroup 6 0x457a160c1970fea1ffc62083331fe1081e120920b00b206f45eb812b04e247ac6218f970eea3f9c02e847d040e30448f280330581081e0de80590256482c138828717ae47ac23e86f323d218b410383030cf1081e62189730666081c3ff42c1812a081e0cc8ba2837b18f40f685fb010a09bc095920b0dee1bd48f485df037a2f9a0dfc6e3185106f61fe8401037a125436a838f17e6190445583690dc62f820dec6e3183504ae02c8271166209bc59340858dee1bd4232917280b3482c5ac82710c5e0a1c2978059164a2cac0428b2d0a6a01f4138920f1e8502ee02582b9021a3ea2042c2710482476c2f3849300d6202c59c845f0c1e07ac586815d0dda1bcc4018801100e3cdc33d8ef904422efc24082d306c60d9428c858f0a622cd426b84d30cd62c6c59787fd00ea409408a882509e22c6405d80390e523cd478e857f0ac61f84095803d0d0d016629782710c5e0a1c9058b5902ba0904376805908c2183402f8497010a00cc2f391db1022200c400880703323cdc33d8ef9203e3c74240857f09de12fc2c781bd0fc21cb42938f97171d06f60de81bf162207ac3944085892e18345e882071832021424b805f0c1a1bcc40088070cf63be47f38221177e120416983630a3214c460a84d716ba01d48128b491732066416042079f2e3e0c10340598a5e2d6402c8c0d0f72303a103c60f010b19f484b8c1280b3482c5ac82410bce126402c865b040e3cdc401863902d2479c0428bde840f09045ac920b00b2196c24c85e7203e13ec29c8fe7100e18e40b485bf17ba081c8ec8b688a7309045ac920b00b2196c24c881d102614e45ee803d16d114e624c85e70dea1bcc02e82230a560d8c0cb853916e120762f38499203e13ec1208b592416016432d812d040e0174111852b06c606140cc8b9b0a6a457a103c12d009e1bdc2ba85710ad607b45e98bdf08ca16ec3458551040e056a32dc4990bce0ff420086a30c160e3c31c880310023cdc33d8f9717a62f7403e803d16d214d409681ab0305016624c85e70066090437b86f50c0620743058639100620044038f370cf63f9c80f8f9709f61a8410281ff06aa196c5b48bd9032e411404a80971686016407c8fa916ad207630184990bce1bdc2ba86f50ae215ac0f6881d08ca177c34586070c72200c4038f371fce407c40984fb06aa1a8240ec6cb184d204e5ef8b7d00ba1d860cb852a8a5f2d6c40e849724160904297876110262f7436d8be0902747a43108bdf0c0e179470a86851006205c4098611095a2f52409c4fb0a221a6419c8b688ec311f48f4862f0c5a1b2c5ee85e517aa12b48198611168614440168e3716d114be40e8b5b23d209c4317828724162d6429786210a6e1b2c8f4860704820fdc2008761213225cc15d82b906222d4c59f8813030a2cf2409c4970cce204a59fc02d005e2cfa5a9cc531d9e2de259ec49709ae384470a8801100e385c7f38b53167a065c1604e118cfe31223b0c497025a06ac2888611095a30cc61a84d70bca2d8403a87608a5f2d6c40e849700be11f48f4860704e218bc143920b04821bcc3168e112046316c2978e14a0471b6c62f4e11892e017c379880b0bc6179484b867918920c0c4b9902306662ddc0cb87fe903b2d6c138862f050e482c592881d0db62cea40ec06b23d209c41208b370bca484430884fb0a222c7419c8e1116720264342881ca42312b45974e118c4238425add1e904e218bc1438b5b165a483e3118e11a3fe2cd25add20b04e218bc143849ba3d2425c24d8bd3184201742f1867f18461884613880b09221844288850f16e21fd4612449ba3d2181423186f70aea15c42b581ed0d16188c24d8c550cfe002224dd1e90c46126c6238bdb0bc6017440584910c2238442878b790fea314a24dc46b0cfe4814616849b0c2238442878b770fea31225a3c49700ba1bcc40088070cf63be47f3822109020b4c28c86791802135c5ad8075022a385c812818505822d1a297c8010cf614ba905c271241e0a1c5fe920b0de6301c5fd85b50e360c2433c520f84de2f8a906c66314ed482e600867f212e2ffa904c4990c71411601685e32089481e2658f1ca40b2f545e8909117a5480e02e880aa12f1bdc84b52018dee1bcc84e51ff8dee19fc5999097857644aa295c4990a552e2602e84650dee1bd437981ed23d2177c2f091ff240247f484b8b88a4031bd43799200a3ff1bd437991ff240347f462151ff8dea1bcc24c8c1923fb14cc36251fb892e126460641618bce05828fccc1b092a2cea708c6051c2109c61388b58a3db1c6c375427184e212448f691f38a6a04ba8f6c27123da1244022883523e647d48fbcc1d0926303a8fac57107fa47c28f9c491008a181423b51f1822607628f6c27504da2faa138c27504da09c45f54b598ae20ff40eb42718482097c136827116b247b229cc6270a721b128f7c57107fa07625acc67b179a2f8c79e8b8116b22fcc1b48bbb17ce3bd62548ef496b319ec5f18f3d170219ec37983950a6e06bc5f3800b17760b4c1b1853117de135c5ac8be90226385a8f6c26d04be09d4120880117d62f343078e1517e218e42f38ffd17c947ae3688c44a3d31bdc37a81ed08c618142ef51e78c1a183c5e951e5983e304424a8b30a3c7179c2f28c16a3c301c4022825f0165477e681907aa3bb194449d51db8bce))) (q (q (ReplayFast.packedGroup 6 0x419410344f190be1ff225cc14500c200b461e8c1318921a145f68c510dce2ffc5d291d916ee0e5c8ff849b896e06d4242c11d016d0e5e12a803303322042103c6a307fa100403484d7170a2d8c03a81ab025a060c881823b071d051625a8144837f09247cb414589ce00b42fd907323de04545f791ef00c21bcc33380f12419049e01684b9024e051405b854f09d5051620183f7040d04ae5978495181d0186030812b005a127c24886111f660e5a095c061025606fc03081450dc647e21cbc3f708021a7c844406180c205140958491000e4792030c12b028a0e2c24886110a8e01821c5d1fb165a124c59543559736125c590406180c204ac0a29177044909c684b8454844b2cbc24b8c1c80c305142b883fd044a125c2498b2b00c22cba112c12b028a15c41fe8b2d183a1264606806180c204540ec420782320474166414587fa05140368571037b01bc0ed4061805a06f40304145808a04ac01681450b92085424880b50166118c8fa849107ee10048fb838b0dbe30aa0a2c02d092201140598145003e02d41fb840103da41a40dc82071a7e1cec1074207805a011424880b50aea100c0598145037241a437b83f70802032c088822522ae459432982cc828b00b40228491080215cc0f682068257124401684030aea10042b981ed08ca04ac1aa8045192e01cc0a281170222032c103c20700510516248812b06aa00b40228073016a325c23284030aea07b45f48cfd0226032c0148225028a34aa112c02d08060fdc10782150bfe0b32103cfe520d204da095c225010a12440958007182104ae1128491040e18dc232847d005a1bdc2ba85710ad607b41cb8605093e47a430882710d160ccc31184fb240a04ac6198c550a1e314c3428699102a19ec7fb87b9170d04ae0f6860504e211f4016867f025641bc24d8c510dce2ffa1cbd201182a19fc1b2cc13212e2f92103c22508fa124410391e30db6306a103c02d093e184434f820686ab08945959091165d089623286f7080615d437a857107fa15ac379840103da117c1aa85e709320d94138868b0bbe181c31184f100ae01f403c8073090a2c7c1cb830116362c9459c8b3506de0b640f58a5b14c2089433486a520f113c61aa849903da0d9424884f10dea1bdc23285df0c462cd48ff8b2689e307b4232802d080615d42008573008a325c1098fe520d204dc0148d3f019604440898be8871741a40dc835a86cb0d5424c84910c0617fc2e185e708be0ff420083611c32015c03e807f00e62c7c5928b33166e2c6c3079201166a191416c836516721b5c1c6826086cb07ac342836f0b821dbc1124355810a12441aa8b3100e63864016808506aa2cc42488073008a325c23284030aea10042b981ed04263f948348137005234fc6f08bea810b07b42fd808486ab117c248802d18560d5437086d71882310c2f786850f722e1402d836520a62f5c1b7861524020e2c03c8f5317d604542a084ea87172d8c5eb81eb08060ff43798c3f06020b641128a610ee219a43fe43658dae0ff42009001072d0d5624887b917fa00b41fe8401170a01645eb838d06ce092401689dc84c31bd4379862723f901668299043104500b6016805904c2096c5f3434d80b60644295426183da00b413885ff0c56096c1308beb17da1bdc379867f0ce62fba160cc411822310c5ba868523b109c637b86f508ca39fa02cc27100b200b412d8b2684bb14dc1604059805a096c130805917d505868f58c4281231bdc37987ae80b300b412d82410c1a125c02c8605012219f4095c6f70ca62fb2048c12b005a016424b805f04b6201c7f38be920662e545a28199012104ae016825d04b62f8a02cc02d04ba096c5f18059092e183412086ed069a00cc1aa8b1502c2065c09543558bce00cc120836506aa204401984970c1a1bb40cb8b0f0257476c40188011e6e3be4095909520ba15fc2778507097e163c3e843658c061bd435084fb23b63cbc095434d805a096c5f242c18dea1bcc314838b0d8909ce3658c1880b300b412d8be5048200b412e849700be096c3a088071fce14ac5f1802d04b606645ca402d80b209ac0168bcc8413124c01e402d84e20164135802d164d04ae2f38499203d00b602c826b005a2fa41e78208805b0164370802d0cf62004095860f04d6478c120920917c900b6095805904d600b424c83cf17ca2fa4104c973037b014c20183f70379081e2f28c3521223092016c24100b209ac095802d0c1e01745f280330bce081c5f886390bce200c4038f371fce407c01e852b09f62dac0c2804f0696056c0968b81031a2e52103c5e70dea0d3430186a109f63cd4101cf2f02d100b6095805904e609ac12086f70aea15c42b581ed08c6181401682030d162fcc8018bf10dba2fd2101c02d23d23e941698be70e822fc43668202805b2fa44038fe700ba00b48198b4502022e52016c093005a40cc5a242038de646720ded03320aa0b32095c05904e609ac5f5405984e20ff42008b592416016409581bd050e2f5c8f5838f1886081c60f820300a608241b282c116e90826379830f093a1844287854723d9080e23291eb18860da437b86f50de607b4608820904060aec15c83030bbe30f45a786230996295c61f86651595082603e8c430dea0d945ba87f505823104008820504121a842a5853f03050d9609685350356) (ReplayFast.packedGroup 6 0x2fa45978df317a905864fc8aef04aa12a459740fd8dee44aa05dc6e7187502466078061005a012c7e382130666180c61a809106962dcc3d98685186e1b4c61d4091807230740428c2b005a012c1098603186a42346168c0f1626018437686f317f60b344f98a0913f212a42a685510a92131c2648543165e28144af89fd140216340c884fd210a149201cc02d012203f401c8161169a012c1098be90de602ec5b084d7069b3c9461942cd805a012c1098fc707ee10045fd916504aa2cbc5f4814d0699058604881610a4e11f4615845d01fa00e4616802d0dee1bcc166816b06962fec1258bd517d219fc25c8c32859b132c61a856b0ae62dcc28b850315e903f684b8be88073024423e8c2b185a00e406ac67f186500e604880390a622d3201cc091185a0a7c293847d1856179c0b080610dee100c1fb86f3019a00e42658273059a1ec425c874517aa09341258b2f17f614bc5b080bd01aa03f45d0445d8dee1bcc5f49097185a19fc61984b917aa09341258b2f08ba2fea298c2b917d114be02281b90ee5149e0488c0e82c30244607816108fb0244293416182c204e4048802d0ad615cc23e86030a2e30d428189fc88fb0244615852f0bd60244030802d0a621cac5a6847d04e514c60488be88a5f024437b84d3a32a30b223ecf371006476a1a6c2b9022e3f2a0b0c02d02c2013c048847d00c20d342698b4d0a4e12f44f584cb185a3e245f444d38122134c5f445278dc630ea269c09108fa0184016872b0bf612f44f9434d82c2013c048802d17d20d345a682b9022e083c0a68fca869b02440b0823f185a00b47788c350bde0184265827313d63cdc40184bb23b630aa139c039240d08fe37b9194840f413c0eb41bd80da06f20b0c09116e5051608c81ca8123058413984b7040e05142f284d30122018437686d1162e3064602823f1672476c4018801100e3cdc77c8fe7069909ce0a284d301220184016816113e61b4411fcc0504aa0c8c59c4161840e05142f284d3180e306c5d78397005a15c41fe823f16750516048814502c1081e0488145040e31043658c42840f024410385e704e6478a103c4d30122018401686ed0ae20ff429388031002201c79b8ef91fce14bc6018b15182e081c1a6823f166d0d363068033203e0d3482e8f1d09de163c25f857f0fb114be269809100c200b40f686031de214bc2988c1917ee2dbc29c84b7165600be02f802f032e025229cc67b0dee1bd4379887113ea177c314862117a23054336800a8a6300b4778857107fa1b2c6028b7d0a6208fc59c45278c1a134c03085270a5e18e2298c05f0ec114be26980910a5e1b2c602452f84aa0c8c3658b388a4f01846018639040f09541258b3717ba081c5f844d381221b5c3738c5e84e3134c3cd4207896e04748f0409180c21bdc379820704e202442938c150db61b9c8f187af0a71149e13886e7012209c4103861300c20fdc2b883fd0de60c8c29785b50e3611542788527179e2ca412681d7168e476a293c5e70a4e14c4592452f8bce158a191c57107fa00b411fc32303ad02462978271040e1a8c0a2847d00c200b42b883fd080215cc61f86e717fa02441918b850a760e4411f409197fa1a8c1fe8401166202445eb85c1871e09246e0452f84e2081c3518145005a0ff420084b70dce14bc61f8b3117fa02445eb838f049216fe1b489dc8a5f09c437386f3096e1b6c10386f723c614bc2df87af182916fe37b86f30f5e158e59a8c01072e2ea2297c2710db6478c37384b7040e018429c852f1f5e30042938bda8a732f442938bf68a5f0b4c2978b25179e14c61cb8b8e8a5f149c5948fa5049a19ec40091da8a4f01ac40544f18dee1bcc25cc2ed22810d962f385e306c9126e07c854d09d10c8e02284b71fc909c61038145188a316460d8bf504e231443798f250bce0184016849b0e562d4426590950f5a3cdc77c880300d23f145c584b909e20c8c5f044f1849609346038b3b023a06b225cc6f70dea00540228f8d167609345f0449b805a00ac01c821305722d42138d09717e9081e10382710cfe2fd484b8c508583013c8134271840e1bcc2da86db0e361b9c13882c088c32ffc12a8b328583478c33f84b8840f1a8c0a282070b8601840168c450db61b9c5fe82c1009e084c29386e70de616d438d83f707fa115461e86e717fa1bcc2da871b182200b4189849b05722e8c2758b31169e06640808551099623e2138c3f707fa09c2103c145005a1bdc37a81ed040e177c7c980150426118427886db188913c633f86e1005a3bc40a285310a5e13c484b82b918262ffc5bb8b3f0bce3d1a298c015096e02cc36d811d17e913c6016856288c300b40f686f50dee177c00a82151f2605141fb840108c219fc298853906b613c42b1cb33212e14ba29cc67f06660d2c8f180610a7114c603091e30cfe0ccc298834b0a7312e484b8b6b17ca44745f84531805a0514040852f212e478c25c452f8de63f64331887c88c300b400a82150666084c0308c1118821a143d98b7509e21184598452b987a149e84b8bea89e312dc0da80b488c31bcc6228beb0b6a1c6c18982b917462d3c080884c840f184c351814508c20184016857107fa07b42f085c90bfe180c25c867f0c8a31046228beb0d0a1b9c5fe8ba30582013c24d8b310332081c3db84f10a0f06ac0eb42078c26)) (q (ReplayFast.packedGroup 6 0x5423186570d4a12f42338003042609b47318e610a663992233c46308ca1a942eb85c90cae191434f8ea71d363acc37386db1d06119c75e46af8ca21d4a352c6e30d3f175c2e486570c8a3b0234bc4270cda03a428e468b802a008c08780e488cf0cdc7d141b78e32160c0db412b825630720dbc1b70b2e16da0dbc5470b92176c2d681b70dc2456435041b7836e119a343ce25048e391a33ec54d11d519ae1df81d08cd3108421288a88cc31094238465b998e198466545eb81e21aba299d145087616742998027003a075c32d85ea8a67451429985b30bd519862498cd68cb7153c61c4645911a194446c46379b6a33a46e5462da37e16a2313c38b23c90d9618283648bf7104c22a45eb91d61296013801d0bf6167421d84a50e2e17aa252c8c1087616742fd8027003a189c31684a521b61aec886462d8bae174487e862d0cee18ce0788f068c5b17ec30a85330af2189c22487f30e96167c2c28553109a3c1c232846301ce041c04084e90979189e87e8627094b17ec2eb85d110b2078478384a51081189e2a186150b3e138c31388cc8c530f0c7f0462788ca118c6da8dbd0926372225ac4b50c8511f623e846e8c0f138c6e9416188c605846dd4603885e181a2fdc5fb0bae174478384a521f917ee30a8603087616742a8859f09d6075c0d785fa8c37125c66245fb919a11fc2fd46158dc61b548544603887616742a8859f09d6151442488c903ae06bc30181e31172181e38b8fd68c0711942318dbd1b6a125464145fb88ca118c74a80fd1d4917ae61c81d68bc3119423184bf08da302c3cd45c18f821fca2d7c47f09b1158e3e285a089a31344221455f88763fba29cc57d11b10b3620982cc8a671bcc6ff45319e0e129423744d389a639e465e452f804e005420c80e119ee056c0e2452b89d2372a28bc4e91b990d7e207835e89fb10ec80344f1864e10d42af44d39972125c24c8e7488d31254642435f864e0ed41ad42cd885a3dc20b0c4651b8e05842498dda836f3c3420083fd07ee00b426981b70a0e00b45e58463183611a45bf8517059906de1af81b706b1134e2318c1b005a0fdc2008027002a13f427d850309a62dfc0ad8359005a2f2c2328c2908c6306c2e8801d07761ba41e78c45103613c44ca44fd88c6306c2f7802d1796119461486f3003a005423484fd0a2e152429f852b028a00e442d88cf1192227479b83371006301c8bf86e9115631141e18fc504a602d459d414588ca30a423183f7003a00548fc8c3b028a02c2295c02d17960fdc200833306b21ba41e79067188a2cec293c253132913f60168bcb07ee10042e8801d09a622841ac83bb0dd20f3c6228877103613c61238be089a700b45e58027002a0ccc19d815b16fd119e233846918ba15da265c8e5239513261d383dc898f10d434b44b98d46163474744a581e219da23ec6cf21b5118627788b888bb10b47a0436588563e021a6c437200d0c8e2b281c8859b140c19d88a084eb47542d442738c661fca134c6631b99058623281610dc6371a0b0c161092217442e484950dc6323436a86df0dd237b46f586431b62090413a82691b023644899803f17761fec810416188c61b8c6dd40fd893244a207dc0fb174203f46e94127862207fc16540fd8b6616bc78640fb8b6a16b42d88baf1e1902ee1be8706810b016c042409180be00c47c3408580620644127809480c339548da4059882642da01ec1291ed500e601f8f34805b00b401c85491aa100e6003802d807200f4048864f00b200b40308c1f01762cc2030c085024e2cb2016c059007a00e407e8c1f005a1b94614402d8072018431d803917f217ec04886f70dea07b42ef80fb17ce17ec01c8c0d005a1cac43a84cb169503ee01681ed0dea1bdc2fd85df002a295401380231f2600e4606824917ce2f4c244872b02de2d7c5a58307099603ec423406180c200b40b0908717cd05865fc83fd0802186c30f8c270b822f4a07ec03d0ae20ff43dc81d680b303f401e805902c200e41918b2c847f01bc84741618176480459a405981fa00f401c8059184602442f1803900c230a45f384f117a601743738bf910161b44613405981fa016490086e718b1016607e803d0122178c90084a10c5e018401683fd0802300412a81610e7a01641c68b8717b6275c1b58b8882c318ac3138bdb2406315207ec03d0cfe024205dc02d0ae20ff405d409180720244610909717cd0246042852b0dee1bcc84e8061005a0ff42008091212e0d946098c4708be03f42508161189208fc00486d70a664724130423f8de627d4435860920061a1440082038cc21c7a0b0d0970db6314207ed097005a03545998461049a2f64315875716b10356252811d192d02ee25291f1192d024611f8bec807b1bdc2698039183a021461580d5007a2fec01c8c1d010a30ac0488c0f0bce018437b86f30c460b3433a8be905720bb45a68bd5040609ca01ec039183a0214615802d007a2f5403f867f186620ac5f4403d8072307405d8c35181e00f40428c2b0de619fc1a6403d810a30ac30781eb0bce117c2328061005a1bdc2ba86f50ae215ac0f6868b0582177c61b8b730c461a1401e8edf186502ee01c8c1d010a30ac23286f70dea07b430185df0c460352048c039183a02146158061005a02445a680fd185a303c26580bb02c22fea166c2550496) (ReplayFast.packedGroup 6 0x428c622400b810a317c00581b384c230a2005cbe10c2e021462f8c07005a2f2c04e8b3b049e00c437a86f30d96317481087670cf6002c7ac8b8b00ea14dc5b286c505b2188462c408597c2015c603802d1796027459d824f00621bdc37980990ee23d7c8108c5d010a01d403e8b65185209e426b846518b2418c1424085980e00b45e5809d1676093c0188be100ae02643b88f5f204231743ba8fe71716021413c81b3185109e680791f8836715c41fe807903b5027604e8bf482ef00b45e583370d96317204ec09d036609ec622827917c2118c61d811d180e00b45e583fd0802416c5bf894d0ece19ec79e8b8b035e20d400880471836124c61483950a6a0e3c0c1409d836609ec622827917c205dc2318c07005a2f2c1fb84010032003404e807300de30a45c584930fce306c3b8900f1ebe0d644a68b7f037b14440ad41b38ae20ff40de8c3b023a0fdc2b59083036602ca13ccc3b023a0fdc2b5827907c206ce02181cc82ef30ec08e8c07005a2f2c20183f7080209040d98cfb04862dfc1ab8be1066a09e4038835316a205dc62882cf142e306a231cc3b023a301c0168bcb094a090467d824317c209e4038835302ee118a252cc3b023a301c0168bcb07ee10042528be104ca0f840218b7f06ae405a252cc3b023a301c10c85db188a09ec25245db980e00b45e585e90c1e18e440188011ebe19ec4a68f3d16fe2e2c2ebc04300de069c058452380e2099483444a588ca11c636a8c5e88cb0ff420086a3071e37020d9c241005a2f2c0d98c07049e090c59d8be100e241a20d9c241005a2f2c5fa81b31676094c3748c44836706cc2428c3a88c7306c628802d1796100c1fb8b51059e0a9451642a987fe0fd41ab427183ee0aa20a2c01501ba3252053c0a71a8e31f40c48d20814f3474633818718e1009e00a85ff0c8d00762048d68802b00744758015094a15142c5802711a211c405388e30b4246a43f640a7804e2344252858b0b421fb40a288df11b609c405388ce84e313bc232846308da11fc60485e0828b051441e879d0b16009c46885a0828b4364238412b85260d1207dc0f12021029e2a88014804f152c00a40238b221bbc277857b0b421fb477287d50dfe1bec29183e504e100762a78015825623ac07d812b11d6160c013801d002a008c2cb8f0d0a9a02c40538844804704ac4758583028a165c786854d025623ac2c180270046007400a80b1014e22c20a2c12b11d6160c013801d002a07742cb8f0d0bae02c442d80a7814e16d40a245d78cfa04ae09580231182175c25288ee8baf10842c685db0b511726772851e8b2b03c421b853385260c1c17f452f88120ea42214345886e0d120b0c6bf0c51049e2c6816e80c3166c2f54027804e23ac030812702560582093c02711d61294093447180462302093c0230e35009e2cb80610a8e009c00a85831dfa3c341fe8fbd021e042c0534061824e018407d88ea88c316543854061824e008c29788b100461294462858d0dde14cc03088b5174e15f485c84bf08e21fb43cd85490cd222dc80984608a5f1294093852f0b0e172447785d7084216942edcd430fd9175e2a488d08b93129409388cf0a7215f446345398842198c238452f824e17ac252852f0fda3b9429c90d9112d14e628f88ee8a5f162c29c85a6824f049c475812b804623040f08862824f153446640a788ca118c09540618046198c46240238bb6018401183130bae1724070852f207a194c09380a705820b2a2edc0610822008c28bc3130fbd06de2b2907a8047008c426416f9c3e4282011c1b711d612944778663004606dc29985168047008c0db88eb03be218a011c0610a6605bc2ed801d004610b47ce8061085a14cc0b785db082200740e48f3303564312335c305058d195e0448106876b0ed47bb46458b1a42822e8c42723a505be03084110a6617440b7842b060a0a4c78d866b21ed05be03085d1004e007400a80231e9638fc0b746439a2646ac73745db88560c1479444eb9b1e379416c8d0c896b038416342ad855a168a137c3090bf5018632281b704de13ac27485d70b92195425a806104de009c00e80150046047418a830d0236084c43d816f207a37dc1e5815a89d706dc13784e308261cd40308027003a13ac2a1818320c113ae25a841300c209bc01380150d1640f40ad83cb1f4112d62a4865687af09541288c9a817320b43438243194101862a8806104de06dc275406180c20c5429980b908563c6c1fa83448173018405c86e300c20f4c05483150ba2172400e801505120a1c10b88bd1e95018603083d708a60074013801500460c340b7826f023a172410985d70caa21ec3228df687af06dc47584a500c209bc08a901104de0b341eb85c90ba2176c32190bb0d8a12d437546438b92176c2a586a080c3154446685c90ba2190c137846508c6018408981af20c1195e13781b709c5119e073874e84df119c2e885c90cae190c1ea864520ee195c13782671cc51a7e2098fa084df191483b865704de09ec731426f84de118c32290771d361194753846704fe333c18a84950d3d09be32290770cae09bc73146578bae172432b864508ce11942318ea71d363acc249869f1cc6119475384631d36124c2e48027003a0054011830d062a05bc1098e3910e11a7e4638885002a008c0728fbb1089119e2eb85c908ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c721cac66d0bc22d4c6004039801606fc01683f70802148c01c827b8db60d6201cc507001606fc03581f906aa176c36d900103d200b42ba85710ad615cc22f8039176a2edc6838397164500e62b883fd08be44544f681e90a4e0e5413d860d0bf22ca46018c0504a6400c40188010bc200e460045f983d20cdc1cb8b368a4f26142fc8bf91652149c5fb45f984a2066459689951655117e317802d1f922e6c5c68b9908be26522edc3fd0802014428890470b86141c7ba8019025a3d2c36883908a0f15c41fe850686ab07e400581bf00d6400431786f30bf2188411286270b6a1c6c1aa843d0eb200b4323849717f22ee42ed8b7103321d6a323c02d16462ca458e8251032a1d6a310c3fd080201c413285bf035e11e424281768bf3002c2fc85b517d117e61fb81bf07fa11542fc45e18dee1bcc8a041f983f20bac8f741f9801606fc03590010c5e0fdc1fe86f30bc211540fc8fd90e36187e005806b0b6a08944f941f987fa06fc1fb84550bc2002c201857103f20bfc379871b0a9e03c405b41f983f207622f0c1bf00d608a42f0840307fa0bfc317802d05120fdc2b5861720b6042c0e5461787ee15ac0e445f980161bcc38d45e1802a1bd437b81ef045617842ef45f7808e11d22f0c6f31e49176e0168bf904a22ee22dfcf79072208da289cf651299118e016851308c62ed2289c02d04a2092c5d844a58736459a238cc3517f62e0c2438b7281670c0c18380b288c709441238bce88bf2e5c19b8baa872b309419b8bf886a72ab43288a1a84f72fdc19b8c1680d7002c371806a84cf010c037812d030614f40ad4261805a2f8c5d9833717e10276016809d176a2f1c19c8b66813b2dec19b833b16d901ae0358bea813305140e5406b805a2f040df8bfd00160ff4200806b1662093c04c828517ae098404e826718860e3c2df426797ae00b45e0803117fa093c2dd8b8503220d9c36380d3188109860df8bfd001601ac04c8bd7005a2f04598824f050a11943798f2313e902662b883fd03ae026429a8822813301ec0f7802d17822cc40188bfd049e307c02f809d0132061404a87371ebe408436d8c4081332ff404e8b3104c2026204ec02d17822cc4018824f0de602742da86db17461c6c6208199087a0cdc38e902084c300b41fb840104ce09848178359037b01440de4261805a2f045fe83f708020d5c1304267805a2f045fe83f7101a04b4130d07116e9026600a8b31183e017c0168bc1049e15c41fe8c110c4e1fdc5ba812d01322d3c02480290182076204cd1ef185604545d18199020223da035c1bf0ae20ff4130826700d625440ec406b805a2f045fe857107fa2f5c12182790022010c0238b7518223f043b3867b04f6083429b8c43013201ac77a8c1e84f72ff40168bc117ae090c1fe840106c60e3c5dd85bb183d09e603780b102220762133c261005a2f040df8bfd00160fdc2008b8504ce0ccc1ac8357205e010c60882790be600fc5eb824300ce07f43b3867b01321b1c621426784c200b45e081bf17fa15c41fe8267066e0cd46208b75008609ec058811103b509ee02180190a2509e61328fd284cf09840df826704ca12146154267970a2ff41fe8401071a2f5c1b38981031e2e8a130c1af16b108c602e90808407045c6a241e9805a17a42f28bc6837f1b9c00541b3805a2f141298b3482ef47dc615409d844a30aa01cc03f1ebe07f479b803903d2117c379869304062bca042c6670cc62a2a03ec6672419002e005807d1889002e00586d703660274614800b0ae215cc62f80851676125c0bb8b8b0a7614843f589ef04622f820bbc09d1852021459d849702ee00b45e58c5f036617a40df8be11f8a125c02f802d179600c43068801100e19ec77c8fe71f4a4174049851901d203e470b8b64837f00b45e585e9013a30a400586f306fe06fc118c26317e906fe24b860d13ea275c353900920b902165fa800b0372021461d41b3801600b45e5857107fa094c5fa8b3b0eba07620bbc00b0ae20ff40d8409d987602743dc8b8a813b15c41fe910a810b09dc242407d8dd2002e603809d167601f40428c45001606cc0168bcb0bd2093c01884971f8a200c7af8176801700b45e58085188a17a403e800b180e027459d824f18be182c0df90011852125c8518fc5030a06440cb880117162dfc77c812d0ebe41720dfc08518be1bac6228c07005a2f2c04e8b3b049e2f8414281bf08ca1dc424c8f5f183625348178b7e810b11c400a807d0016301c0168bcb013a2cec12780310dee10042b986df18ba40843b3867b037e2f840f7861f0d1e206a03ec07d010a30a4411862b07fa100422d9074810b005403e81ef0dee1bd40428c450c3e177c118826717e905de0bb81fc810b00b45e5809d1676301c8518199175d01f61b18c07005a2f2c04e8b3b049e00c41fe840117c20e3c1c685bb04f1002e603802d1796027459d824f00620ff4200800b06c602141308be1071a01f413ccc2917761dc47af902118ba1b240bb9137188909862b883fd00ee4422118cc07005a2f2c04e8b3b049e0fdc20085f70bf244f462e91f9066e272a042c3fd08020e3c03d83908017301c0168bcb013a2cec12786f70dea15c42b9800b00fe01ec6148b8b0322021462f853b06d614844ec8ac1046247e424b8f930bf23112042c07f18522cec0168bcb0daa) (ReplayFast.packedGroup 6 0x3384671824319cd02be000803701f20f041908ce4806f03e4002c01300420392000c0af000203444398037000a03e410ecf070036008407b4037800a000422780f9004210cc83d85650ae2161c78c8407019a3ccc01b88c30fba224a01bc8ed03de07cc210843f0f3e3b948bd86fe800b0004068844f015e03e401b80050bb2172c0f6865506420f0c2fe4037a2b610c400085cb03de07c40f680370d0e3cac17e4037a1a2113c0008329086207b42fe803705e643e201bccff054a3422002c30910e500060578865078610cc00281ef089e36140f68d71015e17642e581f306c60e3c1c680370ece19ec5dd8da50b7619540004037806e365c38985f11b521b246d6400583da113c6b881ef1b0a02bc43285d90b9607cc1b182d308623edc1c780050ee23d7c0fd86551b5500165dd821f043a369430780050b7636a42558c7c889f113c445400190fe124443285d90ba607bc0f683630d76190444786750cca37746bd8d8d1bae17b430780010c71113e227843303e2191c0f9866908091a1e6ce867d854a35ba334c0d10cd119be43088a5075222fa334c85d082e104c44f83a91165191e2ec85cb03da2e3432a82a51749113e1cc81ef03e6429a057c669015d0efe214827d88263c62057c0f904fa19bc07c80af048207bc009801b03e607b432340af848203e405783bf064102be068824101f2004c00d80af0cfa10a4227885d01122c8478c467d81f21a1a337c67d0cdd1a1e12083208cfb090407c81ef0026006c0f981ed0cfa191e32391ca8cfb10cc1e2824101f2004c00d80af10a202245908f19089e0c82337c0f904fb364c0f78d8303da35bc0f78dc3048a09f463d4669848203e40f78013003607cc0f6839911ca191e85380ae86e70c941b942ff88620a4c17f8419080a0cb419785bf01b6038c01440a5814a080413f436b844e3dda156d1dd1225041e156810680d30dac0344617802e003430b4627886e3ef226fc58f08fe137a310c43701e2074a30fc4370a45185e2cb823501de07522e4c4130b0604f42e481c88bf3076488a81b28bc31624231426f87aa09ba00fc01f00320e022efc4bf173a3df22edc20d002220d22e4d1d10a0e42fa2dfc29305f63c5c01382c68aeb11fc29245278b921e7a000c80310023d7c33d8d9700022efa291c5971f7a00540eb42c388421c9a15ac2b505861012290c36b06ce38aa289cd5906d2354a283c0c10092005226ac1d9095f0fc40e54475881e3e42238c6bb2169119603c8f5288c715ec2d2445f89de1624292406980d2148481544018c4a0bb405d8238811f03142624015802a023a02cc01500b10e5e00a91c2872b0054887438b802a458a1c0c01522010d5600a8e26857f00548974279802a422a136c01521bd098600a8e0484bb0054888423b802a43ba11ac0150f69089600a8234840f005433741f9802a0afa0f4c0152205076e00a9104837f00543a341b3802a42da0bfc01502fd052600a81488357005469f4177802a1e4a0b4c0151f31035600a85de8053005401440998c1e01742f4824f006202645df80d5012a0e7c1c0816881ab17a426a40998c1e17a4127895a80d70eec7bb406384b612ba01cc26d01a9002e00586db0356018c03581bf0072002c04c81b302ee0e2a0d9c57107fa081c30b4099813216d4317802d050a0a0408e84ec835700b420083f7037e0d642b58b59039214440d58f7a813302640bbd1f316b102760168c0517920cdc62d40998c5e15c41fe8bd5044a05dc0238ffd013a02640d981b508e106ce112862f02ee011c37981b303b602c418a871b0a8e11d20edc02d08020fdc112862f02ee3ff41ac8019037a11c20d9c3f7044a15ac05b811703950276112862f02ee00b42b883fd050211e40eb4099835e09e2031c03900d606fc0058099013a00b45c78b8d172e2d542f48063101606ca04ec1bf00d600e4231862f005a0274142809900162e3c5cb846503671b445d6409d837e01ac01c84630c5e002c01683f7080201b40d9828120d202720d9c06d07ee15ac088905b0391026601c806b0c5e06fc01683f70ae20ff42b581d903ae026414281e9039502660df806b0072118c00581b310da15c41fe911503ae0fdc2b581db13e207e409681ab12ae077c04c890483f30fdc0168401013b0d5c4e586db0139076e2a7857107fa07641fb856b12ae076c38c89e083b70774482810d039506ce0df806b0072118c436857107fa44540eb83f70ad611544f081b313e2153c4ab81dd120a07240e5812d028906ce0f089570356072201cc06b0c5e06fc01683f70ae20ff480081f906aa00e40d98fd90512076c03d82370476115468589e10c3e255c0f089f0847700e45ca41db807201ac31781bf005a06cc14481f90ae20ff420085bf00ee076a0d9c57107fa40c401c835503f2002c0df806b0ae20ff40eb85e1200200b40d9824123de07a45a28bb317ce00dc2f48fc510063d7c0fe86db04c107a60208830836701c42b883fd04763f9405b804123e2100c1fb802d058e18bc8258fa6807307e40df83fd080200e403882650b7e47bc0d78950807306fc01c835503f2002c03590010db600b420083f706ae027452386f315522d6412e807b03d20904415866d036507a601681e917f22ee46128c2716e2144c80141e983d200b47e288031ebe0e545918b29129a)) (q (ReplayFast.packedGroup 6 0x37646948ff50ece40ec01e80b5012a322a05ac49104c6125c6e2848f20a6208c81a8d4e807b34a47fa8f5f10061b347e78dd8800f1b346ec8d2903d6001c6bf824703f600f4645805d016a003c006804d19de1b846f48ff50ece1db433d8fe7044208c476982d301f203dc68640b5800e35fc3668dd9048e07ec2f48d29016a37a47b38ff4816b1804287847a807b34a401d8da1008e12cc7fe82770eba06e423c80b5040621bc6f48d0d1a9e015c6778ff5017a00f20fdc0071afe368401a8c8b04ee025201ac4910d9a376412382191b42017424b8dc51ba200d4007800d009a412467781fb0ece19ec11082d31ffe13aa0fdcd291fea07ec6f4905f001100d66d08bad2126002401a829f054a33bc81b811b0b863b8417087970a1a05942464035a12600243668dd9048e34a401d87130ece19ec11082d30d92188c33b85c508ed001e01a8491000d02562488094806b368413586cd1bb200d41268484806b3684029860504d6084c10a86fd0e5633bc45d8de90d9a37646948035090b322c2598095837212146e840358bca017401a8639100e3f9c04a8ed3031234340e78d4e8ddb183c3048d8f1bca01fc131882a8dbb40046c746d98a1e184236bc4d71bc91b363718dec896f12dc6e846cb9be61b2633f8de4895f07540e98565095d1afe008800d03051af60228fd2844b0eec11242b5805a0ad2137c42b04dd018e01680628d4b0e7c8bf45ed8d7617b211fc043047d007e008801e876b10a41da44f1877613c20edc3fb03b511c638a84708d2b00b45e14693805a2f12348c02d179507e607181f88d1f445478742579a06095a112c43104491a2e0a886bc8717105c1c5468788121ea20dfc3bb037d19f62138eee8cdf00b47f94403873237c20edc40303b510be21787171fdd19a680d81771e0d191e0f185a88aab107c2aa855709ba3dfc3e683df2199134626885a48bfb3f7419c45f383e207cc379842f080916ee21c8404896b106425a45318cce379a178c2f11bce10b41f8843b09571c6c19c86e703da07cc13d42f185e21c248c642f19b4617642e982f10ced116632888b2889f07bc2278e2d048e39a21c9c5d90ba614c21b5cf151b1d0da620e858b1a010a8e27c82a2865319948d142838bb2172c329419d83e207cc5d4840482a7199c7bf4103876e0daa033c59703ad00fe19c871a806f09042e58013003607b401b818507b2040c8c38df50c82019c1998153208e00fc82d835c807f07bc0f686d90d9238b47008e511ce6395c1b485f3007e1c82033c03707b2461c36a8339006e0f6408191871bea07bc03381a70726116442188ad03c60672033c03707b2461c6fa8241050606140d7806685071b9c3719186815f1a1c3348cea806f004c00d8021006e0f3c8c386df070100de25580370bfa13ec19480af048207bc009801b03da368c6cf8d6f0da61b942f88da10506366c34280b10d2a124440b90b0895717f413e85bb0cde222c4528d93078622bc323832522ce1e7c2558895051a2e443cc46698cfa3392323c41d083e12ac44845fd86720cd201bc339006e1b9c6d1833590c207844734037804a004c0ad83290672172c00d8021230e19048238335006e21840f088a31196235446e83a908da39ea01bc5d90b96461c32a827d067207b4367871b0bda00dc7248e4d1a5e37ec19d83528bdb07bc0f9843522f10cd62ec85cb0caa004c012815b03da367468f8d931ade0cd41a943298dc2461c36c8da3067221840f08329232e39b2292c15d0a4912ae0f781f1086e12aa2ddc40908162202293c58d0e010db6377828d0cca0db2290c6d72151144e379843b1e310d9e20f8d0080cf39440f781ed1ab638b47008d3100ce0d9c19a803b20d6034c73986c91ce100de01b8899114e0ea442a445988b214842898d548a430dbc2908e2488b3393c2908d5887ef07bc0f68e01239e394213ec42d04fa0fdc22c85bb07aa09f4372852710f116ee13e83f708a9149e0f781ed17d62ecc1238bcc8977222c32888d6895703c417d444f83da380221fcdfb194e091471243bf87360c946a4438d832a318219cc54f0bb2004c01285dd0042160c2a3854102b613e40e483f70b2e0a8a19bcedb1ea90bf63998f5484ff35b463b8d8b048a35da10fc5d90b961064329914e833b07bc0f680011b46364c6c18d6f0db21b3c6cf90511b41053e2938f54820702a46fa40af83de004c00d81ed20b2461a056c7150abd00de01b839f0736215a01bc8530746226a000c01300360084057814f0d220e0445280af03de07cc219838f0da203e400080af029e09fc01b821f015a0bf479884bb230e10cc0ae808103de07c418e9175231a0c0407381030e92021c430819d0672068a17ec0af05f9087e13f80af043d09fe057803701f207b40f7827f050a07cc1c6831d08620cda1c6c1ef03e610a419bc6d5071d053e219814f03de02bc0f986cb071d087e0f781f301f2004c00d90a70161053e6cf8021002602bc00d80f9000233b41c08bab077e36b418e81ed1afa2eac0f881f3086210140e08d27066a2292057c3c3006f000410f8037168202bc1df8868815f0004057803719ce087c07c843d19ca0c5c21881ed19c22d042e5801303e2006c2ee802104da219c1d48337109e33b40a786a085fb07bc0f990a4843f02bc00080f90026008407281ef03da) (ReplayFast.packedGroup 6 0x1612982471945000600085d90b96004c1898021004a00ec32a84bb000900ee0008013062a21e2012c0210bb2000400983130b96047432a8ec10002004c18984ba804300040098313062a114c228844d10f23c642e585d90caa07bc25d806280371b8c6474013917e009421d803b0de600042ec85d3002607c400d802104da407431988a502ba19dc01f807e807700ec012800100e200042ec85d3072618cc33b831921b61b3c02e403b804a0cd419c84170a250096049886100be23b486c883f0e664634049803b0cc6000403884210bb2172c009802503c2025419c85830caa439c2808efd0882045c0cc84bb19b100ee476866300be23b48c6803b0672105c2558de6807710840008edd11ce336c327803b21cd017e476918d0002198c02f883b101e1a04327803b08b2220a02fc51f00be224a04ac00100e223b42ec85d30b9617744438fdf11a5024e00080710bfa463402f831900ba190438d85cb0bb2195425d8f5680ff0c64038c28300750176054805c80bf07bc0f880f1219500ee0f881ed01c200ea02ec3d921f500f63bc8e351c120914661400583de07b47208e21048a3372000c005117e00f4379805d0872212c00981f1003600841368f19114a101c20c805f11ce078c00088af083a0e6c8dd844080bf00f4379805d087207c4010801b002609b419c405d843a00f201fc8bf21b61a8c34385ed115d00f6002884b0bb2174c2e585dd03e623b402e805f112a19d4332803d1752379c1788355007d00f601e88be80bf23b445f85d90ba607bc0f884370ce6164c33190d9060220ec073872f0f22235a02ec005117e212c87388bf11da3b7401ec1e303ba239c2fe8860800b17642e981ef000a21e403888ed00ba0c6c21586730cc6104c02f803c80bb01c4476800510f210441828895085a017c02e4005800a01c620985f2800b212c03f88e7061e0c242168005082601c2002c5d30b9607bc2ee81f303be2184209800507a642ec85e90a70be63c6435088a511c21b1445788ed0d4e027203fc719059a0ce2038c8ed0bb2174c44a86750cca0bc40ce40659e0e039c398405f88a6017a031c69517b2090c5ff405f83de004c78c857117c21a440eb8245035a2cea02ec5d90ba607bc37c86750cca00f678c86931802090c5ed4005800a3e2a01dc419059d00e607a80f3005208ec8d04035850e011414040339c2a3d94810402f87120e142024007800e36e43668dd90066124424984991b8a3744645802f1b42400401c836a805f1b346ec80071b7200cc24c8c8b1ba2124c6e2802f1afe00e46d0402f805e36bc0198491000e36e43668dd91ba2124c6e280650932322c0398da1200204746c7905b1a5225343b3867b1eb200ea019cdd100c6322c02e8dc500be00f40038db9006601c4049849b006901c63668dd900ba371430680071b7200f477d405d894200d202dc32303ad00f601e800900b6018c645405b80b6363c12086cd1bb22eb412a82531b4236bc02e8d7e80c712dc01a405b8d9a376412682471916018c6bf403d9b4200d43668dd9007a363c12684b7191500f63668dd9007a35fc12986cb191500f612086cd1bb200f441586c8807b09043668dd9175a005c006807700e201fc6868c8b1b8a09546d78d75007a0abc04a403d9aea083c109833f0b8617141728239053a02ea01ac03d1916016c5d682410d9a37646d082551b5e09346c782531afe0174004867f1bda379401a82ed189e00348eb837906fa35d4225405d8bfe0aec7c48211001e00341a3833f047a0b942e6829d017608da02dc0991ba2016c6778da10236139a02dc0071b7200f46458033100e3f9c02d8dc51da6374468683610c56363c02e83b30125016e0038db9007a322c01986cd1bb2017c8ed88071fce024c07c805a8133001c6dc86cd1bb2179c7e286391b8a01963668dd90c1e1b72031c3771b41016e2738dd080a706bc2ed403d9b42374408e84e6800f001c2568dd0806b09044158da0800f1d64003402f8dce37b2003c6cd1bb236840038daf007a00bc120825504a2092c6458d7f1b1e011c7fe86bd0c0a1844109821500e20adc059878321c100be01a8dc5007a016c6a78063000e36bc6d086cd1bb234a40178de921fe121c6458d8f008e014c1f0402f807a00d46e280071b5e1b346ec8d291ffa143c6458611092e00bc3b48d7e807b00d46e2803d000e36bc3668dd91a5212442598c8b04aa00bc7f388071c2a37a436d8dec80b7016c031c6cd1bb217a42f28d7f0db237a202dc0071b5e1b346ec8d29006a37146d090ff1916011c02d4035800e36bc6d086cd1bb234a424e80351afe018c3088d8f0a1e37a4243803ba3e6353a01ac49d000e36bc6d086cd1bb234a401d8251006a322c0238ffd1bd2016c6a784870316363c069862b04ca130a02dc83500a704746e84035807a001c6d786cd1bb2014c6c780350131014e24e9000807b001c6d78da10d9a3764694860d0c1e18246e28d8f1bca127403187e9104637cc1768d7f1a9e14646458065129a016c0c4812906c6059a003cda10d9a3764003860d0dda3712003cda1175a001c6c78263007a35fc02986051aea018c33782131b8a01dc1578d0d012b100436b403d9b42001c6c78263012a322c3668dd904a600f204ac047096606e47e9403d807a1b846f4403d9b42001c6c782630d9a))) (q (q (ReplayFast.packedGroup 6 0x2fa007c5230b46166c21681d702f6117485d90130b3e0e5c2db892d1236252c775800f068213a42fd832f061e24322dbc26311fd0e5e22e80e7202624b448d893b084a0e5a2d1c1df0a46168c2db40f7a176166c21681d702f61174007c42d222a106407b911b001e07b481e45b7a17610bc4da45a383be168c29143418b3610b40eb817b222a43a40b4911b1e6640f42b583408b4742ec4be83f7134d148e29185450abb24cc0f088fc8aab036c06585691db1148e2a2851d83be145e0f1899e866f0e6c19b45138cda3bb428f415b803200340ad450f87160bea266c57d08da168c2e084cc899f038c00943e38ca2133a155c40b0afa034432883e32172157426787c30e661dfc15543e388161fbc3fc877d0e660aae15583e31c51143609d819e8557034432882aa8a0f199c7e144af876e07fc19384af0ed513de1d191b289e715f42e844af855209643868295028e004a250c58b01d212763338790876710dc1498419096e016c17f8095016a44fc0ec405b82da050c02d4235846a153c1d944078ca21a021d9c235076628f4583849d161216342038af9095e198c3288ad1084a1cfa24ec2350c06101e1d98a3d15ca102c583894503c608d424e8a3d160e2b9420581e30b3a342c568858b083a101c680432b865620e21d9c4f30765127676e8b088767251411a8af909ee10442508235128a2be427b8a89046a10444a283b3093913de5838ae503c615f42268a89096e052429c8b0889e7153c11a44eb85fe15b40a18dfc89871c6c86e44bb82e6327c35d8628889f108422744b7883233d2257c4131a16126c80844ad87a60cc2255c41109430c143ef42b7855e0adc202449b8aca43ca1d9d01d02da10b42ce91151e0e445c37982c7076605a488d8405207a02fc34683d38b9e175433b90da858f052c071903c846b251416389af15f2126c5728235151207740d58627147a0f4c07380d115620ea43a6423583ba08d424ec3f7161108d620f8f07203a08d451e80d11c52463c3d2449b82ce0b1a23cc71508f1123e0c18257025a20ba243c421083a2b4a0d5c583035512162a684e688f345d46d1447788320f821cac30f0729116677088f1105d114620b83e0858f0b1c583444f883e2a2a225c42306e50b1e4a289af058e2b942258b0908761bcc0ee858b089a2a2422885a7089e1fe4204840b0e662ac451e8ed709fe2b42228c945058e2b944d781dd0af62bfc22887a70f3a191a228cae5135e0f741d485011561113e2d38d010ff210743998ad107ba1aec1d683a91402040c558444d8cce083a225c1dd0a72101e2be8af884f31afc13c44018b160d9a163c2c7160d0fde1ce87cb0a3d0b3638b82cc865f0e9471742c784c625144d781df1612080c544826f14020b1c55883ab065e0c148a4432f956228042098a3d172607dc6b7832f1b010b1e1378a01135e077c1e581d10b5228f43f9874b058d0cbe2298d70858f430457c42b59e2e0b1c2df832f056908de7dc823700f641821f0c583027a072402483bc87a7105c09e8583218605541de90f304ae35ca1dec43303e603047de43b3a1d23e2c06080b4872f19b42dc439588520ef42fd439381ce1e421c5c13307090e26210840b1ee50e1603d818287070c141e58f9485b71e343c0841d04360b6a1bec4110a2d0de618d81d886ef10d43608f6c867f10b42cd833f08b90dd605c81d286d710ec0f443478c0211ec89686a080bb0d1c02e43618b3613cc2c281d503b2135403883fd20fd0d56146803682eb10643de405d82ea401c806805d07f20fc407781c91fd205121a3c14b02860c6c806433f837e075a131c71704c50cee27b817b028e382a19cc15d04d50cd6257831b81de0c6a191d01105760c6e07680128603078c87642ff886e02540e942f1816a4072172c2bb086616140e981d902f215bc0a281fd05050aee0778ffa854b0ea48d9429d821a1cd2141c06320810a0638d837084fb104c216817684ef02e484f426b885a00fc7064263859a0e0a130c21b06e9097640f8698835710647a480db0392038c0d54247a03a1a3c681894e8487197c11ec71508dd08ee0eb82358b0610647a481bf039108c61938e12844b16f428242218b2e160c2db421f8cc6147210ec08907560692109c40f1f1d083e074841f03c6162c2aa8d0108920f7c77b87ec840f081c75084951d59081e24c84971d2d080e2e885570d2d07f60a28f4d019507ee0a1814483f30c0c0b141f38b2e02e40eb41f1881611020f7c1170532032a0f6c01302b6036c31f41eb8e2a1182085c33b103207f201cc10b1fb50006000803883d3000433441bf8002141a0d9c0010c2d06ae000861e833b0004291417f80020bfa0bbc0010bf1059e00085c8828b00040a240158002005202cc00100b105260008396825300041ca40d580020e2a069c00104c102f6000825c8173000411d40b5800208d2059c001044902760008206813300040fc4095800207a2049c001037d01fe00081b280e300040bf40638002052202fc001035500ee00081768053000406a40138052000601d86e7000207bc00981ed01721b8c01d405d838a071c1f8803f8aca075a01dc0130002113c37483f6804b1ae486d40138026009443c4037884e3bca009c013117d0096000821f006d00862088fa08027000413e40059ff2001471d824519a9) (ReplayFast.packedGroup 6 0x25a201bc45d01ce16340ef8069051a170401b44f3800e11740739013084e1634130866d0e0220ec3c384f308520c5416f8fc3143e086c4dc4429885a10a47ad44f3885a0c4c84d84298dce17ea130c2611522001c22e80e70b1a15f4331856284c3001c22e80e70b16199c3c8872f0fe6162c2be85a081d30e94130404781d2011c003853509e5011e02380070b3e13a421784288823104418987348a6b03a42a184c50cc6198429a45438b1a001c213866d0e0220ec39785d10aae117407384dc8a6b404c52b44f3885e29fa074c57d000e03a42798651085e470454844f381d2011c0078a1081d3011c00384f30a6a03a429fc42f001e2912074c0d101d21d3a29ac4f3085e252a257cfad038901f63f6865f00f9011e2a1804682f71fb403ecf390661011e003859f085e10b42cd845d03ae05ec30384e30cf21b8c29a831b1b9a011c03e44298cf2199c6e644018c4a44621cbc65112d90e263288a2486a30c5477143438b1642e2194c40b146d032e0b480ca85fb106425742db87420b6a019c25100650b161a88342842710a410941f3886607ca133c1e10bb107e60078234807301b401c41e9852607e2081c4310205053e0d3826681330b1404c4127883e107452b40f7883e108448e4069801e244202bc7ed1dca1752012c57d0af62692003c5cb024e053c0128a7d00ae001c51b838915f9001e2c5841f000e01a42d387ed0ff23b94399851f0a5e0cec557406999ee405202bc9a900420ca2012c14f14fa053c2e58127004a162c20f8a370816340429f9014804b10ec379814f0b36049c00380d9083233dc19d901d038a0094809817b21d607a47ba804300d2015c02786190c4603dc13f8543072e0c444f5414f8b96049c2f982fd029e25f42be858b0b4e1fe43998a910c0210842978231149d053e0a7841f0aba0cec2fc414f829e157217ec5f3024e172c200897d0afa162c2d387ed0ff23ce439982fd0c03284452f85fd88160fa2200c5f3024e172c2fe857d0b1610042d3840b0fda1fe479c873305fa17fe76b8a248bfb15f42c585a70ff21ccc2f6896c8be7049c2e580070676404c2f9820b0bfa25f48dd852f149d17f619d814f0bf315f42c583290b4e1fe4399852f157117ce00382a10ad6106407081c520260cec21d901d1e0e07a4012817b009e0144034805701ee173408a86530c6d10062be84008abb107c2be858b0652169c3f987f90e961ccc2ae852f0bda287411885ba8bdb107c714455d91fe15744b745d5a1b225fa2e5c5ed024e438c809858b0b4e2bb43f685cb1d5d15760688dee8903199c20340d981be036424042fd8b361b0c652865f0ba9049e09381e112fa049c17e81e103c615740a7d0130676053a28ec07103ad053e4cd898f136a0e6c204814e85fb049c0f09013004a3c1c28e865f01ce0cec4be89a71336263c198839b08120bf43e645ef88163d52093c59f024e1c6c2f6d0e3004a3c1c32f80e715be162c2b1c5630661049e871855f15da049c536433b8b360cec2f680dd01ae0c6c03881d48bdb166c19d8599066a01c418d85b68bb7387c38045d581ce0cc22ccc41702aa071228ec51d001e16622e0c93d0cca245a28ec51d001e167c18e91488b7725bc76b8a268b6f07641fd85b709a916662cf84e9063a14ea2aacfcd09a114ee32c82ad1cc50b3e34682ce84670f5c66b417f860a0d94119817e8a0717d48b644e581d219f20c8c19118c50b2e6e48da704963622147c5c31ec503de14782ca804315f44d3400f81ee001c00783cb0041003e007859f09d2374c00380f7070610bc33c859f09d20c3c29f800f0a8a37342a186e30baa02dc7a8807c8197004c26780ca898b15f453e42af852a15520f6c02d08220abc32440f7800e10442cd842d2176075c88a85b902f640f40f6804f01ee0a4c33540f781ee001a261c74b0fe61122240c0712039011e6de8dc90926125c6da8047190511a60238cf0872f0e5c240849308d112066df849919010e5e6d98db7092e31fa1b7c6f3052616ea198c58b0f2101a62e185c70b8a0cc46c340078a7e001a02bc5150b8219da003c3970d721be420c800f0b3e14642a180690a6a001c2728dd31b7a1b6c37186131b9e372434286a91042209c3f18f370f76201402b8db511e23b840e240578926476c104848120ba0904691805720d2320a085ceb91d6e34f474c85030bde1a1408540698a860e5c35c86f9001e167c28c80692002001c2728d891ba6352c1b786e30dce1ab46e48da710521dbc79e40698a860e5c00784c51dc2167c2a184e50d72130c6a58db51b7a001c36d86e30dce184c6e78dc91b4e1a142498068898b166435c85db0a75032632580c9098917a649285e787520f722f2c7a70f3a42e2118c3bb0461177647e852f1245176e2b38ed88bb31084297427384e616a22ead0ab0d15174e36386d306b50d0e016834281fb333407e861b1d29172e21391b68b73036c2dc45c987460ea454d45c186620a5a103c2070cb516e607180708b6f15a406543c785260c0c1e345a384020b2a1e3c419078d129620484a4899f036c267432f8af60cba291c57d15f9130e8cd8dd2872f003c2cf84c286830fec88a8168865f15f457b42cf82d210120f2cf390941003e2cd90130832003c21b829303b2075c079807101c643a40e28ed9009e15ac167840503ca)) (q (ReplayFast.packedGroup 6 0x15f42d087ed1e720cc432f90fc820f057c083415981c2407478386bf0076071206ac6e70a41026e0708419203a33dc35f84ae808f098c016c04703c2069404d81ff005a03541d182ab144d00b602381e1215a1fe439990c7034a08b42188159064e105c7c291b3073228240b08299229600b4059835882b307fc02381e1013606940ac83a905562872116c1ff008e42b43fc8733034a0a520ffc04703c206940ff91b307462b620ffc04703c242b43fc8733218e06940ff809303c2033415289d283ff106402381e10136020c07c8235215a1fe439990c70fde16f42be81a5045a140450481ff160908b6023809b215a1fb479c81a502b20ea42508a5082b3011c06ac1e12365026e0d2804703c215f4041809b045a0d0c0ac85890b4a1fb43f887f90faa021c39982b501aa24542fe892e81ab10dc0f080f103a60764280815d1a06159406a90c300de01ec09c819f07320eb41d189df159e0c2c22f847f22e22b1215ac58903c216943fc873304160d5c1d182b486af289c2f68a60856b16240f084d1081629120acc94515a628fc1d1840b056a162c0ac434384be078429a42b583c2121c22187a70f3a17ac2c390b884bf102c2048a1c845b15f4116894b083207840708b090b1216943f887f9010e1ccc87482a1038a159409c814706360cd4299815d0622067c76b83ad13bd08b612f85c90459097e20d841d041624bc149830701e203841b482fb096a097c08f422d83c215f4584858909a2102455c409b834a011c041822d0136252c13dc0f10bd60aec31085650ade05e40fe80d48137026c0f0857d04f616242d287f90e660a560f08a910bda291213dc1e10afa28fc227858b08163402116c083008e069404d81e10afa2c242c485a50ff21ccc2f481e1045a03c4194830b07ba0eb4504422d83c208b42f38a50845b107c2f6852f1439056620581e10afa113c680409b83c215f420c809b0b1216943f787f90b7a1ccc0ac81ed0a02250c2ab81ff864e0edc0ff83571e161bc20f6c0e1083243a476c81c5057615ac0a3816982d21daa0acc159056a252a0f4c3c7012a07a20acc09b0afa16240f085a50ff21ccc0f08ab90a5e107c548409b83c22514070858b068609ec55981591602118c3fc873303da038418883b703fe3c4c1548295017a026c1168d188687113c15ac0f1056909ee0f085e50a5d09ce3d3879d068507b68638a02834b14e4023c04704f62bb20b0c327076e432405c8fb6819b0f1c00081e8808f011c2cf827b019a252c0ef865909e614aa066c0cd03be252a066c083046a16242be85a50fda3ce44a580cd070607b40b08f9b094227120b0c57d0b1216943f880870fda3ce40b084a114c103362be85890b4a1fc404380cd034a3e6c50441a5811205840d283ab153503360668395141103362be85890b4a1fcc3a58089203209cc06680e710123cca0b0c15f02c109ee02380830aba08d213ac7ed1dca0ebc49641a584ea06920f6c4130e6a1c8c1e0832703da09ea19cc67904d109d60d18139067102162098734808f09d457680830826011c2e08b090b960212023c4110ac6011c042c5890afa16843f9880f1522120452240478afa021451f858b008e101a13ac2750b1a15f4041854315c909d62c6857d0a86020c2dd841304ea172e25886e71f2109d62c6857d1c3e09d22e0c42d01c20a84189903d0aca17ec88a81a903ad16ee2c6857d0a86020c2b1858d0afa16843f68ee50c8a2a222b1c30d01e20ca22aec5890afa150e2d0853f8fda1fbc7728f390a371bbc25f86631e3e312c26c851b07ca1c9213acf3f04e914ce0ea909f023d0ca621981d903a61594194450d8afa05ba261c6a700450da607890050c410ca615d82e502f2051477e811f0086071a13ac51f14b5020e04189a701060da40f08543001e0ca48098ac9074609d2224c3ad075227320bdc3a902f50da6003808315bd05ee1d18a94800f020c4d380070106077c2a1893a800f020c4d3800700c2020c2cf841309d209bc2ae819b190602244fc416181120e940d14107873e1432041c59b0106150c0b0817b000e10dc0ec80e7020e167c274800f0ca219647828e6282f7020c2cd8007086e07640739013097e266c0bd89b4820f404c007810712ca12fc217896f02f7109410f41618a86167c274800f010614ca083c8f303c6259a041c1070a8610bc04181e103be24ca041c107000e020c32f8f0701ce162c0bd90b8820f11240f08543000e14fc08381610556041c0b0840b03c215f41b4892e82c30784007857d20da16ea083c1e10afa3294073810702c20344261810482c307842c590b90ff21ccc0b08557a18e243a083cca501ce078400789150b16041c0b085568a7f112429cc57d03c214e2224c0070892077c2a1800f0b3e13a432c82ad1d821c6c13784130336333c0cc86e71d0505860c081608893150c007859f0cb21c442a1800f1456166c2be91230a7e039c22487ed1e72198c198455d801e19642cf82ad0a55155e04489be8a87166c2f580068a6b162c85c8ad90ff210741d190d28a6719641cb8dca89e7194452244b5852612d215ac43108320a4c0708307056a14ca130c0ab22e100de32f8330800f001c217803682a7162c034c4bf02a5011e8de85a0806f0984023803714f9011e1308afc806f0984023800709e6003c01b88f90fba) (ReplayFast.packedGroup 6 0xadc1c390db1e22134c25e8af084ab0c1c125901d08761bcc7758c8f056e04cc1c384ac84a7045478342518b3a17ac18c424b82223c1a124c3c70492092c12a8ca2849338ec1248cd4806700cc129824f04a23352129ccbf04a63a2a019ce071c36095464c4031990e35e46ea8ddf0062182c019411d823a000a1e3ce8b197e093471943b987be0ee44f3436f878e0dbc55043ef8a2a40fc35043e9862219621efc3ab075a2a82023c04705aa1c0a1ecc10d1e0d0f1e1d183a9152d034e05a85670aca075c0ea83f901de0c6c0698136808f164402343b98752273a1d0cfc70eaa047a1c2c3850332063c63a4385998206346af4377951e2b5c10d8a0686eb10cc1ba436f873e2af21abc4411eaa108454741e78a2a0dda04bc1f713b5007600e8afa80bf0ee41c2401d95d200740bd809700be465c774409782f6025c065c2a1083212dc0708569038a050c070831b066a05c40654097803a1be438d817b0cb2465c1ab8de3048202a466e91970cb203e40f387650e72025c2488f5685fb052c0e342db88421d4216bc3a11d910296073821e80d31994737401d82f60074575806913ce02943198a6a814b199c86884fd222e2b8c55e858f04360b5a034c01d02f601a40528aea80d32bac3198a2914d60a3488b8abd084613f4783806915c500760bd801d06dd0b5e16f82d70939007600e8b0a80bf0a4c183862101f610dc078816d02e20da402f82fc803b18cc0528a8d140a107c783901d222e039c0ae8ad505b61e7c00e90af1569029631983d901490e9e21a9190814b0c44783901d222e3bac07780ed02da02921b7cb0b0c660dba1c2c32713390dbe546836f02f643c4520828d09fa3c1c0348b0686df445c0bd4357863239b2052c0a500250d0e21a8f770f2a10047b642fd81520c2c08f417b82f6059c4d842e58e5a14a20bdc9a713620b9417e834302f610dc4be434385a60cc44da83f711f905ee2cb817a8663165c80e843b08e202b48ef42fd85ca20cc4d8421f897e087a17ac58f1fd90b964d889a7133e0e5c0ac8ee9136901a6073858f00d10b763c08f0701ce3f0a165c99f072e3ba2162c58f097e16ba161c59b0a390afe15085650bd50ad64078480852b266c35389ae84db09b41d08f5c84db254c1d38980848f257c1d0899a84770fd414c90f4845b105c8618147044705140e541638616058a0acc47102b1087620c817682b31c5423780ad0b060562101c41906dd05ee11d8fbc82b3167421d86f3048d049e101802d02b2049c10e8ac909ee2b7a0acc09b0406008c04180c7882e1bcc21d859d02b2407488a8f071a061afc15f826d017a031c23785d321b5026e04d8203005a049c556821d02f62b7c8dd84a482f7087455d817b236508760f081df1261049e13180228137080c011802d0106167404d85eb024e07841318ade824f080c011802d0106098c57c858915be05ec7e681270aaa110c2ac855b098a1e845568ac907de28da101c02304060784016915515bd080e0418023043a099c11a84170de61dac280802d202a088c3fc873304061aec27884c721b60bd4312822d2231080e101802d15bd099e80e82bb1e0e05e40a28599063507a61b7832d03d10876101802d043a2b7a116c6bb04ce040c11642678d76436c2638625064e10d43798f0284074554011c02d15fa00b410181e115be00b4041826715f22b2435286a700462ab42808af484e7387c1d742678406077c016858d127600dc2b1901502de29f2101c02d04ce080c87190150a0208761528aac8407020c016826715f240542bc84131c1a140409c8aad0d4a2b242d480370fe238c404382030e6a087426283092331099e016808315f2088c3f68ee5075e09cc564802d04461fe439987ed1dca191456f8a7d0586431c13386a313f2040c5564273810600b457c82230fda3b941d78ac9082600b40418af904461fb4772859f0c8a29f42b184e921ba198c1e0873504de1b8c6e689f905da0b2a116ca370bda29f2107c2c501d70a64009407f882612c203ec41721ca007c1c081450636072c2b285b6808f057c3538f08806f0aec17280ed00fe0a0c03183f301ba051405c84f4805b011c0f08273010600b4023803703c201f40f0859d01d617ac107822d08160fa4155892c845b07842ff420f8afa078411187f3101e1aec86d865f218e0a540f089bd2366040c34083a906a503ae0f080eb0c0217b42ff40eb83c20d8c35d90db0cbe03ac14a8a1081d715f40f082230fe6203c3f68f390f02162486387910b5612fc075407d8b3a08d42f58a3d0bda2a2201bc04703c200b42be8083006e1e9c3ce822300f900de041802d008e07842be807d0b1216943f68f39006e083c15a85e708320dbc149843b0de60f7476b83ad1532277489383c70606025411642b5819a024c1ee83ad07522742107c1e1041e46cc76b83a914be0b74527420f83c20ad416e8ed70cce083a16ec6f30d760bf427884c70802436a15ac41f089a177201bc1591e0e1aec073803721b501f611a81591e0e1aec073858b217201f486d420f841e24b2111c5890b4903ae07584d908fe107c68083df0d020b742f1822282b310640ac42958ca218b2116c43b0a1e343a0ffc43b0de60a4c893830701e213fc687838505f506962ce843b22263c1a0b0c15f0895011e041802d008e2b942c48f0701ce)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc13c409d8d3a027206fc11d018f091c1ee407d824e01f406f859f09d2049c041858b004208d432c85a70fda3b941318ba11b96084c10883af025501f60418029066600b42cf83f500fa0c342f580c70aca1c6c8e381ca80fb0ccc01680290526049c03e830901bf037c4cf412b8712265a06fc127134e23f4155896c80fb0ccc016802905ce0a6414983f50642448c2b290f480530ccc0168287005210dc149841518f203c409585bf01be024c04181ff05f6189433986f7052e449c1c582fe80530ccc016828701e210dc0ed82fb010608ac1e78163045200a40e982ad00f900a6199802d010603c41a2843705f6189434e869b00521bdc20b81d304e70ab4202422b866600b414381db086e09ec1b441db866600b41fa83ff050e020c2cf8273079e076c1ad80c7066600b41e7847501e2058c04184370b3e1c6c0e9807d1ba6427c114917109c5076e1e7869d0d36076c11580ab0aa509ce199802d050e18cc14382730796167c8a3427385160fd41ff8083055222240638333005a11d4041859f0e3609ec13986ea85170ccc016829b0d3a1a6c05981db05160adc1a785eb0aca430a145c28b0d6e42a215bc333005a11d4093859f0e36267c1238db0813b0a2c04e846e850f167c8a4422b845618f414341638616058a154c3ff07ea44f4444428b8d3a1a6c363828a8323062c0c8411d823a26820b1c163055103ae07583b085530edc17b4163844e058c0be83b702f20a64154801284f3167421b81d90f56407407982e70ed609e2154c20519120aa2156c3ff0a1d0a2e04e90da851302f40e242738b8e170c3624261879e098212ac641051103fe1458e2c80af0ab48b0402d81fe00b402b80d3149d05362c4827280af03fc02b802d149e0adc536402d81fe05344b8802d1491053607f814d004625f20a6c2cd01fe015c4ba802d14c903fe02b814d01fe095418a82631e0e039c88b84fd153e2a4c54e85890846199c3c887cd0f12141c0658a1484ab053455c82c7062a03fc0a6837d084e0952163c14d00ae2a942c6850d153903fe07f8315029a0b1c2ce843b0de602fe25b841900b6342c88a913906820b3c0e2840521b6145405f42c7862a03fc0a6800f1e8a08d480a8ab9055f16240b741a7858e0abc05a906081ff053449180ff062a053402b8603154503fe18a8323029a10b42cf84130cb20d4c1ab85651c1a3ccc87984e905c2431468a8dcb034e03fc6674357885a075c2cf84e92236372c67c903d0202069c6674323829a015c55287dd14290c560a6809a84ef09dc16ac8e920c1053616a80d305aa447c0a642d5829a0b5419d80c685ab05342ce843b1e0e407488a81a52326020c0c1841719250a161dd86bb0685053614280d300ae0a140a682b7885a3f441e48f01037615940c0c18122450536576854515ce151411a814d2186159468582b7082e111c56e85a0856f1fb477283af157d0ad62138248850b049c4da858d004205ba08ec3af1325015e02b811d149d09363288cda823b047402b824d050a3c1c55682b50196286a15ac0e702a7107c1468152850b047412680571572107c065825586a6336a126c0570137026c4c742498b1a1994328873e83c303bc89d405783c204740698249018e008c4bb89790afa162402b85a08493151404141e1823a07840698083018f099c063422f8b420ad43f94211824e26d20f0c11d01a608bc0f08211136908be21e859f0e3619e429842118b1a140480a816e81a73c047c580dd01ae034a0e1cf9f1f5104de35383af05aa415a08ec11d03c6248c08e81e3026e070c7c58f010aca446c21d894a838704dc08e81e31c62151478085651a1608d413a858d0b4106262a884ec823b04dc08e8923026e04742268a4e823b0f440dd843d063a04741e88188837705347c590c301c6036c2b280b503aa45a40dd41899b463c1c0c0c6db079a3e2a0a0c1e103c623f209fcedd12fd04de09388fd024e11344be411d8b3e10f48a840d583c2078c47a403d933226cc35389ac806702a40b981bb0286052c191401d9ede170c79540098066002418a8a0480132ad4019800906162812004c009003a00cc5028311007a0ea4574403d95d22a347e6803d06ad00ce01980d50626290206acab500122ba42048241003a0ee47648b0a8067002414f8659232e04dc18680d5156a0a7c8cb865903ee388422986e3023a00ca06ac24104223ed48c080d4826f0a7c8cb86590482007438d818507723a441ed81371c4207dc55a4137848205ac0a087551a823b2c66e8189049a35ac1bf8e4081ab09040a08755027e3b1c66c824d1c7900f63cf8ee50a3e2c2a018c3f3026d002630a824b007a0c5400e8311232e0fa418580d504a640741248eeb04b608bc358800921b63bac0bc8181030a167437981e70cee1934017803707de13e48168553038612441288031032a06646344251997e36ac0c98d36849300748cb859d050a25cc741836f030205f41d38f11097a03f4578403d81aa092c80e803d062618cc32c91971e0e28141248141091237da124c249006644642e18210807b095423e901d04a20c1c2ce843b0c32446450290d50496035480e843b0de60e1c38282b7007909561288307140a035480e825502fa0f1c358882b21b50f1e80e824b01aa00741288a0504aa05f40c083b904a610ec3798c8f093e) (ReplayFast.packedGroup 6 0x5ac0e3412f89de0b1423682250f8d04ae7a9812f00f2074a07dc2e50f9102ce03c811e80ff15940e540698992257a012c069004a098c065811d134e032c08e83130b160c340fe897c804b00943198069004a0c1c0658205023a0b2c4da4025804a01fc0658f07203a039c0ae8205019602ca03fc02500d23c1c1ec80ed01de0a0a012c0fb019604744be811d004a162c03f40fb805a032c67b811d006e03ec0e140b3810604742c58025025626ba03fc16f136901a603f806904c6032c08e858b0826009439a80b280d301fc06580690c6617ac07886210aca057419482a1003e07a4041811d1312262c4c88137130101a603f80cb010604740348f07203a039c0ae89af023a162c012812b040b04744d341e58b3a0e9a095c1db135503ee07d89b480ff0794102812b0dce01fa102c1e5023a032c319862102ba140401b898f03d3020c08e81e883cb10a40f241fd92da1abc4da41e58196020c03486f31e0e167421d80ed01de161401b82830d1e0bbc87e40698196167c38d811d0cf226d403481e483d3266c4da899f077e26ba07dc96d1336267c20580fa83cb04744be41c3810604744d741bb881239aa065c0cb002501f6353807c82e742bc0dd4171883207a20a9c1e323650096012817a8257104c7c84021804205ea093c02d1499008e0c28022823b0614093405b8812016a02ec1e30555016e20e91b88097089c8b8403382e645aa009c54b006613f4009804b222e08d42c4901504c628ec5708acd083a04aa009c0330876167488a901d02da3c1c18d814b028a40f402580131e0e039c51d8af502a62b82009c013150a012e01984fd00b6098c0258a891e0e039c5728af902a628f2025c05d0b1200cc80e8f0704c6016c016857b02ba039c88b81db0af616843fc8a3715be2b24399804a80bb1624019901d1e0e016c2bd815d01ce076c53e405b806613f431982350b1215ec2cf901d02ba3c1c13184e90b421fb43ea90570d46436c179805b203a05742bd85891e0e039c0ed8adf03c6366202dc59f09d214ea019c03300ba05c45828a8507ee1f74518403382e200cc02e834d046a28ec57a80d1097e405402d811d106e1efc1f141718066250402ec03300ba0794075858d0af616843f68ee5075e07f46858173086640441e28565038643cc79983f302e212e41c841fd83fa297a0f2c05d00660d3411a858d0af6016c2d087ed0fde3b9479c83af0a362b2202dcd0b02e60f1402d8565029646c40e341718b1a15ec0b78a6c829b05bc48d40eb8a8a08d2018c56d0061017602e80eb21762bb2075c05d006608d42c480eb0af62a442d081058fda252c0f28afc81d716242bd85a10fda1fbc3be80eb15da252c5228afd08263c6c20680d1097e28240fb82a707d60fb417a405d8066007c12f805d046a403480380e70836252c0f184450f4a1d2c0828a4501a22bf202ec0330b1201744a58a4515fa40440f180d108cd03ae00f8ab880bb15ec00f825f12960c0456c405b9a1605cc275403380b628ec02d8033160a109c1248af4806700cc0098a87141a29e452c84250499016e019801300ba162c02d8205147e03ac519405b8026017402d8b0901d62be202dc0330b16016c0fe857b0b1605341178afc80b700cc0098a5f02e2004c1038413085a016c548813702ba09ac830814b0635081e2618a6e82e305c402e8aff0066004c0168acd081203ec5824171802600b4204803300ba05c41038a3f141e288419b851e840f00cc009858b040b08142bd816f1489081650984c3141505c60198013005a162c0b8820503fb15ec0fe42058af60e6c2f787430f4d07f60b78ad882e300cc009802d0b1605c2019c0131a160aec21983c50aca00cc17183f3065a088a0b8c57b041610242d087ed0ff23b9439990d908820e6c53040138bd6188407885650ade05c40b6814503fa0bf400941db897e16843f68f390faa1374898905681f70e6c16d40eb95120ad451e404b873617ba00fc01f0af615f402581270a022692025c01f0af23c0200fc01f009603ac093851701f6012c0c0c12711f903ee199802d04f60ccc025802d0b1618cc059c5a10106049c4d781ff1369012e069801f01d63e2c8d68f010aca14041e88333005a10dc01f81d9079a02547f1869b068e012c2a886db23e61b7c10380fb0166076c1758ee6816727840f18904803f0ccc0168093003d01f619583ae803f0b340758333030200b4003858b046a007c10281df129609d42d0401f879610ac20783271f0a02cc00f807c840b26d42c585a103ff1fb477283af133506061e48f010aca3cc4069818081d70ccc075802c83df109410f41db840a4622095c40b1a0a250207dc0fb0466330a07dc0fb1d1a382207dc24f07ae3872075c02901a604aa054c62102e205b42f5856f01f603c421b80a1015202d40f780ea813b1a6c04e4163835e4072095c437066600a47c58f01200e159401f81d91f523f8c025912d07a20f3436d86df0aa236ec6c08ddb1f9204bc4ca8dc6823b2b341d78b048207131c17683a681bf1aec08140c78a220d72049c3cb08e900a6280802880fb103c21b83271d460d7c1ac90e5041d00a60148127066600b42c5807d061a0c2c01085a70ff21ccc13d80c7133d01f609380830b1600a4199802d00fa10540498303070607e401085a70fda1fe4772873301be)) (q (ReplayFast.packedGroup 6 0xa2c6e64007800e00f2145c00723010a1e00383768013001c004417b800e05ea141c007232d0a06003895c813f001c04f4279800e1dea13ac0071e7509c6003896a84df001c4954269800e246212fc00712f5093e0038a8c849b001c57d4249800e24e2123c00714b908ee0038a968467001c55e422f800e2b52115c00715ad08a6003893e8447001c541421f800e2c0a109c007160d08460038a18841f001c555420b800e2482103c007131908160038aa083ff001c55b41fd800e26620fcc007136507a600389b083c7001c51141df800e28d20edc0071471073600389fe838f001c4e741c3800e270a0d3c00713b5069600389e68313001c5024181800e281a0bbc00713f505ce00389f682df001c485416b800e23ea0a9c00714f505360038af08293001c5854141800e252209fc007151d04be0038a42823b16d425e4109800e2ba4084800715be2ba41a48a6d023a2b6c2a38ae1027e15fc333812e827f001c574854715c2153c4cf8139027602fc551411d800e153457441098a822b92082c5971f7a40a40ce40f79da20e9449340eb8a9e056206ac4390915033e039848c819b163c27785748053001c0148a5c819703e404140bf8b06430a04ec0072302460a03cc0791e2100b60118235201a00b4803409b800e0a0204bc0071481020e0758023800e020c7ee8417004610dc2238f0115f62c0c2b2803f097e07640ae80e70aa242cc80540838a9e012c041802308263c6c04d8b93012d026e01184ab0105025e0038a41140a07dc0c48002810b001c1b84083800e020c37c8281128d020e003802300d2251c58583b3097605247838a410cb2465c57d84e915aa0034068839b19f2398c7418fb1226901a60038ae88047153c0038a8d00460f440b9911f000e251c57d8a41234a2c2a011c0230097001c55a40339ae6075c016c3f121e500a6003802915ad009614684e48047153c0038a8d0a9e001c0118025161645bc00385910dde3d1457d8b0309de15fc1ce915d097e1f1c1f5872480530fdc5634025800e008c0128afb000e445c56a839b203a057421d841f08120ccc220879f0f4a1e3440787e50d46436c32f8407148210640194025800e00945748b0b0b2219c4332883b0e5e45bc00381a707262bea012c0070c062ba2011c54f003f001c4a34013800e025c511400f851a19f2003c025001e00a40a08006801f004c1d980230196001c01481e3003e03dc009800f128a16247a289370cc6176a011c029000e078c065802c804301ec1b240078046012c01480f900d207a401481df01f2001c11a858d134e00842a1406981f2004c7a2800f202a08d403480bf0b1a1684157853f14f901a607c8013001e08d47a29015019a0abc536405d87e2075a011c04b003e01740128069004623f2034c0250b1a02fc718814c80bb0094499404b8052012c0ef80f9003e167c57689b5017e42f40038a910cf2148c57e8b0509d2162c11a8667094213bc61884bf185e033a025c025005b007c4a54029803e008c034802900d202744cf80f90096035401680690b1a00840ff85a6805300a48c580d4805300a44c7404b800e08d2016c0d500d200a404e802100ba01a44cf83c108260214025858500d2008406a858d013a03e42d387ef0fda3ce47728083046a00b421880290b3e09f4274826f047643cc0cd81d30ae2146c6d3816b005e23944ac4085805a01a40e383050109012e034802101aa0274014804b133e017602e809a809701a406a858d013a0f0408281a5078200842d387f30e961fbc3be802d040a26ac4b6839701a21334084827113460204025895e820b074401640d5803e01a44da40bf8956004a04ec02511fa01a6066802d803e008c034809d017e25e4003802d00d2027405f89750812007c09f40bf8026032c0fc409d804a007c2cf8679013a13a4134409d813a00942c48069003e167c4bf90bd150e0cbc2748a7f09de2e7c2ef409d80d200b400f809d03fa25fc8c58974813b0274012859f09d2007c19c409d8b1201a4016801f14de2a1c204857b0bc2340453f81c30fd901762c6842100b901a603484270cda149c744883c800f42ec0034069803e008c00f806903fa26d2034c01f065e009404182350b1204142d3405d8812341200fc0690de6017405f801f0b3a10ec016901d1e0e1eac319912709fe0254007818307a2027489240bf80d202fc319802c817f01a405f801301aa01a413180bf0026247c0ef8982817f3c1c073901d02ba01a4016843b0b3a003c20c83b3023a08d42c581770042261c0ed898880bb02fc02e801f00520f4404e816e80bb02fc319818100d201740a94181817e01a41d9809a80bb0474009896311ea01744c34153817e01a4131811d130603361d98012817f00b4034c025039a02fc0a081cd019a054c06680bf039a01a44b6805d134d033605f81cd054a23f2034c1cd0302054c0c081f90b1202fc0e6840900420d9c68285a712fa10743fc899b0e6603340344181817e06020fecf450025054e1d48152838712fc1f281c2839b00940e641e99266077c4cf41cd84c6071c05fc43b0b3a0ccc3798013076602fa0e3c11d133d070e1f382f48107020c0078012834b004c00f898e806740740b6859d222a3c1c37981a51f3e101416783d3006505be892814880970c24025416b9f8e05ac0e641379f8e) (ReplayFast.packedGroup 6 0x3a040c58d3c801f029c007838d18d5003e0cb8d1d1a35001e522865115f900160028167000e0cec0048428800f001c0b3800508ba0924809826f01ce098c0f78140800f001421781670292001422e8167000e004c007801b0251004e00290bb02f6059c0098429002a0a0c32c8059067e03e42748ccf1b96040467c401b81e6093a00ac4530109004e07c8005085a166c0eb81670b72004c2748cac8027001c002845d01ce404c0b38305048e07bc0a9400f8086010481e400785a61be407c800508ba039c216859b03ae09f480990bb02ce104c2c9866d1f3e446c0e28fad0052144c1aa83f70436077c1488048800b10b40b38005046a008c00d8013002a003c681907b0b3a008412f816b03f2001c01282708043004c00d8005046a059c010803d04de09a4353866d0e06011c41c82290f1e14040b0820a807b00842168013000a08d4011801b001e340c83d858702ba059c01e807d048d00f601080150036001411a81670cda1f740f186a5008e084428080948043059c2168013000a08d4011801b001e340c83d859d0291003e00a80130036001411a8023085a059c83081d7203a15947998fab05aa01dc010800f0d3e00fc03f822b02be0f5401e407f82ce001411a80230026005480e8021007e006c03f80c0807f097c0fc87dd04e1003e83080e7203a0054009801b000a08d40118167018600fc12f81f9000e003c13840c38042005480e80130036059c11580c1848e1f740f1403f885a004c00281d70aca3ccc16a901d046a059c0af803f08a619e414583851a9901fe03f8005046a057c010842d03ae161c00a81670d4e1a941d788390e5a3c2404a85010fba084204ac7dd03b501fe002823502be10b40eb8587203a004c0b3813f00fb1a9c35283af024e20e4280872d1e12088a01fc02102ce021201ec287030202246364021a03a04ba00ac01b000a08d4011842d0826005435f80e300fe075a00ac005046a008c0bd8013003610b40b38413004211541878237007e340c77f803d02ba09bc134816f074a1ad410d807d1b0a05040c98f07002a34b201ec16708260254096817f007a01fa04ac133207900fe0028235004605ec009906122a6030a010c005046a008c0bd8013003610b4209803f00420b540614021882610b400d803f000a004c0b38021037e04cc00f4021882610b400d803f000a08d4011817b0026059c8918f070aca38340968029007a004c00d8005046a008c0b382690182050433685010219004e00d842d0826004c0e88293007e038c06d80f505fe133c04a80208027004c00d8005046a008c21684130d7e418424d81d68027004c2098005046a008c00d8169224641842b28d0321e905a607982e701ea0252097c01b02ce00141378235004605ac06081410a02198c08640138036001411a8023085a104c34f803f00260f540cd403f839600fc2b2911480271a7c1e58012821b011c11440139eb61a7c1cc801b000a08d4011816704c60f543728fc7018207a4009812f03fe060404481f71921004e009823b038e057c03e82191899004e35281a700263cb2060c16b04de082c3528140809305cc1fb81c28037006c830842d03ae159479980c104d6012400282350046104c0bd90f3072a454c0618095052603d2061c16709d2407433c828b1b9a33440c68d668037001411a8023082605f400d91230aca15c47998e0d009202e4061876b1f5a04342a48df8821b05f400d91230aca3ccc0bc84cf0cb205e40be81670036448c2b28f33099e0a0c209842d000a08d4011817d0036448c2b885651e66383402480b9018610141bd8167046a008c0bd84e9235e0994295401b800a08d4011817902fa05ec0b3801b207a133c7f183c10506196402cc25100b2321c0ca8c6880b3065c0cc8d2480370f04209842d08ae11540df81cb0ad605f402c8005046a008c0b381a9072a41340c481691f5a013c08682b3005e006a086c413037e06a40b48167000a05e40be8395031208d4011904d021a01640bd801f036e1acc1d5804a82d3072c2b5817d02f216640b441b782f6022404f8f7518fa18dc1d5820e835304340028235004605ec0b382830cb206a40db826583323a0a0dbc167000a08d40be80590826043421684570cb20a0c22a80230826333c86b804304ca3eb436883b4835319641418dca821b00140b384e8800b104c00281a9036e072c2b29123022a1cd2002c005021a4182002c27301ae03742e08167016a04348918f070aca3834096909f030601ec13b811b0d3e3d6c1ea86e507960e841418659000a062213bc123061a19e414582830cb23aea086c273021a10a2139c42d082607140e585652246075c076801502961afa0dbc42d02ce104c15d81a9038a072c2b2912303ae03b401d80bd0086002409241a98826037406b829d06e900fe0e281cb035200fa014c02904dd05fe2169123002a075a099c0f901b610b40db8e0c81eb10b420980f52246075c0998015080a15ac70640f5885a104c2b2857105d2383201ec0f9010a036c21680e3058608d4011817b0826133c88a85650ae2167470684e9007a09dc1468453052e0a4c07a817f04e60bfa14bc67905163992146c1d10cf20a2c7424277885a0b0c1cc819903a219e4145827719a100f607c84e9051a0e640e8803c851b03e427480851b4e114c6cc403d8cf2))) (q (q (ReplayFast.packedGroup 6 0xc7c0d58320812b0254577814d0052020c0bd8093012e2b0c219845107c23ef4553841901ce0ea451780d10e99025e21080931d7e3b5a04ac0291269024e014814d0a82005449a809183ba05ea03fc4e70441005e7ea85cf0b9a3d4c00b80190545003e053800f031e064203ec3a5152501964e983a913d1017e02f83ad0756081202fc1a50752071a02dc833010501661a48008809f47144fc404980d201241d68009003e0224032809a8093077401ac009003d0006034809b0002012c04f80df064e0774101805f03d1000604d8001097607a2000c06901360ea40ee83dd0f4a1d2c000818921a2195a000c069075207741ee87a5101e026c0f2865f0d0618bc11383c300920004179803480933c1c04d403d8cb20a0c741402783ba1cc2011c3a3075208ea00ac023046900260048633000a01a40a48009057e025c7ef824c80130024002824f002a1c6c8c28148802b00f4004843b0b3a00540f2911703ce07a402483c3015609548b8802703b2407407680b9009e08041418058809300542ce800500d2093c0c48285009606ec3cf8f39002a167421d824f0cce076480980e70426163c3c8824c802b00f400a8eeb045e00f4002824f001201a40c283a3009204e402d8261000a0024127803d1dd6061411780690746012409c805b0876062413c910701fe0d2c372807d1899016e11780690096102402d83250f421e2c19e81f500fe06241ed910680ff190481c4049845e0014034859d0876093c333841f03b2445407380ed00921e7c3c08fc302ea025a004c07f049e199c004407f80fe18cc0a44009800a01a4004822f083a00ec04b8093007600141278069001208bc20e807f0292025c16e879e801301fc0a48267001101fe0028069084200ec04b840b00fe0c2c1278091045e0db43cf809383e20e8c03081e8812301fc185824f0cca00241e7803b012e08c42198327042609642c8835501ce07642b2822c80ff001401d8009063201fc13d822e80ff00ec002818900d2025c20582d680fb028c1b5403b807620cc0048f0701de03b420a83d9051100ee4198313060e0a2c33c871b18b2002420a806106220a7c07c90e9054203840ba8147067607b419a856500760d04140802f041a457c7498e430242337c758834f0696138c76a8e23092217c4122809080ef12a4695406b84da19744c140618aa200c202ac6630cce29ba026c31b1ae500be0178f68808f3f54344862303d500fe0898f06807b00f401881e9007e0784023806903ca1ddc02690130425013635d90cf06c600a437c80310a3211fc36d86e30dce154c27d804d1cb2397472d8e450c6218d434283a904ba1aaa026d0cf0dce1b8c36d86bb08761674004824b04a601ac081834301fa096c0634047807e455401e403f806207a401e822f008e10f413a803e808f00f4783822f00d2107401881e9007a00a407380ef01da03c4127866700921e7c3c082df008e09e2024c41d074607c402d8097009602f40ba40478cce10ec3cf87a50f023ce4407850709be1a0404b82130c9e0c4416180d90b4500fe85486a3087618cc84d8f07203a093c04b80e702ba108c28387850f1e03a41b9818906a2012a01ec005007e002438d809d0e360afc01e403f807e197c145859501261c6c01e403f800a1c6c01f867909c63b1201fc03100c214042a9403181a600fc2a78009008e02a405081af036a06e41458679009210b4830845503ae00c418d40478a9e002401f8047009a015433c404d807e153c026828b00ab03c42718122809b00fc2a780498e3639ba023c54f001200fc014842d217604ac2718125024603c414586791d52334424a84971d3a3ad40268e0e807f153c2ce843b203a058c88a816d007e00240a28e02807f3c1c07682f1203a0574073859d087606c40b18633222e3bac27e80290a9e0b342a590fd0c2a197c7738047193a073401f8176808f3c1c07682f10c660f6418c914300a900f614186591ead00a601e814d005206140ac40298052053201ec17b0a9e0532014c00515b62bcc5778fdf106628ba012c1b30b2e160c0fd814b06361352010c005004a00841a48547150e1504540859114ce198c86c883910761cb439780290a9a29ca014c47f09be136407385610a4a35ca012c547203a057478380e70a8200841a48a810b1e29e425f80290e2a009485484db0d4603ea010c03d004203ac2a0854f06922a2c4bc844f1066283c25183a30752296c2288a4a804313bc01e83490b1e011c33c80210afe12fc03b80490dde198c86c88370e4a16d462b4077808e008425f857f069219e42c784ef007a01dc377866321b230bc2604077808e01261a48a90808f090c80e815d1e0e039c01f854d069229d201fc0cd0fb6137a010c597004200fc0eb4021869210cc0108a7f0cc6011c52b403f82ba0d2453f803d0692436441c872d019a1534538403d8692165c01f84332026075c7de8a6902ba039c2388a6f0cf21bbc3318a6509de163c2bf84bf0f22402c3e3847f007a1c9201fc54f069225d45298049203a00fa024c34914a6153c4ba803f0692012453290a9097e3c1c073834902ba14dc534900b0a9a11fc53140498e2a0d24529854f12ea00fe53785410f9e29a201eca6309c230ba014c3490a9a151c539402588fe2a02010c54f02f5006e7ee8158802b15440f440139aca) (ReplayFast.packedGroup 6 0x39c061806a8093013c0248f4900a200bc00280558642015a027c0491e920144023802f02f60014190865918f63674044804e809300140244051801200ec017817b1066165c2c1813d105e135409b83f101de03b40ce80630086014409284e10cb202bc63d8d95011a032a017c05500ca00ba033c0391f7e35cc0a781c880cb03ac0484055812203ac02a854d0121015605080910066019c03a80550b0643cc0e0804702f6019437480910142001405e8feb0dc60882033c0a1012200cc2c185971f7e13541f081c921ea0b848d681830a7a467a032c0a1012200cc0ae80470b0605ec002807521e601540e091a700ca019c03683db202608d403c8193011a151c03f4079864232a2036ccb7032634ca032c0a1012200cc03a80551f52160c87983f3039e01b4023813702f600140ca854700c901b605080910066011c0bd800500f6015403c81990a82151c12b882308b210cc05280d11f7900ce2c185970065019e048802f008e11ac033806c80f3044480983db20a63da403c82eb0c4d044612b882308660dfc7de807901a30bac18b406d84421b9c03e4067805e139a02ac02f0142001402a806d0642019a03fc0d109de01fc48381dd13c501fe2bf85050fa61d8c0d0808b121901960bd815d0732100c2a08065046a1afc2c8838f0d4603442778f0902221f5c03f857f0449044622489e281a327940ee8908819726e403f89ba80cf02442a6882f025a04f41f88067005e011c3dc80fe814b32a465580d3195d01e67228ca701be391a036c5b50121019e7ba850b01a10156048882f025a165c2c184d5005e011c0508005044206f402a80670dc6024a033d013094e01e41908fa7209641f202ac5410305011e023806f047e3f6c41740478b2e35cc0eb806d07e2435a017c0910b06019c1f0813d039200bc01c814f1ae500be002809100ce0f841ed817b0b06072409e803b005e048c0df8047194e06346aa40478332063c637402f812200ec2c18067039204f406b80dd033a0ff41fd800507c20f6c0bd80590142043c6b9802f00aa011c02c8679007638946888e4b05b2008202ac67907b601ac02a8e4a80cf016401d80910b06028409b800507e23efc033811107b63ee406580a500d6044c087843f0cb233cc4db41119f7e03b41f880670076404c01b81f302f20374055882f024a3dd427084650b6a03fa065c03b0b0604dc1ed8fb902f602940898659008e10fc0278e48808f19640cc8047196102960bd803b014a04940e080bd817a06640ca8c64817b329c0c98d2e814b00e40a7882e81230024052801f01960242050c0050142002404180bd02f504360bd80a983ba029600280688107002404140a1814a02840d581110b8620cc0d58005015210641f0805b02f603347a480db01c6160c0e4819d07f6165c086828f05920b047788215194e39441c08501011a120c23d863b023902860528f4901b6038c20c85830392067421d8833000a016c2cb810d02f606ac0ee808901520282052cf4901b6038c20c85830392067421d800500b605ec0d5807103ba278c4e083f713d101c602d817b106610641f089031e92036c07185830392067421d890f120e106c08a894500e202946b941158d4a1f3c48085011211044620c83e10472001402d80a9022a20cc02d8f490b2e10642c181c9021a05ec1f08111194e1534046411582f60e941d68abe822300141ed834b0dd23132086c039047e0752082c4e1001103ee0bd8199032a332469d8043239903c607d8e9e81d316d407e407d9cee32ec0148e8080c3160c1164047808e0e6c1a9404787122b2201dc00900b203c4023803b020a016433c806101e23b1407480f10012165c37385b300f903a600480f11d8a15042a686e30da23b0c14a84331f7a04ac08880e88077041402c867901e200ec086407d9d0a01f4088811709a9043632c80071d750416333802080fb37340cc8cd0808f092c80e823d0a9a025423880470c2a153c81f86bf00f903d607a8c828207022c0d141019d0239dc0698e7c81ff395c72f80d9196903f66de8db501a6372207dccd301b23aaa05dc089164231ec15c82bd056202ec13f40bd817a007a011c02304660e7c10240f78dce088203ec0930a8e411a035c06b00fa27541cf89c880fb197403e40f59b9200a46da40f381e631fc64280d3190103ce0798db701b236fa079c0df005236ca006c00d208d03c600485830b2e046c08a84d481d3334475a80df1d51039e26582f91f9100a624c802881bf125c01440d9892a00a2069c493005103460ab8104819b090407b4047812a011a012c143004900860108008818f0eb4061c3a90746271a035c26d00d62552056c187032a3572055c583105e010c77e4095815a0254004801f0abe10ec05590072026008c0bd84e903ba1b9c6d340c18002008a04ac42f00d1008e0118094815702b421780ab003e027c03481dd010605ea024c1e90092062201ec4e3007902f60ee8068815702b400440a9863200ec18f4085810a007a053c09f003d028e2a385b10b5a04c2045c08b0051028633c8055196502765de820c811b0234014409583fa0e6c1034093897a03f4014407f88da00a60a680290e32024c56d4029805201fa049c029012a028404e867914ee199c04984e71b9902860a6809d0a9e0cc204ec09515e605340498478812f)) (q (ReplayFast.packedGroup 6 0xe03b801d030e000a007c00b00021ba40498017004e00b400740178002002c3748093004e47ca00ac00100161b9c6e9400d802a005c01780270019005e00586e70dd2009c014401580161b9c37480270eb200a2008c00b004e00d401780b7079e0042009c00b004e00b401a80b70786014a008c15b20b5003e232804c801700dc0058027005a003c0178041002d003e00786e30002015a007c001001e009c07e8027001e00040808011006a05ec0c7801c8023000401a8027002601bc00885d71bf2012a008c013005a00540208010802b003c0138019002a040200cc00f004e006400a80fc803300d40bd800f004e065400180158dc60012009c0270046003e0138759005e0036770804a8003000400f40099ea63f542e1800c800f12cc2fb4005802600060178035000a05ec00080190076001c08f80c90072012401e86e90daa010c00780471e4d001e0108005807a001c01d8105000a11cc07f8e6f1cbe044c26b8d12800f000400c803b05a224a408f4001807a000401d8e688003041400284730076001c000828f0061001e0038105007600f400d8008800f00ec012803d000d001601d802b1e4a00f400280070b8604140198ecd1d96054400a80291d5a044c26b8d16806700ec0158f25007a001400385c3020a39b40a88031802a0022003ce690cfe39ba002c02b003200ec31785030062001400340318bea009601e803b1cd9001e0848025000d00ae87e8059207d008602c803f0cf1006e00c81050035005600c8105002900660248039020a006404785cd004200b47ea402980563ab474b80291995008601e802080330064082803d005a1874010c03b008a046408280fe8033010c2b980450232041401080f302ca0062010c02d007a00c4021810f006604d402c8f0700a219e4219818300f600ec32180208067013c018817b0076041408c8045014a00cc0c68d56809f010c08280199faa3d4c2e78019005e13e2023c05500b61452015c02b01a6037c663400f805e00b42b9805d12c2003a022c105206e3b842e28047011e01242848043801615da018c105006100ae66b80d91d41004e01d8e668023427c021843302f20de2001c0651a7900060338659051e013c0348469053e00d4017802d0dce1b8c36886db02f602dc12080cf0002018482d80b100260044015804500be000c08587130eda3d840318d351d0e39dc1048e7c80c705ec0ca806301f5018600c809900c101a6147803d006a00bc37386e302f6054404980f500fa116c0cc818f18e5019e273804f809e1962009c013015a019669d806381a634e2000c0e900010186055800080bf0274000405d8146000202dc0d50001015e110800080ab118400040519f7a0002027c833000101366b98000809720bc00040498b5a0002023c581000101062cb8000807b16d400040398b62000201bc583000100d62a78000806718bc05280df0052394a017c547000100b62a08000804f1534000400b80021534005402381261b8c078401f890a000200ecd611ac6034c6b2401b8c4600567a7803b00e602ca000c035000a01a400080f9087a00b400a817a8003001403480050152027c07c8085003608d400083dd0f46021c00f871b003a087c2a483dd0f46021c04581032242009a00ec1070039007e054809f009500060c2800100450076000822e8037001401640099cbe034c72b4001801216743878001001200dc00e8069003605c400f8501005e0f0c2a480c1007900760048f07001200042ce8433043a000400480371f3e007c280801b005e16742198069063a0e9c0bd83c3207e00740ee8217223602bc6c983a904210026000803700650006004801f000200bc0864001800a002400f800100120014053802f02f601a401c83a9009500e600480a700960014017803902f601a41ee87a3010e1e7c3c081e50cbe1aec00d83c3043e093c09d819f02ba45f201cc0090067001438d8084805f00248098014805b025404d4025a1b2198c790401b803600bc02d85970b0600b4012882f0392037406b80b500b900be041801b805e006c0488009014d006e01780bf0036051c0aa80330076018419d831b009a027409180590cf201ec01d80210b6a190a019c02f08a2105c09e817b009200e40208033008e31ec028805680670104024802f017e05542288417027a160c01980e504ae2e54062852c808300bc05f815508a2105c09e8583014200cc87980e504ae3ef406283fd0a5900e624280f6805f00bc0bd804f00720104028c54d011501260028096808303e4023800518f6010423b832080830f6c63e80c700d500e60bd800500be013c017803907b6453201cc17b000a017c02780f9009200bc0208d93007231f40448054807300e47fd8fda808310cc02780f9009200bc0bd804100a2015400280f906421ba405d4055800a03e40d281c70812018c02a80e30641015605c805480c7001406d832080ab00140d2901d1dba0602020c039008206b40e94051809e03e40179148809f0124017817b00aa00240708fc701ba016401d800500a20ef404083db009e364a02ac049005e001403180e300a9018e00f80470b060124017817b000a0ef41ed805705c200cc7d4848f1f7e0d847d681c880af007c00280710356033407382b91b2501460708fc701ba01640028583077a019c1ed8c7d009f) (ReplayFast.packedGroup 1 0x60004013802d005e00240064003800200bc0034001802a000400586e9004e00b401a800f000a0044009800302f5001600586e70009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30540 : (runProg 6 (evenMask 217) (s30540,get4 s30540 0) p30540).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h62 h64 h78 h79 h80 h102 h103 h108 h120 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30540 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z921,(R (R Z5406 u62 62) u126 126),Z921,Z921⟩,⟨(R u93 Z1495 93),Z6520,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2556 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,Z4318,Z141,Z141⟩,⟨Z1037,Z5566,Z1037,Z1037⟩,⟨Z1789,(R Z6784 u80 80),Z1789,Z1789⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7706 u40 40),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z364,Z4786,Z364,Z364⟩,⟨Z1200,Z5842,Z1200,Z1200⟩,⟨Z2154,(R Z7069 u80 80),Z2154,Z2154⟩,(R Z3235 u64 64)⟩,⟨⟨(R u79 Z557 79),Z4979,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1395,(R Z6248 u24 24),Z1395,Z1395⟩,⟨(R u109 Z2356 109),(R (R Z7410 u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3852,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,Z5448,Z959,Z959⟩,⟨(R u29 Z1557 29),Z6584,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2612 113),(R Z7560 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z178,Z4444,Z178,Z178⟩,⟨Z1101,Z5603,Z1101,Z1101⟩,⟨(R u108 Z1849 108),Z6812,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2997 u126 126),(R Z7758 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4833,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1253 u120 120),(R Z5972 u80 80),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2209,(R Z7191 u80 80),Z2209,Z2209⟩,Z3319⟩,⟨⟨(R Z589 u44 44),Z5011,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1418,(R (R Z6320 u40 40) u80 80),Z1418,Z1418⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R Z7432 u24 24) u80 80),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,(R (R Z5501 u62 62) u126 126),Z989,Z989⟩,⟨(R (R Z1628 u24 24) u64 64),Z6664,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u124 Z2674 124),(R Z7626 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4548 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1138,Z5666,Z1138,Z1138⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6835,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z3038,(R (R Z7811 u40 40) u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4887 u62 62) u126 126),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1336,(R Z6044 u80 80),Z1336,Z1336⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z7286 u64 64),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3363⟩,⟨⟨(R u78 Z714 78),Z5329,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u124 Z1446 124),Z6380,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u49 Z2505 49),(R Z7456 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4114 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1019,Z5531,Z1019,Z1019⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6748,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2789 56),(R (R Z7661 u24 24) u40 40),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4686 u62 62) u126 126),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1172 u24 24),(R (R Z5736 u62 62) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2074,(R Z6932 u80 80),Z2074,Z2074⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z528,Z4951,Z528,Z528⟩,⟨Z1359,(R Z6140 u40 40),Z1359,Z1359⟩,⟨(R u45 Z2306 45),(R Z7354 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3434⟩,⟨⟨Z796,Z5363,Z796,Z796⟩,⟨(R u29 Z1473 29),(R Z6448 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,(R Z7481 u80 80),Z2522,Z2522⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z925,(R (R Z5417 u62 62) u126 126),Z925,Z925⟩,⟨(R u29 Z1501 29),Z6533,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2576 49),(R Z7521 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z158,Z4352,Z158,Z158⟩,⟨Z1041,(R (R Z5575 u62 62) u126 126),Z1041,Z1041⟩,⟨(R Z1813 u103 103),(R Z6789 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z7711 u40 40) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4792,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1232,(R (R Z5862 u62 62) u126 126),Z1232,Z1232⟩,⟨(R u108 Z2164 108),(R Z7077 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3246⟩,⟨⟨Z567,Z4984,Z567,Z567⟩,⟨Z1403,Z6288,Z1403,Z1403⟩,⟨(R u45 Z2383 45),(R (R Z7415 u40 40) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3857,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,Z5459,Z968,Z968⟩,⟨(R u93 Z1580 93),(R Z6600 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),(R Z7575 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z184,Z4472,Z184,Z184⟩,⟨(R Z1118 u24 24),Z5616,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1853 108),(R Z6819 u24 24),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z3020 u60 60),(R Z7772 u40 40),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4839,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5988,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2214 u44 44),(R Z7200 u80 80),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3325⟩,⟨⟨Z594,(R Z5028 u102 102),Z594,Z594⟩,⟨Z1425,(R Z6336 u80 80),Z1425,Z1425⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R Z7438 u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R Z5512 u102 102),Z997,Z997⟩,⟨(R (R Z1632 u24 24) u64 64),Z6680,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2714 113),(R Z7638 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4568,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,(R (R (R Z5678 u62 62) u102 102) u126 126),Z1143,Z1143⟩,⟨Z1941,(R Z6848 u40 40),Z1941,Z1941⟩,⟨(R u124 Z3080 124),Z7835,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u78 Z492 78),Z4897,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1345,Z6064,Z1345,Z1345⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z7298 u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3394⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5341,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1451,Z6396,Z1451,Z1451⟩,⟨(R u113 Z2509 113),(R (R Z7462 u40 40) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4270,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,Z5536,Z1025,Z1025⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6759,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u39 Z2801 39),(R (R Z7677 u24 24) u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4703 u62 62) u126 126),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1179,(R (R Z5745 u62 62) u126 126),Z1179,Z1179⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z6938 u40 40) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R Z537 u15 15),(R Z4957 u102 102),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1369,Z6184,Z1369,Z1369⟩,⟨(R u109 Z2315 109),Z7390,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5372,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),(R (R Z6464 u24 24) u40 40),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2526 49),(R Z7486 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,(R (R Z5429 u62 62) u126 126),Z931,Z931⟩,⟨(R u93 Z1528 93),Z6548,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2588 49),(R Z7541 u40 40),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z163,Z4374,Z163,Z163⟩,⟨(R u29 Z1057 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R Z6794 u24 24),Z1818,Z1818⟩,⟨Z2946,(R Z7726 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z385,(R Z4804 u102 102),Z385,Z385⟩,⟨Z1239,Z5902,Z1239,Z1239⟩,⟨(R u108 Z2177 108),(R Z7107 u24 24),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3261⟩,⟨⟨Z573,Z4990,Z573,Z573⟩,⟨Z1409,(R (R Z6301 u24 24) u80 80),Z1409,Z1409⟩,⟨(R u45 Z2394 45),(R (R Z7422 u64 64) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,(R Z5474 u102 102),Z972,Z972⟩,⟨(R u93 Z1590 93),(R Z6615 u40 40),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2634 56),Z7582,(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z189,Z4516,Z189,Z189⟩,⟨Z1124,(R (R Z5641 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u108 Z1858 108),(R Z6824 u24 24),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z3024 u60 60),(R Z7793 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4850 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,Z6008,Z1304,Z1304⟩,⟨(R u108 Z2222 108),(R (R Z7237 u24 24) u64 64),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3337⟩,⟨⟨(R u108 Z601 108),(R (R Z5049 u62 62) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1438 u60 60),Z6352,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u108 Z2472 108),(R (R Z7443 u64 64) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5520,Z1004,Z1004⟩,⟨Z1647,(R Z6688 u64 64),Z1647,Z1647⟩,⟨(R u56 Z2750 56),(R (R Z7642 u24 24) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z263,(R Z4596 u102 102),Z263,Z263⟩,⟨Z1147,(R (R Z5696 u62 62) u126 126),Z1147,Z1147⟩,⟨(R Z1950 u40 40),(R Z6859 u40 40),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7846,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z499,Z4939,Z499,Z499⟩,⟨Z1350,(R Z6100 u64 64),Z1350,Z1350⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7312 u40 40),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3410⟩,⟨⟨(R u79 Z768 79),(R (R Z5350 u62 62) u126 126),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨(R u124 Z1455 124),Z6412,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2513 113),(R (R Z7466 u40 40) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4276,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R Z5542 u102 102),Z1029,Z1029⟩,⟨Z1736,Z6768,Z1736,Z1736⟩,⟨Z2831,(R (R Z7686 u24 24) u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u79 Z334 79),Z4735,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1183,(R (R Z5781 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u45 Z2095 45),(R Z6951 u40 40),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u79 Z543 79),Z4966,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1381,Z6200,Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R Z7400 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5377,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R Z6484 u24 24),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2531 49),Z7490,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5438,Z936,Z936⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6564,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2602 113),(R (R Z7545 u40 40) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z167,Z4422,Z167,Z167⟩,⟨(R u93 Z1082 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z6801,Z1834,Z1834⟩,⟨(R Z2970 u60 60),(R Z7742 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z392,Z4821,Z392,Z392⟩,⟨(R Z1249 u120 120),Z5956,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2189,Z7165,Z2189,Z2189⟩,(R u124 Z3309 124)⟩,⟨⟨Z582,Z4997,Z582,Z582⟩,⟨Z1413,(R Z6312 u80 80),Z1413,Z1413⟩,⟨(R u109 Z2420 109),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z5489,Z984,Z984⟩,⟨(R u93 Z1594 93),(R (R Z6625 u40 40) u64 64),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2652 u60 60),(R Z7607 u40 40),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z193,Z4532,Z193,Z193⟩,⟨Z1133,(R (R Z5652 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1863,Z6830,Z1863,Z1863⟩,⟨(R u124 Z3031 124),(R Z7806 u40 40),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z459,(R Z4871 u102 102),Z459,Z459⟩,⟨Z1323,Z6024,Z1323,Z1323⟩,⟨Z2235,(R Z7249 u40 40),Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u108 Z611 108),(R Z5318 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1442,Z6368,Z1442,Z1442⟩,⟨(R u49 Z2490 49),(R Z7451 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4080,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1014 u24 24),Z5525,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1656 u80 80),(R Z6700 u64 64),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7654 u24 24),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z276,(R (R (R Z4616 u62 62) u102 102) u126 126),Z276,Z276⟩,⟨Z1167,(R (R Z5707 u62 62) u126 126),Z1167,Z1167⟩,⟨(R (R u39 Z1998 39) u40 40),Z6874,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u78 Z504 78),(R Z4943 u102 102),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1355,(R Z6124 u24 24),Z1355,Z1355⟩,⟨(R u45 Z2300 45),(R Z7341 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3422⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5357,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u124 Z1459 124),Z6432,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2517 113),(R Z7477 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4306 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1033,(R Z5552 u102 102),Z1033,Z1033⟩,⟨Z1762,(R Z6780 u80 80),Z1762,Z1762⟩,⟨(R (R Z2837 u103 103) u120 120),Z7691,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z353,(R Z4742 u102 102),Z353,Z353⟩,⟨Z1193,(R (R (R Z5805 u62 62) u102 102) u126 126),Z1193,Z1193⟩,⟨Z2133,(R Z7011 u40 40),Z2133,Z2133⟩,Z3211⟩,⟨⟨(R u79 Z550 79),Z4973,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,Z6220,Z1388,Z1388⟩,⟨Z2329,(R Z7406 u80 80),Z2329,Z2329⟩,Z3512⟩,⟨⟨Z904,(R (R (R Z5388 u62 62) u102 102) u126 126),Z904,Z904⟩,⟨(R u93 Z1489 93),Z6500,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),(R Z7500 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z922,Z5407,Z922,Z922⟩,⟨(R u93 Z1497 93),Z6524,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),(R Z7514 u40 40),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z146,Z4326,Z146,Z146⟩,⟨Z1038,Z5567,Z1038,Z1038⟩,⟨Z1801,(R (R Z6785 u40 40) u80 80),Z1801,Z1801⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7707 u40 40),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z374 u24 24),Z4787,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1228,(R (R Z5845 u62 62) u126 126),Z1228,Z1228⟩,⟨Z2156,(R (R Z7070 u24 24) u80 80),Z2156,Z2156⟩,Z3237⟩,⟨⟨Z562,Z4980,Z562,Z562⟩,⟨Z1396,(R Z6264 u40 40),Z1396,Z1396⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7411 u24 24) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,Z5449,Z960,Z960⟩,⟨(R u29 Z1564 29),Z6588,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),(R Z7563 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z180,Z4450,Z180,Z180⟩,⟨Z1112,(R (R Z5606 u62 62) u126 126),Z1112,Z1112⟩,⟨Z1850,Z6813,Z1850,Z1850⟩,⟨Z2999,Z7761,Z2999,Z2999⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4836 u62 62) u126 126),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1254,Z5976,Z1254,Z1254⟩,⟨(R Z2210 u44 44),(R (R Z7194 u40 40) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3320⟩,⟨⟨(R Z590 u44 44),(R (R Z5019 u62 62) u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1419,(R Z6328 u80 80),Z1419,Z1419⟩,⟨(R (R Z2457 u40 40) u44 44),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R Z2457 u40 40) u44 44),(R (R Z2457 u40 40) u44 44)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,Z5502,Z991,Z991⟩,⟨(R Z1629 u64 64),Z6668,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2677 u120 120),(R Z7629 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4550,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1139,(R (R Z5670 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u109 Z1917 109),(R Z6838 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3044,(R Z7813 u40 40),Z3044,Z3044⟩⟩,⟨⟨(R u78 Z486 78),Z4888,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1341,Z6052,Z1341,Z1341⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7294 u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3373⟩,⟨⟨(R u78 Z716 78),Z5335,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u124 Z1448 124),Z6384,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2506 113),(R Z7457 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4116 u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1020,Z5532,Z1020,Z1020⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6749 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7662 u24 24) u40 40),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u78 Z290 78),Z4692,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1173 u24 24),Z5738,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6933 u80 80),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R Z533 u15 15),Z4953,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1360,Z6148,Z1360,Z1360⟩,⟨(R u45 Z2312 45),(R Z7362 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439⟩,⟨⟨Z797,(R Z5364 u102 102),Z797,Z797⟩,⟨(R u29 Z1474 29),(R Z6452 u24 24),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2523 49),(R (R Z7482 u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5419,Z926,Z926⟩,⟨(R u29 Z1502 29),Z6535,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2577 49),(R Z7523 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z159,(R (R Z4362 u62 62) u126 126),Z159,Z159⟩,⟨Z1042,Z5576,Z1042,Z1042⟩,⟨(R Z1814 u103 103),(R Z6791 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2933 113),Z7718,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,Z4794,Z380,Z380⟩,⟨Z1233,(R (R Z5868 u62 62) u126 126),Z1233,Z1233⟩,⟨Z2171,(R Z7078 u80 80),Z2171,Z2171⟩,Z3258⟩,⟨⟨Z568,Z4985,Z568,Z568⟩,⟨Z1406,(R Z6292 u64 64),Z1406,Z1406⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7417 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3564⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨Z969,(R (R Z5462 u62 62) u126 126),Z969,Z969⟩,⟨(R u93 Z1581 93),(R Z6608 u40 40),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),(R Z7576 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,Z4476,Z186,Z186⟩,⟨(R Z1119 u24 24),(R Z5620 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,(R Z6820 u24 24),Z1854,Z1854⟩,⟨(R Z3021 u60 60),(R (R Z7775 u40 40) u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z429,Z4844,Z429,Z429⟩,⟨(R u93 Z1287 93),Z5992,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2217 108),(R Z7207 u40 40),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3326⟩,⟨⟨(R u108 Z595 108),(R (R Z5040 u62 62) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1427,(R Z6340 u80 80),Z1427,Z1427⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R Z7439 u80 80),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,Z5515,Z998,Z998⟩,⟨Z1637,Z6681,Z1637,Z1637⟩,⟨(R u113 Z2719 113),(R Z7639 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4570,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1144,(R Z5679 u102 102),Z1144,Z1144⟩,⟨Z1943,(R Z6855 u64 64),Z1943,Z1943⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7836 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4903 u62 62) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1347,Z6068,Z1347,Z1347⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z7299 u40 40) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3395⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5342,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u124 Z1452 124),(R Z6400 u64 64),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2510 113),(R (R Z7463 u40 40) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4273,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1026,Z5537,Z1026,Z1026⟩,⟨Z1712,(R Z6764 u80 80),Z1712,Z1712⟩,⟨(R u39 Z2803 39),(R Z7680 u24 24),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4704 u62 62) u126 126),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨Z1180,Z5746,Z1180,Z1180⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6941 u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3100 124)⟩,⟨⟨(R Z538 u15 15),Z4961,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1370,(R Z6188 u24 24),Z1370,Z1370⟩,⟨(R u109 Z2316 109),(R Z7391 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5373 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1480 29),(R Z6472 u24 24),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2528 49),(R (R Z7487 u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3837,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z932,Z5430,Z932,Z932⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6552,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2589 49),(R Z7542 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z164,Z4378,Z164,Z164⟩,⟨(R u93 Z1070 93),Z5587,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z6795,Z1821,Z1821⟩,⟨Z2956,(R Z7729 u64 64),Z2956,Z2956⟩⟩,⟨⟨Z386,(R (R Z4811 u62 62) u126 126),Z386,Z386⟩,⟨Z1241,(R Z5922 u40 40),Z1241,Z1241⟩,⟨(R u108 Z2178 108),(R (R Z7117 u24 24) u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3263⟩,⟨⟨Z576,Z4991,Z576,Z576⟩,⟨Z1410,(R (R Z6303 u24 24) u80 80),Z1410,Z1410⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7423 u24 24) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z5475 u102 102),Z979,Z979⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6616 u40 40),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u56 Z2635 56),Z7583,(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z190,(R Z4518 u102 102),Z190,Z190⟩,⟨Z1125,Z5642,Z1125,Z1125⟩,⟨(R u108 Z1859 108),(R Z6825 u24 24),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 Z3026 124),(R Z7803 u40 40),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4857 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,Z6012,Z1307,Z1307⟩,⟨(R u108 Z2223 108),Z7238,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3339⟩,⟨⟨Z605,Z5050,Z605,Z605⟩,⟨(R Z1439 u60 60),(R Z6356 u24 24),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u108 Z2473 108),(R Z7444 u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5521,Z1005,Z1005⟩,⟨Z1650,Z6692,Z1650,Z1650⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7643 u24 24),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4602 u102 102),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1148,Z5697,Z1148,Z1148⟩,⟨(R u39 Z1989 39),(R (R Z6862 u40 40) u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3085 124),(R Z7848 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z501,Z4940,Z501,Z501⟩,⟨Z1351,Z6104,Z1351,Z1351⟩,⟨(R u108 Z2290 108),(R Z7320 u24 24),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3413⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5351,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1456,Z6416,Z1456,Z1456⟩,⟨(R u113 Z2514 113),(R (R (R Z7467 u40 40) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4278 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1030,Z5544,Z1030,Z1030⟩,⟨(R Z1759 u102 102),(R Z6771 u40 40),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7687 u24 24) u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z4736,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1184,(R (R Z5788 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R Z6971 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u79 Z544 79),Z4967,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1383,(R Z6204 u40 40),Z1383,Z1383⟩,⟨(R u109 Z2323 109),(R Z7402 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5380 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),(R Z6488 u24 24),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2532 49),(R Z7493 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z941,(R (R Z5441 u62 62) u126 126),Z941,Z941⟩,⟨Z1553,(R Z6568 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2603 113),Z7552,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z173,Z4426,Z173,Z173⟩,⟨(R u93 Z1083 93),Z5597,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1845,(R Z6805 u64 64),Z1845,Z1845⟩,⟨(R u124 Z2976 124),(R Z7743 u40 40),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z395,(R (R Z4824 u62 62) u126 126),Z395,Z395⟩,⟨(R Z1250 u120 120),Z5960,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2203,(R Z7173 u80 80),Z2203,Z2203⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z586,(R (R Z5000 u62 62) u126 126),Z586,Z586⟩,⟨Z1414,(R Z6316 u80 80),Z1414,Z1414⟩,⟨(R u109 (R u79 Z2421 79) 109),(R (R Z7428 u24 24) u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R (R Z5492 u62 62) u126 126),Z985,Z985⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z6628 u40 40) u64 64),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u124 Z2662 124),Z7618,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z194,Z4534,Z194,Z194⟩,⟨Z1134,(R Z5654 u102 102),Z1134,Z1134⟩,⟨(R u108 Z1864 108),(R Z6831 u40 40),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 Z3032 124),(R Z7808 u40 40),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z475,(R (R (R Z4874 u62 62) u102 102) u126 126),Z475,Z475⟩,⟨Z1327,(R Z6028 u64 64),Z1327,Z1327⟩,⟨Z2241,(R Z7257 u40 40),Z2241,Z2241⟩,Z3355⟩,⟨⟨(R Z612 u80 80),Z5320,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1443 124),(R Z6369 u40 40),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2492 49),(R (R Z7452 u64 64) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4084,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1016,Z5526,Z1016,Z1016⟩,⟨(R Z1657 u80 80),Z6704,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7657 u24 24),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4620 u102 102),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R Z1169 u24 24),(R (R Z5715 u62 62) u126 126),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u39 Z1999 39) u40 40),Z6876,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z509,Z4946,Z509,Z509⟩,⟨Z1356,Z6128,Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R (R Z7342 u24 24) u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3424⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5358,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1460,Z6436,Z1460,Z1460⟩,⟨(R u113 Z2518 113),(R (R Z7478 u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4308 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1034,(R Z5554 u102 102),Z1034,Z1034⟩,⟨(R Z1763 u102 102),(R (R Z6781 u24 24) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7696 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z354,Z4746,Z354,Z354⟩,⟨Z1195,(R (R (R Z5809 u62 62) u102 102) u126 126),Z1195,Z1195⟩,⟨Z2136,Z7029,Z2136,Z2136⟩,(R Z3232 u64 64)⟩,⟨⟨(R u79 Z551 79),Z4974,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z6224,Z1389,Z1389⟩,⟨(R u45 Z2330 45),(R Z7407 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩,⟨⟨Z906,Z5398,Z906,Z906⟩,⟨(R u93 Z1490 93),(R Z6504 u40 40),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),(R Z7501 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3797,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z923,(R (R Z5410 u62 62) u126 126),Z923,Z923⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6528,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2558 113),Z7516,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z147,Z4332,Z147,Z147⟩,⟨Z1039,(R (R Z5570 u62 62) u126 126),Z1039,Z1039⟩,⟨Z1811,(R Z6787 u80 80),Z1811,Z1811⟩,⟨(R u49 Z2895 49),(R Z7708 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4789,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1229,(R (R Z5852 u62 62) u126 126),Z1229,Z1229⟩,⟨(R Z2158 u44 44),(R Z7073 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3242⟩,⟨⟨Z565,Z4981,Z565,Z565⟩,⟨Z1400,Z6272,Z1400,Z1400⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7412 u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3855,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R (R Z5452 u62 62) u126 126),Z962,Z962⟩,⟨(R u29 Z1566 29),Z6592,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),(R Z7567 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,(R (R Z4462 u62 62) u126 126),Z181,Z181⟩,⟨Z1114,Z5607,Z1114,Z1114⟩,⟨Z1851,(R Z6817 u64 64),Z1851,Z1851⟩,⟨Z3011,(R Z7770 u40 40),Z3011,Z3011⟩⟩,⟨⟨(R Z405 u80 80),Z4837,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1255 29),Z5980,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),(R Z7197 u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3323⟩,⟨⟨(R Z591 u44 44),(R Z5022 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1421,(R Z6332 u80 80),Z1421,Z1421⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z7435 u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z5508 u62 62) u126 126),Z992,Z992⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z6672 u64 64),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u49 Z2682 49),(R Z7634 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4552,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z5671,Z1140,Z1140⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6840 u40 40),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z3051,(R (R Z7814 u40 40) u64 64),Z3051,Z3051⟩⟩,⟨⟨Z488,(R (R Z4892 u62 62) u126 126),Z488,Z488⟩,⟨Z1342,(R Z6056 u24 24),Z1342,Z1342⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7295 u24 24) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3375⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5339,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u124 Z1449 124),Z6388,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2507 113),(R Z7459 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4254,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1021,(R Z5533 u102 102),Z1021,Z1021⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6752 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2796 56),(R (R Z7663 u24 24) u40 40),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4701 u62 62) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1175,(R (R Z5741 u62 62) u126 126),Z1175,Z1175⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z6934 u24 24) u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z534 u15 15),Z4954,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1362,(R Z6168 u64 64),Z1362,Z1362⟩,⟨(R u109 Z2313 109),(R Z7371 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3471⟩,⟨⟨(R (R Z798 u14 14) u15 15),Z5366,(R (R Z798 u14 14) u15 15),(R (R Z798 u14 14) u15 15)⟩,⟨(R u29 Z1475 29),(R Z6456 u24 24),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2524 49),(R Z7484 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z5424,Z927,Z927⟩,⟨(R u29 Z1505 29),Z6536,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),(R Z7531 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z161,(R (R Z4364 u62 62) u126 126),Z161,Z161⟩,⟨(R u29 Z1044 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1815,(R (R Z6792 u64 64) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2934 113),(R Z7722 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z382,(R (R Z4797 u62 62) u126 126),Z382,Z382⟩,⟨Z1235,Z5874,Z1235,Z1235⟩,⟨(R u108 Z2173 108),(R Z7080 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3259⟩,⟨⟨Z570,Z4986,Z570,Z570⟩,⟨Z1407,(R Z6296 u80 80),Z1407,Z1407⟩,⟨(R u45 Z2385 45),(R Z7419 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,(R Z5464 u102 102),Z970,Z970⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6612 u40 40),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨Z2626,(R (R Z7577 u24 24) u64 64),Z2626,Z2626⟩⟩,⟨⟨Z187,Z4494,Z187,Z187⟩,⟨(R Z1121 u24 24),(R (R (R Z5623 u62 62) u102 102) u126 126),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1855 108),(R (R Z6821 u24 24) u40 40),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z3022 u60 60),(R Z7786 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4847 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z5996,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2219 108),Z7216,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3333⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨Z1430,(R Z6344 u80 80),Z1430,Z1430⟩,⟨(R u108 Z2466 108),(R Z7441 u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4044 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,Z5516,Z999,Z999⟩,⟨Z1641,Z6683,Z1641,Z1641⟩,⟨(R u113 Z2720 113),(R Z7640 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R (R Z4584 u62 62) u126 126),Z247,Z247⟩,⟨Z1145,(R (R Z5691 u62 62) u126 126),Z1145,Z1145⟩,⟨(R Z1947 u40 40),(R Z6857 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z3082 124),(R Z7839 u64 64),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u78 Z497 78),Z4937,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1348,(R Z6072 u40 40),Z1348,Z1348⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7303 u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3397⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5343 u102 102),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1453,(R Z6404 u24 24),Z1453,Z1453⟩,⟨(R u113 Z2511 113),(R (R Z7464 u40 40) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4274,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R (R Z5540 u62 62) u126 126),Z1027,Z1027⟩,⟨Z1723,Z6766,Z1723,Z1723⟩,⟨(R u39 Z2807 39),(R (R Z7681 u24 24) u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4730 u62 62) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,(R (R Z5752 u62 62) u126 126),Z1181,Z1181⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6943 u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3105⟩,⟨⟨(R u79 Z539 79),(R (R Z4964 u62 62) u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1375,Z6192,Z1375,Z1375⟩,⟨(R u109 Z2318 109),(R Z7398 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3495⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5375,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1481 29),(R Z6476 u24 24),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2529 49),(R (R Z7488 u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z5432,Z933,Z933⟩,⟨(R u93 Z1531 93),Z6556,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2590 49),(R Z7543 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z165,(R (R Z4414 u62 62) u126 126),Z165,Z165⟩,⟨(R u93 Z1076 93),(R Z5589 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R Z6798 u40 40),Z1822,Z1822⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7733 u40 40),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z389,Z4812,Z389,Z389⟩,⟨Z1244,Z5942,Z1244,Z1244⟩,⟨Z2182,(R Z7147 u40 40),Z2182,Z2182⟩,(R u124 Z3296 124)⟩,⟨⟨Z577,Z4992,Z577,Z577⟩,⟨Z1411,(R (R Z6304 u24 24) u80 80),Z1411,Z1411⟩,⟨(R u109 Z2411 109),(R (R Z7424 u24 24) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5476 u102 102),Z980,Z980⟩,⟨(R u93 Z1592 93),(R Z6620 u40 40),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2640 56),(R Z7587 u64 64),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z191,(R Z4520 u102 102),Z191,Z191⟩,⟨Z1128,(R (R Z5645 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u108 Z1861 108),(R (R Z6828 u24 24) u64 64),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 Z3029 124),(R Z7804 u40 40),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4866 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,Z6016,Z1321,Z1321⟩,⟨(R u108 Z2224 108),(R Z7240 u40 40),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3351⟩,⟨⟨(R u108 Z606 108),(R (R Z5056 u62 62) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1440,Z6360,Z1440,Z1440⟩,⟨(R u108 Z2478 108),(R (R Z7445 u40 40) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3642⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,⟨Z1009,Z5522,Z1009,Z1009⟩,⟨(R Z1653 u80 80),Z6696,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7646 u24 24),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z270,(R Z4604 u102 102),Z270,Z270⟩,⟨Z1160,(R (R Z5700 u62 62) u126 126),Z1160,Z1160⟩,⟨(R u39 Z1994 39),Z6869,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7850 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u78 Z502 78),Z4941,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1353,(R Z6112 u80 80),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z7332 u24 24),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3417⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5352,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u124 Z1457 124),(R Z6420 u40 40),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2515 113),(R Z7474 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4280 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1031,(R (R Z5549 u62 62) u126 126),Z1031,Z1031⟩,⟨(R Z1760 u102 102),Z6775,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2835 u120 120),Z7688,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4738,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1187,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1187,Z1187⟩,⟨(R u109 Z2116 109),(R (R Z6974 u24 24) u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u79 Z545 79),Z4968,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1384,Z6212,Z1384,Z1384⟩,⟨(R u109 Z2325 109),(R (R Z7403 u40 40) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505⟩,⟨⟨Z883,Z5381,Z883,Z883⟩,⟨(R u93 Z1486 93),(R (R Z6492 u24 24) u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2549 113),Z7495,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,Z5442,Z957,Z957⟩,⟨(R u29 Z1554 29),(R Z6572 u40 40),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2604 113),(R Z7556 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z175,Z4432,Z175,Z175⟩,⟨Z1091,(R Z5599 u102 102),Z1091,Z1091⟩,⟨(R u108 Z1846 108),(R Z6806 u24 24),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2987 124),(R Z7744 u40 40),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z398,Z4825,Z398,Z398⟩,⟨(R Z1251 u120 120),Z5964,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2204,Z7177,Z2204,Z2204⟩,Z3317⟩,⟨⟨(R Z587 u44 44),Z5007,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1415,(R (R Z6317 u40 40) u80 80),Z1415,Z1415⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R Z7429 u24 24) u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R Z5497 u62 62) u126 126),Z986,Z986⟩,⟨Z1606,Z6656,Z1606,Z1606⟩,⟨(R u124 Z2663 124),Z7623,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4536,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,Z5658,Z1135,Z1135⟩,⟨Z1867,Z6833,Z1867,Z1867⟩,⟨(R u124 Z3034 124),(R Z7809 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4875 u102 102),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1328,Z6032,Z1328,Z1328⟩,⟨(R u108 Z2269 108),(R Z7266 u40 40),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3357⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5325 u62 62) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,(R Z6371 u40 40),Z1444,Z1444⟩,⟨(R u49 Z2493 49),(R (R Z7453 u40 40) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4086 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z5527,Z1017,Z1017⟩,⟨(R Z1658 u80 80),(R Z6708 u64 64),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7658 u24 24),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z284 78),Z4654,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1170 u24 24),(R Z5718 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z6877 u64 64),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R u124 Z3091 124)⟩,⟨⟨Z512,Z4947,Z512,Z512⟩,⟨Z1357,Z6132,Z1357,Z1357⟩,⟨(R u45 Z2303 45),(R Z7345 u40 40),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3427⟩,⟨⟨Z794,(R (R Z5361 u62 62) u126 126),Z794,Z794⟩,⟨(R u29 Z1468 29),Z6440,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2519 113),(R Z7479 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4312,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,(R (R (R Z5557 u62 62) u102 102) u126 126),Z1035,Z1035⟩,⟨Z1765,(R Z6782 u80 80),Z1765,Z1765⟩,⟨(R Z2839 u103 103),(R Z7697 u40 40),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z355,(R (R Z4749 u62 62) u126 126),Z355,Z355⟩,⟨Z1196,(R (R (R Z5816 u62 62) u102 102) u126 126),Z1196,Z1196⟩,⟨Z2144,(R Z7053 u80 80),Z2144,Z2144⟩,(R Z3233 u64 64)⟩,⟨⟨(R u79 Z555 79),(R (R Z4977 u62 62) u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1391,Z6228,Z1391,Z1391⟩,⟨(R u45 Z2331 45),(R Z7408 u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩,⟨⟨Z907,(R (R Z5401 u62 62) u126 126),Z907,Z907⟩,⟨(R u93 Z1492 93),Z6512,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),(R (R Z7504 u24 24) u40 40),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z5411,Z924,Z924⟩,⟨Z1500,(R Z6532 u64 64),Z1500,Z1500⟩,⟨Z2575,Z7517,Z2575,Z2575⟩⟩,⟨⟨Z148,Z4350,Z148,Z148⟩,⟨Z1040,Z5571,Z1040,Z1040⟩,⟨(R Z1812 u103 103),(R Z6788 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2916,(R Z7709 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4790 u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1230,(R (R Z5855 u62 62) u126 126),Z1230,Z1230⟩,⟨(R Z2159 u44 44),(R (R Z7074 u40 40) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3245⟩,⟨⟨Z566,(R Z4982 u102 102),Z566,Z566⟩,⟨Z1402,Z6280,Z1402,Z1402⟩,⟨Z2382,(R Z7414 u80 80),Z2382,Z2382⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3856,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z5453,Z967,Z967⟩,⟨(R u29 Z1568 29),Z6596,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2615 113),(R Z7572 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z183,Z4470,Z183,Z183⟩,⟨(R Z1116 u24 24),(R (R Z5615 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1852 108),(R Z6818 u24 24),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z3018,(R Z7771 u40 40),Z3018,Z3018⟩⟩,⟨⟨Z406,Z4838,Z406,Z406⟩,⟨(R u93 Z1281 93),(R Z5984 u24 24),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),(R Z7199 u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3324⟩,⟨⟨Z593,(R (R (R Z5027 u62 62) u102 102) u126 126),Z593,Z593⟩,⟨Z1424,(R Z6333 u80 80),Z1424,Z1424⟩,⟨(R (R Z2459 u40 40) u64 64),(R (R Z7436 u40 40) u80 80),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4016 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5511,Z993,Z993⟩,⟨(R (R Z1631 u24 24) u64 64),Z6676,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2708 113),(R Z7637 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4556 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1142,(R Z5675 u102 102),Z1142,Z1142⟩,⟨Z1930,(R Z6847 u64 64),Z1930,Z1930⟩,⟨(R u124 Z3079 124),Z7833,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4896 u62 62) u126 126),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1344,Z6060,Z1344,Z1344⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7296 u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3392⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z5340,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1450,Z6392,Z1450,Z1450⟩,⟨(R u113 Z2508 113),(R (R Z7460 u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4262,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1022,Z5535,Z1022,Z1022⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6753,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7666 u24 24) u40 40) u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z300,(R (R Z4702 u62 62) u126 126),Z300,Z300⟩,⟨Z1177,Z5742,Z1177,Z1177⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z6935 u80 80),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z536,Z4955,Z536,Z536⟩,⟨Z1368,Z6180,Z1368,Z1368⟩,⟨(R u109 Z2314 109),(R Z7373 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨(R (R Z799 u14 14) u15 15),Z5368,(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨(R u29 Z1476 29),(R Z6460 u24 24),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2525 49),(R (R Z7485 u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z930,Z5425,Z930,Z930⟩,⟨(R u93 Z1527 93),(R Z6540 u40 40),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2579 49),(R Z7540 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z162,Z4366,Z162,Z162⟩,⟨(R u29 Z1056 29),Z5580,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),Z6793,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2942,Z7725,Z2942,Z2942⟩⟩,⟨⟨Z383,Z4798,Z383,Z383⟩,⟨Z1238,Z5886,Z1238,Z1238⟩,⟨(R u108 Z2176 108),(R Z7087 u40 40),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3260⟩,⟨⟨Z571,(R (R Z4989 u62 62) u126 126),Z571,Z571⟩,⟨Z1408,(R Z6300 u80 80),Z1408,Z1408⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z7421 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R Z5471 u62 62) u126 126),Z971,Z971⟩,⟨(R u93 Z1583 93),(R Z6613 u40 40),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2628,(R Z7580 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z188,(R (R Z4506 u62 62) u126 126),Z188,Z188⟩,⟨Z1122,(R Z5624 u102 102),Z1122,Z1122⟩,⟨Z1857,(R Z6823 u24 24),Z1857,Z1857⟩,⟨(R Z3023 u60 60),Z7789,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R Z6000 u40 40),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2220 108),(R Z7227 u24 24),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3335⟩,⟨⟨(R u108 Z600 108),(R (R Z5045 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1437 u60 60),(R (R Z6348 u64 64) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2467 108),(R Z7442 u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R (R Z5519 u62 62) u126 126),Z1003,Z1003⟩,⟨Z1643,Z6684,Z1643,Z1643⟩,⟨Z2734,(R Z7641 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z251,Z4588,Z251,Z251⟩,⟨Z1146,Z5692,Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R Z6858 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z3083 124),Z7844,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z498 78),Z4938,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1349,Z6080,Z1349,Z1349⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7305 u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3399⟩,⟨⟨(R u79 Z767 79),Z5347,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u124 Z1454 124),Z6408,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2512 113),(R (R Z7465 u40 40) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4275,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1028,Z5541,Z1028,Z1028⟩,⟨Z1735,(R Z6767 u24 24),Z1735,Z1735⟩,⟨Z2828,(R (R Z7684 u24 24) u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4732 u62 62) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1182,(R (R (R Z5759 u62 62) u102 102) u126 126),Z1182,Z1182⟩,⟨(R u45 Z2084 45),(R Z6944 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z542,Z4965,Z542,Z542⟩,⟨Z1380,Z6196,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R (R Z7399 u24 24) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5376,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),(R Z6480 u24 24),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2530 49),(R Z7489 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3843,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,(R Z5434 u102 102),Z934,Z934⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6560,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2591 49),(R Z7544 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z166,Z4420,Z166,Z166⟩,⟨(R u93 Z1077 93),Z5593,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z6800,Z1828,Z1828⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7740 u64 64),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z391,(R Z4817 u102 102),Z391,Z391⟩,⟨Z1248,Z5946,Z1248,Z1248⟩,⟨Z2187,(R Z7162 u64 64),Z2187,Z2187⟩,(R u124 Z3297 124)⟩,⟨⟨Z579,(R Z4993 u102 102),Z579,Z579⟩,⟨Z1412,(R Z6308 u80 80),Z1412,Z1412⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z7425 u24 24) u80 80),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R (R (R Z5479 u62 62) u102 102) u126 126),Z983,Z983⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z6624 u40 40),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u56 Z2647 56),(R Z7597 u40 40),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z192,Z4528,Z192,Z192⟩,⟨Z1132,Z5646,Z1132,Z1132⟩,⟨(R u108 Z1862 108),Z6829,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u124 Z3030 124),(R Z7805 u40 40),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4869 u102 102),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1322,Z6020,Z1322,Z1322⟩,⟨(R u108 Z2225 108),Z7243,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3352⟩,⟨⟨(R u108 Z607 108),Z5316,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1441,Z6364,Z1441,Z1441⟩,⟨(R Z2485 u80 80),(R Z7447 u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,⟨(R Z1010 u24 24),(R Z5523 u102 102),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1655 u80 80),(R Z6697 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z7651 u24 24) u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u78 Z275 78),(R (R (R Z4614 u62 62) u102 102) u126 126),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1165,Z5701,Z1165,Z1165⟩,⟨(R u39 Z1996 39),(R Z6873 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R u78 Z503 78),Z4942,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1354,Z6120,Z1354,Z1354⟩,⟨(R u45 Z2299 45),(R Z7337 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3418⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5353,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u124 Z1458 124),Z6428,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2516 113),(R Z7475 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4288,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,Z5550,Z1032,Z1032⟩,⟨(R Z1761 u102 102),(R Z6779 u80 80),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7689 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z349 u103 103),Z4741,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1190,(R Z5801 u102 102),Z1190,Z1190⟩,⟨(R u109 Z2122 109),(R Z6984 u40 40),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z548,(R Z4970 u102 102),Z548,Z548⟩,⟨Z1385,Z6216,Z1385,Z1385⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7405 u80 80),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3506⟩,⟨⟨Z894,(R Z5385 u102 102),Z894,Z894⟩,⟨(R u93 Z1488 93),Z6496,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2550 113),Z7496,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z5445 u102 102),Z958,Z958⟩,⟨(R u29 Z1555 29),Z6580,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2605 113),Z7559,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z177,(R Z4434 u102 102),Z177,Z177⟩,⟨Z1095,Z5602,Z1095,Z1095⟩,⟨Z1848,Z6807,Z1848,Z1848⟩,⟨(R u124 Z2988 124),(R (R Z7747 u40 40) u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z400 u80 80),Z4827,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u120 120),Z5968,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2207,(R (R Z7190 u24 24) u80 80),Z2207,Z2207⟩,Z3318⟩,⟨⟨(R Z588 u44 44),(R (R Z5010 u62 62) u126 126),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1416,(R (R Z6319 u40 40) u80 80),Z1416,Z1416⟩,⟨Z2435,(R (R Z7431 u24 24) u80 80),Z2435,Z2435⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z988,Z5498,Z988,Z988⟩,⟨(R Z1627 u24 24),Z6660,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u124 Z2669 124),Z7625,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z218,(R (R Z4546 u62 62) u126 126),Z218,Z218⟩,⟨Z1137,(R (R Z5661 u62 62) u126 126),Z1137,Z1137⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6834,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z3035 124),(R Z7810 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z483,Z4884,Z483,Z483⟩,⟨Z1335,Z6036,Z1335,Z1335⟩,⟨(R u124 (R u108 Z2271 108) 124),Z7285,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5326,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1445,(R Z6372 u40 40),Z1445,Z1445⟩,⟨(R u49 Z2496 49),(R Z7455 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4113 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,(R (R Z5530 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6712 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2787,(R (R Z7659 u24 24) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z285,Z4672,Z285,Z285⟩,⟨(R Z1171 u24 24),(R (R (R Z5723 u62 62) u102 102) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u39 Z2002 39) u40 40),(R Z6880 u64 64),(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z522,(R (R Z4950 u62 62) u126 126),Z522,Z522⟩,⟨Z1358,Z6136,Z1358,Z1358⟩,⟨(R u45 Z2305 45),Z7349,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3430⟩,⟨⟨Z795,Z5362,Z795,Z795⟩,⟨(R u29 Z1470 29),Z6444,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2521 113),(R Z7480 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4314,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,(R Z5558 u102 102),Z1036,Z1036⟩,⟨(R u39 Z1770 39),(R Z6783 u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u56 Z2841 56),Z7699,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z358,Z4750,Z358,Z358⟩,⟨Z1198,(R (R Z5841 u62 62) u126 126),Z1198,Z1198⟩,⟨Z2145,(R Z7068 u80 80),Z2145,Z2145⟩,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z556 79),Z4978,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,(R Z6232 u64 64),Z1394,Z1394⟩,⟨(R u45 Z2334 45),(R Z7409 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3534⟩,⟨⟨Z920,Z5403,Z920,Z920⟩,⟨(R u93 Z1493 93),Z6516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),(R Z7506 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30540 ok30540)
