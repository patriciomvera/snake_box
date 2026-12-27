import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s38366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 7305739396888977145876) (lf 57349)) (node (lf 221203) (lf 702640711539064848) (lf 8560226106682844512324) (lf 221203)) (node (lf 97926681079912863791333380) (lf 1008923970718318668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1044943975603830854) (lf 7315726437) (lf 7315726437))) (node (node (lf 4899151881) (lf 734172510832263184) (lf 127554355527716) (lf 4899151881)) (node (lf 7046750217) (lf 711652308840333336) (lf 7046750217) (lf 7046750217)) (node (lf 7449747471) (lf 10403037198) (lf 7449747471) (lf 7449747471)) (node (lf 16040927441) (lf 7674521149379438624776) (lf 16040927441) (lf 16040927441))) (node (node (lf 1187857) (lf 954852741669879836) (lf 130857453863016) (lf 1187857)) (node (lf 131403384938639) (lf 7896017197248293535772) (lf 131403384938639) (lf 131403384938639)) (node (lf 9002984002601856041108) (lf 16845668388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1153056760108089528) (lf 7674737322161552801800) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 8560181054193896308774) (lf 117110136348821)) (node (lf 12953526425) (lf 105564659613740) (lf 12953526425) (lf 12953526425)) (node (lf 1827027) (lf 1130531060959739942) (lf 1827027) (lf 1827027)) (node (lf 3424553) (lf 9003056020057410568204) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3318163) (lf 738672805482364950) (lf 1597579)) (node (lf 990895282651873420) (lf 864785696119160848) (lf 9076734941847163109446) (lf 990895282651873420)) (node (lf 117661100425350) (lf 1130504670667014152) (lf 117661100425350) (lf 117661100425350)) (node (lf 9003074085041038983332) (lf 1130534362313244752) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7453250302387237781643) (lf 79169938022416) (lf 12348489776) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 7822203197156533583896) (lf 3020251147) (lf 3020251147)) (node (lf 53331750395977) (lf 1071941932995690510) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 134149546344456) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605734408) (lf 107215269904414) (lf 8781397866791225835556) (lf 10035389090457605734408)) (node (lf 16308936883) (lf 8265105201110486532124) (lf 16308936883) (lf 16308936883)) (node (lf 119311441748167) (lf 14496784472) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056865) (lf 8781623031379431981064) (lf 1056865) (lf 1056865))) (node (node (lf 5838725143) (lf 117660630409302) (lf 936849882931986480) (lf 5838725143)) (node (lf 1466539) (lf 7896017207143898185774) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 138001997414448) (lf 761941) (lf 761941)) (node (lf 3424565) (lf 130851414065166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 9445480645749396258838) (lf 11074084997)) (node (lf 1351843) (lf 7822230214356251344912) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 1130538755527983112) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1071986464089030764) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 105564056256536) (lf 130854232637496) (lf 86321394720901)) (node (lf 59926672416805) (lf 954846689524023320) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 936833944576983060) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 7674593206973476683784) (lf 16443416757) (lf 16443416757))) (node (node (lf 10134659219) (lf 107215270019116) (lf 8560181053094384680996) (lf 10134659219)) (node (lf 103916265447589) (lf 864790095105261598) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106603545) (lf 747687708499165220) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 82472767504396) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301653) (lf 123158389325896) (lf 1044943972181000240) (lf 31337759301653)) (node (lf 12953559197) (lf 105565196484660) (lf 12953559197) (lf 12953559197)) (node (lf 1585337444088905808) (lf 882806692436803640) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3178821) (lf 1152999578522746894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 3391869) (lf 7674737329858134196246) (lf 9597689991)) (node (lf 6912532487) (lf 8265096187314162008080) (lf 6912532487) (lf 6912532487)) (node (lf 42336231399437) (lf 891797947766325260) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7305550239107557474312) (lf 7315497005) (lf 7315497005))) (node (node (lf 2080497675) (lf 774704900767768604) (lf 130855172161606) (lf 2080497675)) (node (lf 1433647) (lf 864785696924467228) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 137998776008726) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577798329) (lf 7231952413996934955016) (lf 16577798329) (lf 16577798329))) (node (node (lf 46732801187861) (lf 105564793757742) (lf 1044926379994775590) (lf 46732801187861)) (node (lf 7986372647) (lf 963857187447865374) (lf 7986372647) (lf 7986372647)) (node (lf 14564384921) (lf 1130537657895387172) (lf 14564384921) (lf 14564384921)) (node (lf 3375385) (lf 1044912086343614476) (lf 3375385) (lf 3375385))) (node (node (lf 119307280507029) (lf 5756068777307456864272) (lf 1153056753127964720) (lf 119307280507029)) (node (lf 1597507) (lf 117660629778504) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 1130517868833275972) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440973) (lf 118757188632596) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 7674728321559367811092) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 8264843985735028801552) (lf 9445669822222513602628) (lf 1269899)) (node (lf 116561454579844) (lf 1130481580922486792) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693637) (lf 1071965573368102982) (lf 7315693637) (lf 7315693637))) (node (node (lf 684626317392527492) (lf 774698305241579536) (lf 135250937036836) (lf 684626317392527492)) (node (lf 3825508361) (lf 8264852997332330070040) (lf 3825508361) (lf 3825508361)) (node (lf 1504262754050588742) (lf 85221681004558) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 17248919761) (lf 9445408580458776805384) (lf 17248919761) (lf 17248919761))) (node (node (lf 26939175854089) (lf 1008892084880695324) (lf 135255768875116) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 954868684588482588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106587207) (lf 2056240) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658002029) (lf 8781541966586139164680) (lf 8658002029) (lf 8658002029))) (node (node (lf 7822230220957885309074) (lf 1008905279020490804) (lf 9445669805729839185958) (lf 7822230220957885309074)) (node (lf 417835) (lf 94563100852268) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130534359494672422) (lf 1728715) (lf 1728715)) (node (lf 3375405) (lf 675618012652552206) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3473761) (lf 8560027923010472411158) (lf 1089541)) (node (lf 157232243359766) (lf 7895981161854204739600) (lf 9445705852119044259910) (lf 157232243359766)) (node (lf 48933166964805) (lf 1130512367248523272) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 1153059507275825232) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 963849490866397200) (lf 14496235568) (lf 42333143932939)) (node (lf 90068884478223274941366282) (lf 810731500642664472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396644407632368042000) (lf 1130485979774369812) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9224480056519836713138) (lf 738665108900970504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697043081) (lf 86866519416862) (lf 972867685371478052) (lf 114908697043081)) (node (lf 29140480991253) (lf 774706002158518302) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 15838961772) (lf 135804250415303) (lf 135804250415303)) (node (lf 17248821441) (lf 8707908112678497615880) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171548823) (lf 123158188548192) (lf 1071957873766367280) (lf 118208171548823)) (node (lf 2056363) (lf 954868685796442158) (lf 2056363) (lf 2056363)) (node (lf 761885) (lf 138003205521456) (lf 761885) (lf 761885)) (node (lf 3424567) (lf 738668407435853838) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3342701) (lf 972859988790083606) (lf 13221601413)) (node (lf 1351717) (lf 105562780565520) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1130481581190922252) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 5460866824533992112136) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6346382602072256233604) (lf 83567716098072) (lf 114362363281476) (lf 6346382602072256233604)) (node (lf 90673421184014633310388236) (lf 8265096191712208519192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1744981) (lf 1044920335634071572) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 8781397851398063046664) (lf 974951) (lf 974951))) (node (node (lf 14161207443) (lf 94568939356204) (lf 8781623046772594769956) (lf 14161207443)) (node (lf 134702591025301) (lf 7896017198347805163550) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 137999715532836) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 114358605185036) (lf 3178761) (lf 3178761))) (node (node (lf 31337759285257) (lf 117653516156995) (lf 1153030364848504880) (lf 31337759285257)) (node (lf 864795044384964764) (lf 98961147363380) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490641) (lf 936849887965347896) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293509) (lf 7969885230639977381902) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 8560262110191096102934) (lf 10134610055)) (node (lf 1035923583015338118) (lf 6420169582758764707864) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162573) (lf 972862741059141644) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307833233580) (lf 9445372551661757775880) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96216999387275) (lf 783712101566103580) (lf 118761215164496) (lf 96216999387275)) (node (lf 26941189316623) (lf 7895981168451274506268) (lf 26941189316623) (lf 26941189316623)) (node (lf 102762974726248130400518164) (lf 1130512368188047382) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17248985273) (lf 8560117987306438590472) (lf 17248985273) (lf 17248985273))) (node (node (lf 117108257235091) (lf 963865983540813870) (lf 1153012772662280230) (lf 117108257235091)) (node (lf 1396180759429398566) (lf 8265105202209998159902) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 15101272217) (lf 91269867372582) (lf 15101272217) (lf 15101272217)) (node (lf 3391773) (lf 7674674273965792755724) (lf 3391773) (lf 3391773))) (node (node (lf 101715094446217) (lf 6641512492847125954576) (lf 8560172056890246201400) (lf 101715094446217)) (node (lf 680003) (lf 123158187999308) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1130531062973005892) (lf 1876163) (lf 1876163)) (node (lf 3359055) (lf 134150351650836) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3211609) (lf 108861718052886) (lf 1335429)) (node (lf 10478164998020038606868) (lf 864777999537651728) (lf 8707908145663846449220) (lf 10478164998020038606868)) (node (lf 1630279) (lf 16845438984) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1130538759688732742) (lf 15638241477) (lf 15638241477))) (node (node (lf 83572548509830) (lf 810737552788455440) (lf 108862791794726) (lf 83572548509830)) (node (lf 7046897713) (lf 774702703892070424) (lf 7046897713) (lf 7046897713)) (node (lf 1504262753647902734) (lf 882790748645785614) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 130857723298000) (lf 101164197019656) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 44531361882121) (lf 774708756708950046) (lf 140753863966836) (lf 44531361882121)) (node (lf 3288719405) (lf 954848888547246108) (lf 3288719405) (lf 3288719405)) (node (lf 47834326425623) (lf 13154607172) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438234393477180) (lf 7969930263337716285448) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1237015) (lf 13087801416) (lf 9445705834526858215462) (lf 1237015)) (node (lf 1548467) (lf 963864884029259820) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130538757541249062) (lf 1663131) (lf 1663131)) (node (lf 3506477) (lf 9529851918) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 747680004737122326) (lf 4630585349)) (node (lf 855771350710796430) (lf 783705504831881232) (lf 8560262142076933308496) (lf 855771350710796430)) (node (lf 57729796874311) (lf 1044920334828765192) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1130537661385048152) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217707533) (lf 702645109250031640) (lf 16375513136) (lf 42334217707533)) (node (lf 11745452171) (lf 105563317403672) (lf 11745452171) (lf 11745452171)) (node (lf 5839167571) (lf 1130493676355878932) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 8560027915313891016712) (lf 7852564565) (lf 7852564565))) (node (node (lf 114358941237388) (lf 1008893184392585246) (lf 1153011673150652452) (lf 114358941237388)) (node (lf 64325255864357) (lf 8264916051025648255006) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191327264458147414166) (lf 16375513115) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 9445777875628221857800) (lf 3219847) (lf 3219847))) (node (node (lf 711652314142883974) (lf 10939367496) (lf 891820483057057840) (lf 711652314142883974)) (node (lf 4094074925) (lf 954858784151896110) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 138004547862576) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 7969741115451901263886) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1107967979624464406) (lf 1006706695)) (node (lf 810742502000967812) (lf 79169938063376) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877768) (lf 738675560435449868) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 7305541231908302716936) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 954852741401444376) (lf 130855037943876) (lf 774704907278172292)) (node (lf 130303739125925) (lf 864778000342958108) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158341) (lf 1130537656821645332) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805928259798) (lf 882780298319101960) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 29138736029715) (lf 963864884029186092) (lf 9003056033251550101540) (lf 29138736029715)) (node (lf 9002857885867424759956) (lf 954868684722700318) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210438565912) (lf 891802896575283236) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244301) (lf 135249326424076) (lf 3244301) (lf 3244301))) (node (node (lf 10330428896601853558792) (lf 123158389325900) (lf 1062968266563715120) (lf 10330428896601853558792)) (node (lf 105565935485086) (lf 954862082686812212) (lf 105565935485086) (lf 105565935485086)) (node (lf 141302345441489) (lf 1071957876786708536) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260743) (lf 7969669061156398088212) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 9445705825730765193238) (lf 13355901063)) (node (lf 3825524773) (lf 702645109854011416) (lf 3825524773) (lf 3825524773)) (node (lf 100344237589254090412032012) (lf 1130533258238197772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 7969660047360073564168) (lf 909359) (lf 909359))) (node (node (lf 96217938911371) (lf 105563585798172) (lf 135253889826896) (lf 96217938911371)) (node (lf 61026049810471) (lf 783712101901647900) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510599237781) (lf 1044920335768289302) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248887001) (lf 7674728314962298044424) (lf 17248887001) (lf 17248887001))) (node (node (lf 86321931657349) (lf 105565197197364) (lf 8560118003799113007142) (lf 86321931657349)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 882796796832153638) (lf 761883) (lf 761883)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845))) (node (node (lf 828746454143238280) (lf 7822104113566684741648) (lf 7674737355146901635140) (lf 828746454143238280)) (node (lf 1728707) (lf 116553870311496) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1130534361507938372) (lf 1892547) (lf 1892547)) (node (lf 3244369) (lf 738671705970737172) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 129752439291926) (lf 1335431)) (node (lf 121506572181645) (lf 7895918111459421437968) (lf 7969930297422576746566) (lf 121506572181645)) (node (lf 5839052807) (lf 1130494775062216712) (lf 5839052807) (lf 5839052807)) (node (lf 15906676901) (lf 1130531063778312272) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 107215269789712) (lf 130853024677926) (lf 9597722763)) (node (lf 10920940896786177097736) (lf 6641611576436974796824) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 5436448785) (lf 1130517865209397262) (lf 5436448785) (lf 5436448785)) (node (lf 1990771) (lf 118756383326216) (lf 1990771) (lf 1990771))) (node (node (lf 10035389073414974177288) (lf 810737553727979550) (lf 7305658340891777351716) (lf 10035389073414974177288)) (node (lf 1369121227842879504) (lf 963856087936237596) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12617969311018801217558) (lf 16845946950) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 25636634742) (lf 9076734907762302648328) (lf 25636634742) (lf 25636634742))) (node (node (lf 1677910023) (lf 116561118781524) (lf 9445777892120896274470) (lf 1677910023)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 138001057775664) (lf 6510321741) (lf 6510321741)) (node (lf 3522863) (lf 114358739402766) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 8560036930209727168534) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 8264925050528321617936) (lf 8707908156658962727000) (lf 8191210140077751713934)) (node (lf 57729259986953) (lf 1071941932593037320) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130534363923857512) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017446539126980612) (lf 783715955561054232) (lf 108863999754296) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 1008911879848591384) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 1130504671472320532) (lf 5839151123) (lf 5839151123)) (node (lf 16443662549) (lf 747672308155727880) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 810742501865848876) (lf 7969876235535350530084) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 783713201681711134) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798001593970114710) (lf 16846340214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3318163) (lf 7231763265011608305676) (lf 3318163) (lf 3318163))) (node (node (lf 963857191877664902) (lf 116553870278723) (lf 1062957271447273520) (lf 963857191877664902)) (node (lf 499757) (lf 1008901980485681198) (lf 499757) (lf 499757)) (node (lf 70925010280529) (lf 138005084799024) (lf 70925010280529) (lf 70925010280529)) (node (lf 3506491) (lf 828740400520232974) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 7674728322658879438870) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 954842291477512208) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128656485138570) (lf 85221546786828) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224444023324234301610) (lf 6051171642093026263048) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 1008889885857701912) (lf 114362497499206) (lf 1140973575)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 1130493676490096662) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896633) (lf 1044909887320358920) (lf 16577896633) (lf 16577896633))) (node (node (lf 46731190542357) (lf 1008913530458210348) (lf 828753594659766310) (lf 46731190542357)) (node (lf 3825524759) (lf 954849988058873886) (lf 3825524759) (lf 3825524759)) (node (lf 14564384981) (lf 1130531060825522212) (lf 14564384981) (lf 14564384981)) (node (lf 3391763) (lf 747674507178983436) (lf 3391763) (lf 3391763))) (node (node (lf 10330573028832560988168) (lf 1008922871206674499) (lf 1153040260453302320) (lf 10330573028832560988168)) (node (lf 1153027620231151800) (lf 8265096207105371308084) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 891820488761327684) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424585) (lf 101165002326036) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 101166076067876) (lf 40133852209157)) (node (lf 3288653833) (lf 6346391613663047041048) (lf 3288653833) (lf 3288653833)) (node (lf 100344827939109294114897932) (lf 1107970729880502284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960233) (lf 675614714117668872) (lf 16040960233) (lf 16040960233))) (node (node (lf 783705509597364358) (lf 107212853280796) (lf 130856380121176) (lf 783705509597364358)) (node (lf 11142328842871013425166) (lf 864790094971043868) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 134704470204565) (lf 1130537656955863062) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153056760913527000) (lf 8781532959386884407304) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 117108257235077) (lf 98960878886964) (lf 7674728331454972461094) (lf 117108257235077)) (node (lf 3825639449) (lf 7822230229749414133804) (lf 3825639449) (lf 3825639449)) (node (lf 1810643) (lf 936839992360697894) (lf 1810643) (lf 1810643)) (node (lf 3473695) (lf 8560262104693537964044) (lf 3473695) (lf 3473695))) (node (node (lf 972878684850667656) (lf 6346382602065745772560) (lf 9002902928456405270596) (lf 972878684850667656)) (node (lf 55531042086981) (lf 1008922871206674504) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 936857584546742342) (lf 1925283) (lf 1925283)) (node (lf 3391829) (lf 828743699055116308) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 7969822183543728963604) (lf 286725)) (node (lf 1286299) (lf 702640711807500304) (lf 8707800059272789360708) (lf 1286299)) (node (lf 97926681115941660810297348) (lf 698134917183275016) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1130531063107223622) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760533807327459983364) (lf 702640711203520528) (lf 129753378816036) (lf 79791760533807327459983364)) (node (lf 3825606693) (lf 711652309108768792) (lf 3825606693) (lf 3825606693)) (node (lf 7449698375) (lf 16845488142) (lf 7449698375) (lf 7449698375)) (node (lf 17248936145) (lf 7969669054559328321544) (lf 17248936145) (lf 17248936145))) (node (node (lf 9346855575561) (lf 954848888547205148) (lf 135255500439656) (lf 9346855575561)) (node (lf 131404458745999) (lf 8264952078723155656732) (lf 131404458745999) (lf 131404458745999)) (node (lf 9003002017000365523092) (lf 11141341222) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153055660596461752) (lf 7969885227341442498568) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 117110136283269) (lf 954862082686738484) (lf 9445624769733565399078) (lf 117110136283269)) (node (lf 105565532881048) (lf 954868685662224428) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827019) (lf 1062940781927301158) (lf 1827019) (lf 1827019)) (node (lf 3457321) (lf 9445777877827245113356) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335443) (lf 3375457) (lf 6789140491931134230550) (lf 1335443)) (node (lf 8117414155484147122316) (lf 774698305577123856) (lf 9445669823322025230406) (lf 8117414155484147122316)) (node (lf 126457193447558) (lf 882790748243132424) (lf 126457193447558) (lf 126457193447558)) (node (lf 7449944167) (lf 1130537660848177232) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 954852740864573456) (lf 13153894448) (lf 1155085)) (node (lf 7181017131) (lf 7895990173451506008088) (lf 7181017131) (lf 7181017131)) (node (lf 44535388905489) (lf 1130534357884059662) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880275) (lf 135249057988616) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 89620801454110) (lf 9002758795676143108132) (lf 79724190736521)) (node (lf 16308920467) (lf 6420241643651337650206) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748119) (lf 16846094424) (lf 119311441748119) (lf 119311441748119)) (node (lf 2105569) (lf 9002983960264349253640) (lf 2105569) (lf 2105569))) (node (node (lf 87421443301523) (lf 117660629778499) (lf 972878680487821360) (lf 87421443301523)) (node (lf 1466523) (lf 8264952088618760306734) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 114359611818032) (lf 6241820701) (lf 6241820701)) (node (lf 3506485) (lf 135249460641806) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 828744798566744086) (lf 13221568645)) (node (lf 1368227) (lf 7896017190651223769104) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 1153006725885853704) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 105563317362712) (lf 135252279214136) (lf 95117487743109)) (node (lf 59926672416781) (lf 963853888912982040) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 1130517865612050452) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 7969741112153366380552) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12013707411) (lf 94562832375852) (lf 9076689887159191650340) (lf 12013707411)) (node (lf 103916265447573) (lf 810734799177547806) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348809) (lf 1130494776941264932) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 90169349013516) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346069) (lf 116559171977292) (lf 1062958370958917680) (lf 48929945346069)) (node (lf 12685058221) (lf 954868686199095348) (lf 12685058221) (lf 12685058221)) (node (lf 1585337444088873040) (lf 1130511270958104632) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3195205) (lf 7305793436785970806798) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 7969885235038023893014) (lf 10134560903)) (node (lf 127005338427527) (lf 8265105194513416765456) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928551710733) (lf 1130512367516958732) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 7969633025762309292040) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080497671) (lf 774708756574732316) (lf 134153707094086) (lf 2080497671)) (node (lf 26941189349415) (lf 774704902646890524) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974726248130400632852) (lf 828747553654112278) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577667257) (lf 7305739390291907379208) (lf 16577667257) (lf 16577667257))) (node (node (lf 83418980840614172431630340) (lf 95662344003630) (lf 1071947978161651750) (lf 83418980840614172431630340)) (node (lf 7986372631) (lf 1008893184392658974) (lf 7986372631) (lf 7986372631)) (node (lf 15101272277) (lf 1107975678689460260) (lf 15101272277) (lf 15101272277)) (node (lf 3408153) (lf 1062926485121531916) (lf 3408153) (lf 3408153))) (node (node (lf 101715094462601) (lf 5829855753602429288464) (lf 7305793459875714990136) (lf 101715094462601)) (node (lf 565315) (lf 123158187999304) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 972885282054144068) (lf 1892581) (lf 1892581)) (node (lf 3457357) (lf 127553281785876) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 10066722838) (lf 1106053)) (node (lf 1286173) (lf 6346391609265000529936) (lf 8560262135479863541828) (lf 1286173)) (node (lf 125357547602052) (lf 1130484879457419272) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549))) (node (node (lf 684626317392527492) (lf 878296495001272336) (lf 140748495257636) (lf 684626317392527492)) (node (lf 7046897701) (lf 6420241640352802766872) (lf 7046897701) (lf 7046897701)) (node (lf 1504246260973486094) (lf 137998239137806) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 17248886993) (lf 90169080578056) (lf 17248886993) (lf 17248886993))) (node (node (lf 44531361898505) (lf 1008895937198424092) (lf 134156391448686) (lf 44531361898505)) (node (lf 1071961176664260750) (lf 963875883843239964) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426915254343) (lf 12349300792) (lf 65426915254343) (lf 65426915254343)) (node (lf 8657936445) (lf 9002902895471056437256) (lf 8657936445) (lf 8657936445))) (node (node (lf 7822230218758660702340) (lf 1008913530995081268) (lf 8560262118987189125158) (lf 7822230218758660702340)) (node (lf 417819) (lf 954857684640268332) (lf 417819) (lf 417819)) (node (lf 2056403) (lf 1098969578946330662) (lf 2056403) (lf 2056403)) (node (lf 3391789) (lf 8781325797102559870990) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3490145) (lf 8707601875600417259542) (lf 872488965)) (node (lf 157232243359758) (lf 8264916043329066860560) (lf 8707908146763358076998) (lf 157232243359758)) (node (lf 57729259987013) (lf 936833943771676680) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 1044953871208480856) (lf 7986864231) (lf 7986864231))) (node (node (lf 42332338626565) (lf 1008885487811190800) (lf 15570108464) (lf 42332338626565)) (node (lf 11745468587) (lf 810731500911099928) (lf 11745468587) (lf 11745468587)) (node (lf 15101206673) (lf 9932333076) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 6789140484234552836104) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 1044925280483147812) (lf 79724123619464)) (node (lf 64324987412517) (lf 774706002426953758) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 16846258284) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 8781695088973470040072) (lf 3162371) (lf 3162371))) (node (node (lf 118207768879239) (lf 123158187999299) (lf 1098979471933243440) (lf 118207768879239)) (node (lf 2056347) (lf 963875885051199534) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 127553751547952) (lf 15101305045) (lf 15101305045)) (node (lf 3473719) (lf 7969732108252646506510) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 1062931982679670806) (lf 11074183301)) (node (lf 3557138469) (lf 954868683783176208) (lf 3557138469) (lf 3557138469)) (node (lf 57729796874249) (lf 698139315498287116) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 76974940848136) (lf 1908967) (lf 1908967))) (node (node (lf 702640716170477700) (lf 107212584845336) (lf 118760409858116) (lf 702640716170477700)) (node (lf 90673421238059478307651596) (lf 8265105198911463276568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933972369477) (lf 1130531059751780372) (lf 48933972369477) (lf 48933972369477)) (node (lf 974935) (lf 9002758780282980319240) (lf 974935) (lf 974935))) (node (node (lf 7748434236364146507923) (lf 107213927055404) (lf 9076770951952484466724) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287332377) (lf 828752501791981604) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 118756651761676) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 117660831105100) (lf 972891874627551280) (lf 48929945329673)) (node (lf 12953575599) (lf 954862082686779444) (lf 12953575599) (lf 12953575599)) (node (lf 123709890961617) (lf 1130517868027969592) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342661) (lf 8560181040999756775438) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 8707836062781040951318) (lf 11208351879)) (node (lf 126455045701766) (lf 6641530511643681980440) (lf 126455045701766) (lf 126455045701766)) (node (lf 59929625468997) (lf 1044920335097200652) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 810737553593761820) (lf 127557308317776) (lf 87420906365063)) (node (lf 61026184060967) (lf 8264916049926136627228) (lf 61026184060967) (lf 61026184060967)) (node (lf 119311307530437) (lf 936833944711200790) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443580633) (lf 8781478916191355863048) (lf 16443580633) (lf 16443580633))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 7231952430489609371686) (lf 99516339626131)) (node (lf 1396180759429398550) (lf 864786797509853228) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 1008925627905638552) (lf 137999849750566) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3440925) (lf 8560117989505461846028) (lf 3440925) (lf 3440925))) (node (node (lf 119307280490633) (lf 864774701002719248) (lf 7969885253729721565240) (lf 119307280490633)) (node (lf 1614019) (lf 963886881375436884) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1062957274601717828) (lf 1876131) (lf 1876131)) (node (lf 3408207) (lf 135249863294996) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 114359276273686) (lf 1597573)) (node (lf 10478164998020038606860) (lf 711647910793822224) (lf 9076843027138708570180) (lf 10478164998020038606860)) (node (lf 5839069255) (lf 738675560167014408) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 1153059506604736582) (lf 15638241445) (lf 15638241445))) (node (node (lf 83572548509828) (lf 810727102260609040) (lf 114360350015526) (lf 83572548509828)) (node (lf 7046832137) (lf 7822194189957278826520) (lf 7046832137) (lf 7046832137)) (node (lf 1712209) (lf 1130511268139532302) (lf 1712209) (lf 1712209)) (node (lf 140753462198480) (lf 107761266884616) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 44533509398541) (lf 774706001822973982) (lf 140753998184566) (lf 44533509398541)) (node (lf 26941189365777) (lf 963856087936204828) (lf 26941189365777) (lf 26941189365777)) (node (lf 65426781003799) (lf 16845930564) (lf 65426781003799) (lf 65426781003799)) (node (lf 1711431637323710524) (lf 8560226073697495678984) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1677910035) (lf 12886237260) (lf 8707908129171172032550) (lf 1677910035)) (node (lf 1548459) (lf 1008900880974053420) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1153012772662198299) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359023) (lf 101164599672846) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 6789149499130388987926) (lf 1409392645)) (node (lf 999886538786652302) (lf 783705505100316688) (lf 8707836094666878156880) (lf 999886538786652302)) (node (lf 44535120453641) (lf 1130531058946473992) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1062977065811017832) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932933) (lf 711652308504789016) (lf 16509747248) (lf 42333143932933)) (node (lf 15772016811) (lf 105563317436440) (lf 15772016811) (lf 15772016811)) (node (lf 7718215763) (lf 747682760227078164) (lf 7718215763) (lf 7718215763)) (node (lf 7852564533) (lf 8707601867903835865096) (lf 7852564533) (lf 7852564533))) (node (node (lf 114358941237384) (lf 1008913529518686238) (lf 8560118002699601379364) (lf 114358941237384)) (node (lf 64325255864341) (lf 6641611579735509680158) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061571222) (lf 16375832692) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 8781713103371979554824) (lf 3260675) (lf 3260675))) (node (node (lf 7895918115861830975622) (lf 5100863555) (lf 936856480001851440) (lf 7895918115861830975622)) (node (lf 4094074909) (lf 963865983540854830) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 130852286480432) (lf 15101321375) (lf 15101321375)) (node (lf 3391803) (lf 8560036925811680657422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1543577607) (lf 3309941) (lf 1153003976569258006) (lf 1543577607)) (node (lf 1026919682631049378) (lf 954842291477479440) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485861384) (lf 1130493675819008012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906726091) (lf 7969624018563054534664) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523460) (lf 954846689523949592) (lf 134153572876356) (lf 774704907479523460)) (node (lf 130303739076749) (lf 711654507863588892) (lf 130303739076749) (lf 130303739076749)) (node (lf 46734814781461) (lf 10403102742) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249001717) (lf 891787497708060680) (lf 17249001717) (lf 17249001717))) (node (node (lf 46730922074131) (lf 963877534184423468) (lf 9445777891021384646692) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 963875883977457694) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 1130512369127571492) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408145) (lf 738667307924226060) (lf 3408145) (lf 3408145))) (node (node (lf 10330573011789929414664) (lf 963886874261880899) (lf 1071975465952673840) (lf 10330573011789929414664)) (node (lf 141300197728441) (lf 963869282075770932) (lf 141300197728441) (lf 141300197728441)) (node (lf 9445746397716005191888) (lf 1130534360702631992) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293511) (lf 90169885884436) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 9076843001849941131286) (lf 13356032135)) (node (lf 2617548809) (lf 7822122132363240767512) (lf 2617548809) (lf 2617548809)) (node (lf 100344827885064449117683724) (lf 1071941932861472780) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943791) (lf 82472499068936) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 107215269888028) (lf 140751448047696) (lf 96217938911367)) (node (lf 61026049777679) (lf 783712102170083356) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 1130531059885998102) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248886969) (lf 7969876220142187741192) (lf 17248886969) (lf 17248886969))) (node (node (lf 99516339658901) (lf 105565196410932) (lf 8707691956389057855526) (lf 99516339658901)) (node (lf 466997) (lf 864790096044785708) (lf 466997) (lf 466997)) (node (lf 680011) (lf 1130511269750145062) (lf 680011) (lf 680011)) (node (lf 3359007) (lf 9445615748240659480588) (lf 3359007) (lf 3359007))) (node (node (lf 972861642219094152) (lf 7895891089861657165840) (lf 7969885260326791331908) (lf 972861642219094152)) (node (lf 1613893) (lf 117653516157000) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 1130537660042870852) (lf 1892515) (lf 1892515)) (node (lf 3277139) (lf 9445471637450629873684) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 130851950936086) (lf 1597575)) (node (lf 846763051944411276) (lf 8264852992934283558928) (lf 8560226107782356140102) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 85221278351368) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1062963871671484496) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 89619861930000) (lf 134151559610406) (lf 13624254603)) (node (lf 10920940896786848202760) (lf 864786796167675928) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 6510223433) (lf 1044920335231418382) (lf 6510223433) (lf 6510223433)) (node (lf 7986913395) (lf 127552476479496) (lf 7986913395) (lf 7986913395))) (node (node (lf 82209907429028706310520840) (lf 810734798842003486) (lf 7969741127546529169444) (lf 82209907429028706310520840)) (node (lf 1466419) (lf 1008892084881031196) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788950) (lf 13959913552) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 25636634734) (lf 9445669789237164769288) (lf 25636634734) (lf 25636634734))) (node (node (lf 5838675991) (lf 116561118134339) (lf 9445831935316424818726) (lf 5838675991)) (node (lf 1564843) (lf 864790096179003438) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 107762541953072) (lf 794717) (lf 794717)) (node (lf 3326257) (lf 118756785979406) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 8707610882799672016918) (lf 4630814725)) (node (lf 319523) (lf 864790094165737488) (lf 9076843038133824847960) (lf 319523)) (node (lf 48933703852101) (lf 1130534357481406472) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 1130537662458789992) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720907) (lf 878297595049787416) (lf 114361557975096) (lf 86321394720907)) (node (lf 59926672416811) (lf 83567984574488) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438002440724053245970) (lf 1130511268542185492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 6789149491433807593480) (lf 16443662517) (lf 16443662517))) (node (node (lf 5570207763) (lf 105564659351587) (lf 8560172045895129923620) (lf 5570207763)) (node (lf 93091568025198314593337364) (lf 7822203200455068467230) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 17180917787) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 7305550241306580729868) (lf 3326211) (lf 3326211))) (node (node (lf 963857191810515078) (lf 116561319460936) (lf 1098986069003108400) (lf 963857191810515078)) (node (lf 499741) (lf 8265096203806836424750) (lf 499741) (lf 499741)) (node (lf 12987084341976316444752) (lf 135250333057072) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3522875) (lf 882783596853985294) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 8560172038198548529174) (lf 4764852231)) (node (lf 1368103) (lf 963849490866470928) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 137998104920076) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 6124958618387998687240) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 1008913529116033048) (lf 118760544075846) (lf 25840603766799)) (node (lf 1062952877763674252) (lf 8264852999531353325596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610133) (lf 747682760361295894) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001705) (lf 1062924286098276360) (lf 17249001705) (lf 17249001705))) (node (node (lf 29138736029701) (lf 810743601377476654) (lf 882796790993518630) (lf 29138736029701)) (node (lf 7986421799) (lf 963857187447832606) (lf 7986421799) (lf 7986421799)) (node (lf 119311441764505) (lf 1062939682415673380) (lf 119311441764505) (lf 119311441764505)) (node (lf 3195157) (lf 7305658327697637818380) (lf 3195157) (lf 3195157))) (node (node (lf 10330573028832560971784) (lf 1008922877850550356) (lf 1099005860212703280) (lf 10330573028832560971784)) (node (lf 140750441922748) (lf 8265105214304626065460) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564909264) (lf 1130512371275055172) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3457353) (lf 107762072190996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1677860873) (lf 13086818339) (lf 108862657576996) (lf 1677860873)) (node (lf 7046832167) (lf 6420178589958019465240) (lf 7046832167) (lf 7046832167)) (node (lf 5436432455) (lf 1153006726154289164) (lf 5436432455) (lf 5436432455)) (node (lf 17248936173) (lf 6789077433839769534472) (lf 17248936173) (lf 17248936173))) (node (node (lf 783713206245908618) (lf 89620667269148) (lf 135254426697816) (lf 783713206245908618)) (node (lf 11142328842320922066958) (lf 810733699665920028) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 9003002018649834406084) (lf 1130538756467507222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153056760913526968) (lf 9002893888271801679880) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 117110136316053) (lf 107214463893556) (lf 7969876236634862157862) (lf 117110136316053)) (node (lf 106115288703129) (lf 7896017206044386557996) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810635) (lf 1130517866820010022) (lf 1810635) (lf 1810635)) (node (lf 3490079) (lf 8707836057283482812428) (lf 3490079) (lf 3490079))) (node (node (lf 972878684850651272) (lf 6420169578360718196752) (lf 9076689904751377694788) (lf 972878684850651272)) (node (lf 46734412128261) (lf 1008923970718318664) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 1130517868967493702) (lf 1990851) (lf 1990851)) (node (lf 3424597) (lf 972858889278455828) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 8560117993903508357140) (lf 155655)) (node (lf 1302683) (lf 7822122127965194256400) (lf 9002947964452679057476) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 1130480481410842632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1062958374113345606) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 734173610343907344) (lf 130852890460196) (lf 84122371432583)) (node (lf 3288637449) (lf 7822131139562495524888) (lf 3288637449) (lf 3288637449)) (node (lf 7449698319) (lf 747682759824424974) (lf 7449698319) (lf 7449698319)) (node (lf 17248919785) (lf 8559964864919107715080) (lf 17248919785) (lf 17248919785))) (node (node (lf 26939175854093) (lf 963859940924637212) (lf 140753058660456) (lf 26939175854093)) (node (lf 855780147877691534) (lf 105563585839132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834291348) (lf 16845684774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056435) (lf 8560181037701221892104) (lf 2056435) (lf 2056435))) (node (node (lf 6641530511650192507012) (lf 963869287243235380) (lf 7969930279830390702118) (lf 6641530511650192507012)) (node (lf 499755) (lf 963875884916981804) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1130533259983028262) (lf 2056415) (lf 2056415)) (node (lf 3244331) (lf 82472901722126) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3408225) (lf 7305649325995941199894) (lf 1597587)) (node (lf 1302559) (lf 774698305845559312) (lf 8560262136579375169606) (lf 1302559)) (node (lf 1035945575395639430) (lf 1130511267736879112) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1107999867945271376) (lf 7986815079) (lf 7986815079))) (node (node (lf 42332338626571) (lf 954842291477438480) (lf 13288128560) (lf 42332338626571)) (node (lf 3154468875) (lf 8264925054926368129048) (lf 3154468875) (lf 3154468875)) (node (lf 53331750395921) (lf 1107970730014720014) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 140746616209416) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059469) (lf 86866250981406) (lf 9445480653445977653284) (lf 114908697059469)) (node (lf 1089970077883973778) (lf 6641602572536254922782) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 122610110881991) (lf 15570526312) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105537) (lf 9076770936559321677832) (lf 2105537) (lf 2105537))) (node (node (lf 118207768879251) (lf 117660831973462) (lf 1044936275599491120) (lf 118207768879251)) (node (lf 2056371) (lf 105564793798702) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 138002668585008) (lf 761933) (lf 761933)) (node (lf 3359031) (lf 140747018862606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 891795194289455126) (lf 10000375941)) (node (lf 1400995) (lf 8264952072126085890064) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 1153059502443986952) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1153055653616320539) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 107215269855256) (lf 140749837434936) (lf 95118293082253)) (node (lf 59926403915789) (lf 1008889885857775640) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 972862741596012564) (lf 14430134419) (lf 14430134419)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 107213927022636) (lf 9445624768634053771300) (lf 14161191059)) (node (lf 101716973625493) (lf 810734799445983262) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348761) (lf 90163174998043) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 91268860657676) (lf 3514795) (lf 3514795))) (node (node (lf 31337759301641) (lf 116553870311491) (lf 1098987168514752560) (lf 31337759301641)) (node (lf 12685058205) (lf 963875885453852724) (lf 12685058205) (lf 12685058205)) (node (lf 123710025179345) (lf 891813891691561016) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227973) (lf 7969876223440722624526) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208302727) (lf 3441021) (lf 8560181045397803286550) (lf 11208302727)) (node (lf 95668720124038) (lf 5829873772398985314328) (lf 95668720124038) (lf 95668720124038)) (node (lf 59928820162629) (lf 936833944040112140) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 8559928836122088685576) (lf 15906726061) (lf 15906726061))) (node (node (lf 3154370575) (lf 774704902311346204) (lf 135253218738246) (lf 3154370575)) (node (lf 26941189349391) (lf 774704902915325980) (lf 26941189349391) (lf 26941189349391)) (node (lf 102762974708232082422267924) (lf 1130511268676403222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248985321) (lf 7674674271766769500168) (lf 17248985321) (lf 17248985321))) (node (node (lf 86321931657363) (lf 95668450983982) (lf 1098969576328527910) (lf 86321931657363)) (node (lf 7986274327) (lf 7896161313535881281566) (lf 7986274327) (lf 7986274327)) (node (lf 123709622493337) (lf 1153011673150554139) (lf 123709622493337) (lf 123709622493337)) (node (lf 3424537) (lf 1152998479011119116) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507017) (lf 6346364587667236257808) (lf 7674728341350577111096) (lf 119307280507017)) (node (lf 581699) (lf 116561118134348) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1130522266879852612) (lf 1925349) (lf 1925349)) (node (lf 3490125) (lf 129752305074196) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 101165136543766) (lf 1138821)) (node (lf 10478020865789331144716) (lf 6420178585559972954128) (lf 8707836088069808390212) (lf 10478020865789331144716)) (node (lf 1026937276495052932) (lf 1130485978969063432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 1130537660177088582) (lf 7852564517) (lf 7852564517))) (node (node (lf 79174032212100) (lf 783715955024183312) (lf 11140464678) (lf 79174032212100)) (node (lf 7046733833) (lf 6641602569237720039448) (lf 7046733833) (lf 7046733833)) (node (lf 1504262754050588686) (lf 828747553117241358) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1153052362330144976) (lf 91268592222216) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 44533509398543) (lf 1008892084880957468) (lf 135255903092846) (lf 44533509398543)) (node (lf 1071961176664227982) (lf 1008911880117026844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106488855) (lf 16845832248) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711438234930479196) (lf 9076689871766028861448) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 7822230220957683957892) (lf 12886237256) (lf 8707836071577133973542) (lf 7822230220957683957892)) (node (lf 1414163271698956314) (lf 1008900880974020652) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1728667) (lf 1130537658029604902) (lf 1728667) (lf 1728667)) (node (lf 3440941) (lf 90169483231246) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 9076536757075279380502) (lf 1409359877)) (node (lf 105014031999119) (lf 6641611572038928285712) (lf 9076843028238220197958) (lf 105014031999119)) (node (lf 40136939708425) (lf 1130517864806744072) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1130531064315183192) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 1008913528579162128) (lf 15838576688) (lf 24740957921293)) (node (lf 11611234443) (lf 7896017195049270280216) (lf 11611234443) (lf 11611234443)) (node (lf 15034097808) (lf 10403086356) (lf 15034097808) (lf 15034097808)) (node (lf 7852679253) (lf 7305649318299359805448) (lf 7852679253) (lf 7852679253))) (node (node (lf 936828446616682632) (lf 963857187447791646) (lf 1098968476816900132) (lf 936828446616682632)) (node (lf 64324987412501) (lf 7822194193255813709854) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 15973179502) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 9003056017858387312648) (lf 3187075) (lf 3187075))) (node (node (lf 118208171532435) (lf 123158390112352) (lf 1107986671322202160) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 1008911881324986414) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 138004279394352) (lf 15101304989) (lf 15101304989)) (node (lf 3506487) (lf 747675606690611214) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 1071939182068629526) (lf 13221666949)) (node (lf 99517413499013) (lf 963875883037933584) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 10403020812) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908965) (lf 6789032397843495747592) (lf 1908965) (lf 1908965))) (node (node (lf 774698310208405636) (lf 83567984533528) (lf 127556503011396) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 6346391615862070296604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610195) (lf 1130534358286712852) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 9445480638052814864392) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 954857689941966892) (lf 9445705833427346587684) (lf 1220629)) (node (lf 6936804533563976614036) (lf 105563720056862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 1130504672546062372) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 127552744914956) (lf 3326217) (lf 3326217))) (node (node (lf 48932092846101) (lf 123156241842252) (lf 1153035862406725680) (lf 48932092846101)) (node (lf 12953575583) (lf 963869282075738164) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474265) (lf 1130522266074546232) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162439) (lf 8560262105793049591822) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 9002983967960930648086) (lf 13355835527)) (node (lf 1035923583015338118) (lf 864776900562878488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 1130531059214909452) (lf 59928551661581) (lf 59928551661581)) (node (lf 909419) (lf 6124985639985762959368) (lf 909419) (lf 909419))) (node (node (lf 96216999387271) (lf 105563585536028) (lf 130855843250256) (lf 96216999387271)) (node (lf 61026184060943) (lf 6641611578635998052380) (lf 61026184060943) (lf 61026184060943)) (node (lf 119311307530389) (lf 1130517865746268182) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443580601) (lf 9002839845076273135624) (lf 16443580601) (lf 16443580601))) (node (node (lf 117108525670547) (lf 1008901980485607470) (lf 7674674288259443916838) (lf 117108525670547)) (node (lf 1396180759429300246) (lf 783720898263105580) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 761939) (lf 828753601303609382) (lf 761939) (lf 761939)) (node (lf 3473693) (lf 7305793435686459179020) (lf 3473693) (lf 3473693))) (node (node (lf 119309428007061) (lf 684626313029550096) (lf 7969930289725995352120) (lf 119309428007061)) (node (lf 1630403) (lf 1008922877649223764) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1130533261996294212) (lf 1925351) (lf 1925351)) (node (lf 3457359) (lf 140747421515796) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 118757322850326) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 711647911062257680) (lf 9445777908613570691140) (lf 85837127663780156267462668)) (node (lf 4899528711) (lf 1130493675550572552) (lf 4899528711) (lf 4899528711)) (node (lf 16443613413) (lf 1130522267685158992) (lf 16443613413) (lf 16443613413))) (node (node (lf 1006739467) (lf 105564056190992) (lf 118758396592166) (lf 1006739467)) (node (lf 7046897673) (lf 7895981166252251250712) (lf 7046897673) (lf 7046897673)) (node (lf 5436448841) (lf 1130512367651176462) (lf 5436448841) (lf 5436448841)) (node (lf 140753462165712) (lf 108860778528776) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 44533509398537) (lf 878296495940796446) (lf 747687701318516772) (lf 44533509398537)) (node (lf 3288719377) (lf 1008892084880998428) (lf 3288719377) (lf 3288719377)) (node (lf 65426780905495) (lf 13288128539) (lf 65426780905495) (lf 65426780905495)) (node (lf 8658018415) (lf 8707800026287440527368) (lf 8658018415) (lf 8658018415))) (node (node (lf 2080579607) (lf 12885524547) (lf 8781695105466144456742) (lf 2080579607)) (node (lf 1548443) (lf 7896161321232462676012) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1153012774474874918) (lf 1810525) (lf 1810525)) (node (lf 3457327) (lf 107761669537806) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 7305658333195195957270) (lf 4630618117)) (node (lf 999903581552459926) (lf 7822203192758487072784) (lf 8707908152260916215888) (lf 999903581552459926)) (node (lf 57730333745223) (lf 1062934733338279944) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 1130533264412213352) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217805837) (lf 774708756306296856) (lf 17180917808) (lf 42334217805837)) (node (lf 15771984011) (lf 954868684320047128) (lf 15771984011) (lf 15771984011)) (node (lf 5704933395) (lf 1130494775867523092) (lf 5704933395) (lf 5704933395)) (node (lf 7852433461) (lf 9002749773083725561864) (lf 7852433461) (lf 7852433461))) (node (node (lf 114358941221000) (lf 783720904101576748) (lf 8707691955289546227748) (lf 114358941221000)) (node (lf 64324987297813) (lf 864786796570329118) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076770979996205891734) (lf 16846323828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3285391) (lf 9445795890026731372552) (lf 3285391) (lf 3285391))) (node (node (lf 963857191877664914) (lf 13086851144) (lf 972885277557686320) (lf 963857191877664914)) (node (lf 499765) (lf 1008901980485648430) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 138004682096688) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 9002758783581515202574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4764803079) (lf 3342709) (lf 9445561710542689075222) (lf 4764803079)) (node (lf 1026915284114751620) (lf 963849490866438160) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 630859) (lf 747682759690207244) (lf 630859) (lf 630859)) (node (lf 16040943819) (lf 8559919828922833928200) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 963853888912908312) (lf 135253084520516) (lf 1171471)) (node (lf 846771849111306380) (lf 711654508132024348) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327135158293) (lf 16845553686) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896681) (lf 936823494652854280) (lf 16577896681) (lf 16577896681))) (node (node (lf 46731190509587) (lf 1008900885470511148) (lf 9445831934216913190948) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 1008911880251244574) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210304249880) (lf 972867689868099620) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3457297) (lf 8560027917512914272268) (lf 3457297) (lf 3457297))) (node (node (lf 10330573028832560988180) (lf 963886881576763476) (lf 1098997064119550000) (lf 10330573028832560988180)) (node (lf 106115624304824) (lf 1008905279020564532) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 1130537659237564472) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342663) (lf 91269397528596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3473791) (lf 91270471270436) (lf 1122313)) (node (lf 7046750245) (lf 7895909108658213191704) (lf 7046750245) (lf 7046750245)) (node (lf 100344827939109294114947084) (lf 1130534357749841932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911023) (lf 6051207670890045292552) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 89620667236380) (lf 127557845188696) (lf 6420178585566483398790)) (node (lf 11142328842871013457958) (lf 7895990175650529263644) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 119311307415701) (lf 1071941933532561430) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248755897) (lf 8560172030501967134728) (lf 17248755897) (lf 17248755897))) (node (node (lf 117108525703317) (lf 107215270084660) (lf 9002839861568947552294) (lf 117108525703317)) (node (lf 3825639449) (lf 810742495758942252) (lf 3825639449) (lf 3825639449)) (node (lf 1558296054108602394) (lf 891803996086911014) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3408159) (lf 7969885229540465754124) (lf 3408159) (lf 3408159))) (node (node (lf 972878684850667668) (lf 8264825971336519286800) (lf 8560181070686570725444) (lf 972878684850667668)) (node (lf 46734412161093) (lf 123151745384520) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 1130538759554515012) (lf 1990891) (lf 1990891)) (node (lf 3293523) (lf 747678905225494548) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 135249997512726) (lf 1204363)) (node (lf 990878240020267148) (lf 6420241635954756255760) (lf 8707800060372300988486) (lf 990878240020267148)) (node (lf 127008023044231) (lf 137997836484616) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 1130533262801600592) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 79169669586960) (lf 135251071254566) (lf 11476787339)) (node (lf 1400875) (lf 783709902878392344) (lf 1400875) (lf 1400875)) (node (lf 5436416017) (lf 1130531059349127182) (lf 5436416017) (lf 5436416017)) (node (lf 7852679251) (lf 129751499767816) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389090457605750796) (lf 105564056305694) (lf 8560036937906308562980) (lf 10035389090457605750796)) (node (lf 434227) (lf 7896161312436369653788) (lf 434227) (lf 434227)) (node (lf 12618104419557713690646) (lf 16846028880) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 25636552814) (lf 8560262102494514708488) (lf 25636552814) (lf 25636552814))) (node (node (lf 2080563219) (lf 116561320345684) (lf 882806686598234160) (lf 2080563219)) (node (lf 1564827) (lf 810743595539005486) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 138001863180336) (lf 6510321693) (lf 6510321693)) (node (lf 3375413) (lf 127552879132686) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 8781397859094644441110) (lf 9463472261)) (node (lf 352291) (lf 810727102596153360) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 1130537656016338952) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1130538761970434152) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 810737553325326360) (lf 118759604551736) (lf 95117487743115)) (node (lf 59926403964941) (lf 954846689523990552) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430150867) (lf 891797948303196180) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 7231871349203642138632) (lf 16443547861) (lf 16443547861))) (node (node (lf 5570224147) (lf 105564660326444) (lf 9445615761434799013924) (lf 5570224147)) (node (lf 101716973740197) (lf 7895990176750040891422) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348821) (lf 17181139072) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 7969633027961332547596) (lf 3350935) (lf 3350935))) (node (node (lf 1253401) (lf 117653516124227) (lf 1153029265336860720) (lf 1253401)) (node (lf 12953559221) (lf 8265105211006091182126) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 140746078683163) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 972855590743572494) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3219847) (lf 8707745990788493377558) (lf 4764917767)) (node (lf 385063) (lf 1008885487811264528) (lf 385063) (lf 385063)) (node (lf 59928820162635) (lf 828747552983023628) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315742797) (lf 639585917098639368) (lf 7315742797) (lf 7315742797))) (node (node (lf 2080514063) (lf 734173611149213724) (lf 127556637229126) (lf 2080514063)) (node (lf 8707709974640019669132) (lf 6420241642551826022428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 1130494776001740822) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001657) (lf 1098953083654111240) (lf 17249001657) (lf 17249001657))) (node (node (lf 46730922074117) (lf 105564793585699) (lf 936839987327270950) (lf 46730922074117)) (node (lf 7986421783) (lf 1008893184392626206) (lf 7986421783) (lf 7986421783)) (node (lf 15101272279) (lf 1130533259848810532) (lf 15101272279) (lf 15101272279)) (node (lf 3277077) (lf 828739301008605196) (lf 3277077) (lf 3277077))) (node (node (lf 84122774184073) (lf 1008923970718318659) (lf 1153049056546455600) (lf 84122774184073)) (node (lf 140750441922744) (lf 12885524552) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214430691536) (lf 936856480001851419) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3375437) (lf 108861583835156) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40133852274697) (lf 734170311808974864) (lf 114360215797796) (lf 40133852274697)) (node (lf 3825524745) (lf 6641539518842936737816) (lf 3825524745) (lf 3825524745)) (node (lf 7449747527) (lf 698140415144149006) (lf 7449747527) (lf 7449747527)) (node (lf 16040960209) (lf 7231799291609604079624) (lf 16040960209) (lf 16040960209))) (node (node (lf 783713206245908614) (lf 85767007789084) (lf 140751984918616) (lf 783713206245908614)) (node (lf 96218744414351) (lf 810733699934355484) (lf 96218744414351) (lf 96218744414351)) (node (lf 8117540287063797563540) (lf 11006148635) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153056760913395896) (lf 9076680864566774104072) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 99516339626117) (lf 98966985867316) (lf 8781532975879558823974) (lf 99516339626117)) (node (lf 12953526453) (lf 8264952087519248678956) (lf 12953526453) (lf 12953526453)) (node (lf 2056413) (lf 1130522264866586662) (lf 2056413) (lf 2056413)) (node (lf 3522847) (lf 9445705820233207054348) (lf 3522847) (lf 3522847))) (node (node (lf 237595) (lf 6641530507245635469328) (lf 9445624786226239815748) (lf 237595)) (node (lf 97926681115943860034904130) (lf 963886874261880908) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 972886381565771846) (lf 1990819) (lf 1990819)) (node (lf 3473749) (lf 1153002877057630228) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155659) (lf 3424599) (lf 7305793440084505690132) (lf 155659)) (node (lf 1269907) (lf 7895909104260166680592) (lf 9076734940747651481668) (lf 1269907)) (node (lf 125358554259650) (lf 698136016694919176) (lf 125358554259650) (lf 125358554259650)) (node (lf 7852630117) (lf 1130533262130511942) (lf 7852630117) (lf 7852630117))) (node (node (lf 84122371432581) (lf 711647910458277904) (lf 134151425392676) (lf 84122371432581)) (node (lf 7046832165) (lf 7895918115857467949080) (lf 7046832165) (lf 7046832165)) (node (lf 7449665551) (lf 1130494775464869902) (lf 7449665551) (lf 7449665551)) (node (lf 15906709713) (lf 9076473698983914684424) (lf 15906709713) (lf 15906709713))) (node (node (lf 44531361898509) (lf 963856087936163868) (lf 130857722298476) (lf 44531361898509)) (node (lf 1071961176664260774) (lf 105563585871900) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 1269808) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 8707754990291166740488) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 1008905283517022260) (lf 8707800042780114944038) (lf 7822122132367603810436)) (node (lf 499739) (lf 1008911881190768684) (lf 499739) (lf 499739)) (node (lf 1826971) (lf 1071947981182058534) (lf 1826971) (lf 1826971)) (node (lf 3326251) (lf 6124994650483552600078) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7969732112650693017622) (lf 7158066364012550996100)) (node (lf 1288046537603203086) (lf 7822194185559232315408) (lf 8707836089169320017990) (lf 1288046537603203086)) (node (lf 44535120453701) (lf 891797947497889800) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1130538760359821392) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 963859940119330832) (lf 13959299120) (lf 24740957888523)) (node (lf 7181033515) (lf 864790094702608408) (lf 7181033515) (lf 7181033515)) (node (lf 53331750363153) (lf 1130538755930636302) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 6125057697579801018376) (lf 16309182643) (lf 16309182643))) (node (node (lf 114908697059465) (lf 107212987498526) (lf 828752495148138532) (lf 114908697059465)) (node (lf 1482805) (lf 864785697058684958) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 16846225512) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248821441) (lf 9445705818034183798792) (lf 17248821441) (lf 17248821441))) (node (node (lf 87421443301511) (lf 123158187999267) (lf 1062950674377408560) (lf 87421443301511)) (node (lf 1400987) (lf 105564793831470) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 118757658394672) (lf 6241755165) (lf 6241755165)) (node (lf 3408183) (lf 6125057700878335901710) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 936831191234248726) (lf 11074117765)) (node (lf 1466531) (lf 105562780532752) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 698136016963354636) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 5239505895649074839560) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 89620398800920) (lf 108864805060676) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 7896161310237346398232) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8929188018558074372242) (lf 1130522263658627092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974963) (lf 8707610875103090622472) (lf 974963) (lf 974963))) (node (node (lf 12013723795) (lf 94563100622883) (lf 8560262117887677497380) (lf 12013723795)) (node (lf 134702591025317) (lf 7822230222052832739358) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106505241) (lf 90170355744804) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 9395634188) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 116561319460940) (lf 1107994367903711280) (lf 48929945346057)) (node (lf 12684992669) (lf 1008911881727639604) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490649) (lf 1130512370469748792) (lf 141302345490649) (lf 141302345490649)) (node (lf 3260741) (lf 8560172033800502018062) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355786375) (lf 3473789) (lf 8560226081394077073430) (lf 13355786375)) (node (lf 126455515504802) (lf 6346382606463792283672) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535388872717) (lf 1130517865075179532) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 8781289765007005958152) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 878296495806578716) (lf 140750776959046) (lf 87420906365067)) (node (lf 61026184060971) (lf 7822194192156302082076) (lf 61026184060971) (lf 61026184060971)) (node (lf 102762974726246480931749908) (lf 891797948437413910) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17248985305) (lf 7969822176946659196936) (lf 17248985305) (lf 17248985305))) (node (node (lf 99516071190675) (lf 954858784151855150) (lf 1107976775717486630) (lf 99516071190675)) (node (lf 1396146674166186006) (lf 8265096195010743402526) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 14564368537) (lf 1153011674963247140) (lf 14564368537) (lf 14564368537)) (node (lf 3375389) (lf 7305739392490930634764) (lf 3375389) (lf 3375389))) (node (node (lf 119309428007063) (lf 6420151563962208682000) (lf 7969876246530466807864) (lf 119309428007063)) (node (lf 614467) (lf 117660629778508) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1044942876092203076) (lf 1990885) (lf 1990885)) (node (lf 3539277) (lf 130851816718356) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 107762206408726) (lf 1204357)) (node (lf 10478164980977407000588) (lf 6641539514444890226704) (lf 9445705851019532632132) (lf 10478164980977407000588)) (node (lf 1026937276495052932) (lf 10402988040) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733))) (node (node (lf 83572078723204) (lf 783705504496336912) (lf 101166210285606) (lf 83572078723204)) (node (lf 3825606665) (lf 864785696656031768) (lf 3825606665) (lf 3825606665)) (node (lf 1504262754050555918) (lf 1130504671069667342) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 140753462198504) (lf 9127198728) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 26939175837705) (lf 1008913529384468508) (lf 135256305746036) (lf 26939175837705)) (node (lf 8781505959233624260750) (lf 85767007830044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254295) (lf 13153894427) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711438234930348092) (lf 9445624753240890982408) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 7822230220957885309060) (lf 12885491779) (lf 8781623047872106397734) (lf 7822230220957885309060)) (node (lf 1564861) (lf 954857684640301100) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1107976778201088038) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 91268994875406) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3539297) (lf 9445471638550141501462) (lf 2483101701)) (node (lf 122608365592727) (lf 864786795630805008) (lf 9445777909713082318918) (lf 122608365592727)) (node (lf 48933703852103) (lf 1130522262853320712) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 1130533263338471512) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143965709) (lf 734172511369134104) (lf 15972810800) (lf 42333143965709)) (node (lf 15772000427) (lf 8264952076524132401176) (lf 15772000427) (lf 15772000427)) (node (lf 1728595) (lf 16845537300) (lf 1728595) (lf 1728595)) (node (lf 7852679221) (lf 7969732104954111623176) (lf 7852679221) (lf 7852679221))) (node (node (lf 936828446616682632) (lf 1008895937332641822) (lf 1107975676205858852) (lf 936828446616682632)) (node (lf 31339638464533) (lf 7895981169550786134046) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 16846274670) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 9076842994153359736840) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532423) (lf 5100863523) (lf 1153022668266995760) (lf 118208171532423)) (node (lf 1548349) (lf 95662612480046) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 129752774836272) (lf 14832803997) (lf 14832803997)) (node (lf 3522871) (lf 6789149494732342476814) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221798021) (lf 3178869) (lf 1098960780235505686) (lf 13221798021)) (node (lf 125906229502117) (lf 1008911879311720464) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135164195684672269221896) (lf 16845471756) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 7231754255613330292744) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907479523466) (lf 107212584878104) (lf 129755526299716) (lf 774704907479523466)) (node (lf 90673421238059478307602444) (lf 6420178592157042720796) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 48933972369429) (lf 1098963531162615828) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 828737101985349640) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 954870334929666092) (lf 8707908128071660404772) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 105563720089630) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287234073) (lf 882795697320525860) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 129751768203276) (lf 3178765) (lf 3178765))) (node (node (lf 48932092846089) (lf 123151745384515) (lf 1044953867785797680) (lf 48932092846089)) (node (lf 12819226783) (lf 1008905279020531764) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474257) (lf 1130531062167699512) (lf 141302345474257) (lf 141302345474257)) (node (lf 3211591) (lf 82473304375316) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 9076770944255903072278) (lf 11208417415)) (node (lf 3288653861) (lf 702645109585575960) (lf 3288653861) (lf 3288653861)) (node (lf 100344827939109294114947140) (lf 1062934733606715404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909415) (lf 7674512142180183867400) (lf 909415) (lf 909415))) (node (node (lf 96217938927759) (lf 105564056289308) (lf 134154378182736) (lf 96217938927759)) (node (lf 25841409253391) (lf 864786796436111388) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 1130522263792844822) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443449529) (lf 7305793433487435923464) (lf 16443449529) (lf 16443449529))) (node (node (lf 117110136283283) (lf 1008913530592428078) (lf 7969822193439333613606) (lf 117110136283283)) (node (lf 1396180759026647062) (lf 7895990184446622285868) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 761931) (lf 1130504672680280102) (lf 761931) (lf 761931)) (node (lf 3490077) (lf 7969876222341210996748) (lf 3490077) (lf 3490077))) (node (node (lf 119309428007049) (lf 684626313297985552) (lf 8560226100085774745656) (lf 119309428007049)) (node (lf 1663171) (lf 1008923977160851542) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887)) (node (lf 3539279) (lf 6125057704176870785044) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 127553416003606) (lf 1204359)) (node (lf 103914386137229) (lf 7822131135164449013776) (lf 8781713136357328388164) (lf 103914386137229)) (node (lf 6912925767) (lf 747682759421771784) (lf 6912925767) (lf 6912925767)) (node (lf 15906676933) (lf 1044949473161969744) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885787659) (lf 105562780491792) (lf 127554489745446) (lf 2885787659)) (node (lf 10920724719606016802824) (lf 8264916047727113371672) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 6510223437) (lf 936833944174329870) (lf 6510223437) (lf 6510223437)) (node (lf 140753327947984) (lf 114358336749576) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10035244958226898321416) (lf 783715955963707422) (lf 6789149506826970382372) (lf 10035244958226898321416)) (node (lf 3288702993) (lf 954848888547278876) (lf 3288702993) (lf 3288702993)) (node (lf 12618104419557713788998) (lf 13288824902) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 210015311806574) (lf 9002947931467330224136) (lf 210015311806574) (lf 210015311806574))) (node (node (lf 47830836387863) (lf 13087801420) (lf 9003056034351061729318) (lf 47830836387863)) (node (lf 2056381) (lf 8265096202707324796972) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 101165472088112) (lf 6510321749) (lf 6510321749)) (node (lf 3506479) (lf 108861181181966) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 7674593214670058078230) (lf 2483200005)) (node (lf 999903581552459918) (lf 7895990169053459496976) (lf 9076843033735778336848) (lf 999903581552459918)) (node (lf 48933166964745) (lf 1130533257969762312) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1071984265065775208) (lf 15638257863) (lf 15638257863))) (node (node (lf 80999653353768227677749252) (lf 774702703288090648) (lf 107764488110136) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 963875883574804504) (lf 1417261) (lf 1417261)) (node (lf 7718232147) (lf 137998641790996) (lf 7718232147) (lf 7718232147)) (node (lf 13724904574675183108148) (lf 9445471630853560107016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1204243) (lf 878297596391964716) (lf 7305793448880598712356) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 783713201413275678) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798002144061472918) (lf 16510050422) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 78074720927756) (lf 3293443) (lf 3293443))) (node (node (lf 963853893275631750) (lf 116559171977288) (lf 1044942872669356080) (lf 963853893275631750)) (node (lf 4094009373) (lf 963865983540887598) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 134150821412912) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 9445480641351349747726) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 7305793441184017317910) (lf 1543626759)) (node (lf 1026919682161262724) (lf 1008885487811231760) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772246155) (lf 1130494775330652172) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 1008895936929988632) (lf 140750642741316) (lf 1140973579)) (node (lf 1062952877763674276) (lf 7822131141761518780444) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 738675561106538518) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896665) (lf 972852292208689160) (lf 16577896665) (lf 16577896665))) (node (node (lf 29139004497941) (lf 1008900880973979692) (lf 9445840941416167948324) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 86866519457822) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 1044925283906158628) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522833) (lf 8707601870102859120652) (lf 3522833) (lf 3522833))) (node (node (lf 84628054252196339615170568) (lf 1008922875703066708) (lf 1108004263508508720) (lf 84628054252196339615170568)) (node (lf 1153027620231151800) (lf 7896161325630509187124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 1107986673805738040) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408201) (lf 9932505108) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1677795335) (lf 3506559) (lf 11006246948) (lf 1677795335)) (node (lf 3825606695) (lf 8264843990133075312664) (lf 3825606695) (lf 3825606695)) (node (lf 100344827939107644646129676) (lf 1098963530625744908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407344877742) (lf 6124994647185017716744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 85766739353628) (lf 129756868477016) (lf 711647915559436422)) (node (lf 11142328842871013457934) (lf 8264925057125391384604) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 121510330671253) (lf 1130534358420930582) (lf 121510330671253) (lf 121510330671253)) (node (lf 15638143161) (lf 8707745983091911983112) (lf 15638143161) (lf 15638143161))) (node (node (lf 99516071190661) (lf 98966985834548) (lf 9445561719338782097446) (lf 99516071190661)) (node (lf 466969) (lf 810742496027377708) (lf 466969) (lf 466969)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 9445669791436188024844) (lf 3440927) (lf 3440927))) (node (node (lf 7969822186296669536392) (lf 5829873768000938803216) (lf 8707755023276515573828) (lf 7969822186296669536392)) (node (lf 55530505183301) (lf 963886874261880904) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925315) (lf 1153059506470518852) (lf 1925315) (lf 1925315)) (node (lf 3375445) (lf 8560036929110215540756) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 140747555733526) (lf 1335435)) (node (lf 990895282651873428) (lf 6641602564839673528336) (lf 9002947965552190685254) (lf 990895282651873428)) (node (lf 126458200121538) (lf 828747552714588168) (lf 126458200121538) (lf 126458200121538)) (node (lf 15369543845) (lf 1071971070926241872) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 107212047974416) (lf 140748629475366) (lf 13624270987)) (node (lf 3154485291) (lf 783709903146827800) (lf 3154485291) (lf 3154485291)) (node (lf 6510223377) (lf 1130533258372415502) (lf 6510223377) (lf 6510223377)) (node (lf 7986896979) (lf 130851011411976) (lf 7986896979) (lf 7986896979))) (node (node (lf 10035389090457605750792) (lf 105563720015902) (lf 8707610890496253411364) (lf 10035389090457605750792)) (node (lf 12148170899) (lf 8265096193911231774748) (lf 12148170899) (lf 12148170899)) (node (lf 12618104419007622332438) (lf 14496235547) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105473) (lf 8707836055084459556872) (lf 2105473) (lf 2105473))) (node (node (lf 2080563207) (lf 117660629778467) (lf 891813885987192880) (lf 2080563207)) (node (lf 2056383) (lf 7822230230848925761582) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 108862053597232) (lf 6241820749) (lf 6241820749)) (node (lf 3391797) (lf 129751902421006) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 9002758787979561713686) (lf 10000343173)) (node (lf 417827) (lf 810727102864588816) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 1107970729612066824) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1153059508886437992) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 105563317100568) (lf 127555697705016) (lf 95118293049483)) (node (lf 26941055082509) (lf 1008889885857742872) (lf 26941055082509) (lf 26941055082509)) (node (lf 16309199059) (lf 1130512368053829652) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 7305658325498614562824) (lf 16443547829) (lf 16443547829))) (node (node (lf 82814444134824463330082835) (lf 105564659540012) (lf 7969885242734605287460) (lf 82814444134824463330082835)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106603593) (lf 17181925504) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 81373255860236) (lf 3416479) (lf 3416479))) (node (node (lf 13745439023113) (lf 117660831105096) (lf 972886377069330480) (lf 13745439023113)) (node (lf 12953559213) (lf 105565196451892) (lf 12953559213) (lf 12953559213)) (node (lf 1585337444088905816) (lf 140747891277872) (lf 1585337444088905816) (lf 1585337444088905816)) (node (lf 3547567) (lf 1044913185855242254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 9445615753738217619478) (lf 4765048839)) (node (lf 319495) (lf 7896161305839299887120) (lf 319495) (lf 319495)) (node (lf 59928551710789) (lf 882790748511567884) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 7231763262812585050120) (lf 7315693645) (lf 7315693645))) (node (node (lf 3154255887) (lf 711654507528044572) (lf 129755660517446) (lf 3154255887)) (node (lf 1062952877763625100) (lf 6641602571436743295004) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102762974726248130400632900) (lf 85222217875478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577798361) (lf 1152996279987863560) (lf 16577798361) (lf 16577798361))) (node (node (lf 46732801155093) (lf 105564794544174) (lf 972868784883105830) (lf 46732801155093)) (node (lf 3422871575) (lf 954849988058906654) (lf 3422871575) (lf 3422871575)) (node (lf 123709622509721) (lf 1071946881670430756) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326229) (lf 972854491231944716) (lf 3326229) (lf 3326229))) (node (node (lf 101715094462613) (lf 1008923977362178134) (lf 1153055653616320560) (lf 101715094462613)) (node (lf 140750441906360) (lf 116561118134344) (lf 140750441906360) (lf 140750441906360)) (node (lf 942183) (lf 936856485035114564) (lf 942183) (lf 942183)) (node (lf 3391821) (lf 114359142055956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4899086345) (lf 684626312694005776) (lf 118758262374436) (lf 4899086345)) (node (lf 7046897703) (lf 864778000074522648) (lf 7046897703) (lf 7046897703)) (node (lf 5436399631) (lf 1130485979371716622) (lf 5436399631) (lf 5436399631)) (node (lf 17248936169) (lf 7305586267904576503816) (lf 17248936169) (lf 17248936169))) (node (node (lf 783713206178758790) (lf 107212853313564) (lf 129757942218856) (lf 783713206178758790)) (node (lf 105015105872015) (lf 7822230220953321111580) (lf 105015105872015) (lf 105015105872015)) (node (lf 9003002018649834406036) (lf 11007123492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1108019664322756792) (lf 9445615746041636225032) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 117108525670533) (lf 98961147322420) (lf 9445615762534310641702) (lf 117108525670533)) (node (lf 12416622745) (lf 105564659580972) (lf 12416622745) (lf 12416622745)) (node (lf 1810587) (lf 1044926383417786406) (lf 1810587) (lf 1810587)) (node (lf 3375401) (lf 8707908114877520871436) (lf 3375401) (lf 3375401))) (node (node (lf 253979) (lf 864776900026007568) (lf 7969930296323065118788) (lf 253979)) (node (lf 97926090784102505085681668) (lf 1008922871206674508) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1130522267014070342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490133) (lf 7231952420594004721684) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p38366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe3441687b8a7230194135c2430c7e09aa9c7c8250b794e3603292b8908315e429747c990821f22403c575100e146a9c5c089001a03e29c4c2430c86099a95cc24325714e1e41287f990c61fe29a7c3e30c0a4d3a9c1c3e527054e1603992aaa64f05142c944f789ee4c9a201c3e308054e0e286841a900f201c42c8818a703026c2c9537f80da4ab29bac1e926e913b62768592a6fb18dc211c3ed00ce108a9bdc60b09ba1ada9bcc2c30c1211b4331537783d64dd601f808ea6e7184427a935a8f6321bc3d8838ca6e304e40e184d90072058a9b7c3c306a94db60f5803f011514160ee808e8a0314042bc8504a6d70efc16a440d87d610329b4c5af04394d9e1d08304a6c70fac9b146638c9e198a9b2c5f10be6009a9b1c0490815217602a93569067217441985e08e731ce43e4536187c600c4201485383be214a9adc3eb26b51f363b487748f871f343e1535f842e06329aec0310a6d4d6e026840ca6b318e4969535787ca18bc285841a8fa71f4c420c8410c91149e2fa86768a47149c291859290832084420453787c6182c26b84028a6b14d42c08536a6ab01cc95d53538ab64d4625e8532a69f1364201534d8c3613cc43040fd87d603f29a5c62f0a2a106a9a4c1e5268f018c0475345807a048c98e5343801e002c0d85341801606ca20fc3ed083d0d5e036842286a70d5c1c88352a67f16ac2d885d4a67b06a42da8532a67705d42d784fea67300f40449337802a03320dcc1b91fb2072c85e41b98392073c7f041b58372005c0da5335a66a4cdc8408289217d4cde146829520f14cd674d8e9105163a2a999d11121160cd47f653319cd63a8419a8e8aa65f09040238250a65b05040c2532b8b4a02c423c866105964ca6433878f909a1e3a993c4ef0b2508de1ca838f0b6608da992c7230bb54c8e3ef88630fd5497692e82f6a64305040c5531f8e4a024a98ec09901994c6e39385da8bbb0f2c957440f87d616ac20745db8bba15dc2ed531990f21eee1c687bf0f754c5e1b5931590e61ea642c87a8a6270fac30d840f0b5e13e492053118b5e4902110c20304414c3e2d985d4a61b0264065530b8412080c06544bf897e1aa2984c09901ed4c1e12282ad004d4c161e583d4a60700642ff485190962142980c1490a46131a3e6c85d0e951d263e6885b0e914bfe1558304a5fb37541978cd0a5f7137c97cc8650ff721643fd486187d6010c20646a38bfe1c1435185928e7f218439f88250b7d4bde2cd870c88030f8c20052f590b61f32979d2f325ea425c1379080a5eb0a1c13d9074a5e741dc855827521194bc6031808aa5df27cc0d089e2a5db0f8c302843d08014bae9758113020a3e62975cf37021a3d22974c141030d4b9e22a859908e1034e0d485b50471033e067800d01a508a60ff819504514b960ff80e5045511e61dc86610e2108d6102823488e711cc2b78478a5c7165c2a485baa5c3146c1efc7410eed063e0fe85bf09b608420c4c189001e063a1eec241008218741a3825681270f7c1c783dc8123024c0058090a5bf01342044731898a009400b85330a621904211472f80121cc439752dd8caa1162212c07108494b6e2e092d98e364b5e43688228ecb21643b2442587da14b43208424a5ab184420352d3848609aa409c04d03151cd639a88130aa5214e0a081b688430fb4210481187d609040278026800b0aac16a4001800a0004408475b90ba1d6a39cc73910a532866518ca10b254b4630f804f08154b3e41087c89023058c4088552884314ac21052cd8c6e4b123afc4d915791cf639e875e8143082405052cb9096204a964c09f01ed4b1e1f68420a58b0fb421152c38c7a191418352bb87da4aea95ac39306151dce95a8772a58319ac18552bf89164af63a18778a4b7208c2e047eda4b61fb295dc64508454ae6321826a84db090c13652438b5a490a95bc3c7043d1fa63f492b590de208a959c17f02da009a958c16902f2009a957c2ab0615087e2d7821ea55b0fb421252ab87da191421252a98486191413652a787820f6a952c7c50ea3215c3a8529784064a5a951c86f0fd14a860b187c70ebb212c3ae484590ae2112408c8110eb54a7e42e87c2900721bc401529d8ed220923a1c7430fd91e2e431878aa537493c412480b905a202a3a0c741100d4a66405882d0f594a5e1e08220a52b0efc93b52938aa64a463e1881190ba2042947c7a110b21daa946c1a903f14a2e102820901ed4a263d0885910c94a1e1558306a50b1d1443452838146196c93b528180f63a3a93fc86d10bd49f61df83d4a4f70dec9235279848a091c1d6527785560b6a93ac061011a003407b476990c61da2939c3c305a949c607982368f3f218c3cf526f87de0fc42c9526d863a0cea935c4b10a3549a615583c30759499e0fe85a9042149961e2926382e64902930c0e51425497e12e908c90630c741b547998b521c3a07ec61b081903ee07d801501f91d1e3a387988e5b1cb441885e0a4bb495c38d525b909a21d292cc2f724af21d43cac84d0f291e4e4378792a4ab05040135253840a08da928c4bd09fd493e4318860a49b21bc3b9524b90ee1dee416877a90db21bc436524981460b6a923c3bd07a949161e182d6a4870f1c11047458e8a1dba3a9c11d0ed2218c3a9421f840605d410f52418406087a91fc1ff045148f632c83a70b25) (ReplayFast.packedGroup 6 0x1e1618e825d0f0a1e5417a53198d960c7498c5453879e514aa44c641083d144e0728671091a1fac3f787430f6a1df443a82270a261c72a43c45528f1521618e83b50d6a058419d87a30f421d1443282150e26028c32d82daa90719c438d54818342104ca3fd2bf044d51cea398488a8fb055c108547ba5120ceaa3cc71b0fda1232a3bc3f325a211c405182d8a8eb1c9ca3754738fda1c72a38c181248151be1be8092a8db1edc43b546b8ff6137aa34c5b10aba175a98cd3190e39519e1e583daa8cb104c28e54638b5a4e92a30c6cb0e31517e3939454a8bb0c743d8432b86560b32a26c5b12899516ea238470a8b30ec42cf80b528af058410a54558ac6513aa29c0ef10b151462b2944f8b56175aa26c5570bad512e31c8266a89350c40e854478fc61db2a22c041011d510e4058876a8831904211543f8d8a1c62a1ec7bd10d150ee30e8252a87311642c954378cc211e405a943590ce1f8c23a5433818a0882a18c7690ec550be27f84fb285b0134431542b80960942a14c61304a5509e2d69296a84b094c12885e3001609b2a11c5ad0441508603892c6a83f1d543bc455589b2155496580390f8e4f3aa0ec1cd09b200e49498402a837279c07289e2a833184ca0bc04104a9495603492548287050c19254158b6a08d2a09c06d272d4eb626e93aca8231234a07c7430fe520e60358838a6bf01149af818d24f2216aa06c3c107a900b60168443279d502e0238254a7eb012c9fa54098b6a494aa03c047025d50160058256a6bf01149af540380de4b4a1a5c04b0c3a0d2c12b5401900a145a30fc0490811149630f8524a7ff05041a2818a8a4b013c20645218a4a14842c953fd89ea4b7a9fdc61126c513e602684f8a7f311d49fbc7e30fe54fd630993f3868a095a9f8c07325994fbe03892cca7db18dc1ab47498e92020a9f5c065011d4fa60f292f0a7cf01049a453e589c64f8e3fd87f4a7c3187412b53df8aee14ca9eec5e325894f6e1e19276a7b306940a553d780c6078c04753d580ca4d629e9c61304a94f462c085d4a79f136420153cd8d8214029e5c61f04ad4f261cd82da8fa3187c12a47358e6a1f429e3c06303c602229e2c04104a14f0e033808ca297010c046502d803a06da41cc301107113c6816850d229513b627884eca76b18149da538380ba4e0a9e0c5bf22871ed441242b3856617fa812d14320494efe1e683daa77b1b0427d52a58c12025401a82c301724a9420053bb8c021f4a9dcc39304414ede3008648a76b1f2493853b3907e19229d8c3cb07b14ebe2d584fc82df05bc0a55271806a49c29d6c60b08054eae0cd819516b54ea602193a78c22102a9d2c3c124814e8e1e68230a29714548a5502da04e142c816534f863e052a41dc83b2266445c13d9126a69713745f851438a1a143c8a1513b8fe21f127c6d13b1f194cae2d98232a2774bb489d907c89f313e407e52ed80ce4b1a89bc6cb2059354e03388349aa335446a9859290df21bc8a0843d226d4b7604d92dca5cf18f4956527188ce4bb291ec7030d421c0289dc47f20f521be21884272275218e30b840a90b702ec01348598b66494a42bc727012521362d6821c9097160427f483b907644ac13b911c907709fc1489114907318fc1364837906e44fc2139138906f10ec21791368ebb1d7400448358c6e4ab20c7c59d031d20b603092c490570ee499548218e0e48f240fc3e52695207624b92e6842307f4108422b83fe08aa109c1fd042508560fe8214841b07f4106420f83fa083a1fec3e307f90ffe1f183fe880b0f8c202422783fe089a20dc3e50835206e1e792708f7f11049a747af8f7e1eba3bec7bf0ef91dc63df87708eaf1efc3ab47b7905a1eda3ffc82d10551f9641687fe8f7b20b43f247338f7a1cca39dc7bd0e751e6e3de879a8e9b1ef43a644bb904212ea39bc8210e6d1f8e42687e28fb721343ed4783909a1e0a3aac84d0ea91f6642c87d88f4321643d0478190b21e023dac8630f691d664318758827f218c09f47df90c61f7a3dcc86f0f711e9643787a48f67212c3d942a990ae0aa23f8c8570fe11cae42d872a8bc320ec2f048199072178240bc8370bc1205641a85e08aeb207c2ba47f5903215d23f9c81b0ae91ee640a85748f6f20742ba47b5902e15d225dc7f509751ece3f984ba871b1ee41c647878f6a0e323c2c7b707191d663d9838c85531e1415447338f0e0aa209fc759027d002639980088e571cac00447378e6e002239dc73b00114da61019368a61f16b4987533f8aae4cfa42ec43710b90d5e1f68356897f1c1425f530187e24c02069c20501a54b761f792dca5bf0fac96f527d879649f2210c07108414b561f592d4a487080c921414b840e052a354c7050d51099e121826688b30fbc22c421b8406086a10ec2030439088e101822284b3090412c42578482095a129c24104a50956120825484cb090c132440987d6102232cc7070cb10c961238324898f0fc4263425184820942119c205046508e6102823884630814118479987761e62205c3eb0815101e1f58406a74301bc95c539f80de4d62954c07325514b461f592d084d3009c2f88268a73b12f4297539b8346009a948c5af03150b7e30287c9269d0b6616c839305bd14de29b92910aa94d3e01c934ea733019c9cbc63d25894e5630b9362a727051c0db476f8ede)) (q (ReplayFast.packedGroup 6 0xe7447380f7061524de26e833516f1245648a804f0086304a48acc230082353a473c8e719fe24544738c17050a0a1c136863918612456626888b072a0e9c16d88e71a5a56140218915126e353a48ac043050e09bc48a846d1bce25246b84c3581fe3282473c8e71a59252631c826c91cf08241038811111601041ca83a705b6239c601827918aa09b431c829318d5239e16188e7126f11b448ac67116d9239e61182791ae209b431c82931bcd222e1ca83a705b635046238395074e0b6c103839d04123164ac28949122a0c2c1838243004e0fac4458c9111ce31ccac18c6b0d1631ec38a870918f21b5463b48e787d611b4688488bab0a080c47383eb18de356c6f580af08ce222c70d8127050a30d248ad585040e082449b89151c820bac6c18269848609a248ac9370412081407f820704125604121802707d62452ac2d5852b1231baac2c2bf0586356aac0d58105da0ba46c355818b22161c2bf858d190a0bac6504daf8412081407f4c59872a0e9c16d8daf2b0a3162623c395074e0b6c6238daf18b25604ac2cd47058a081c104894908da56146cd5581872a0e9c16d8d41840e08246a04e3384de41f2623ce33072a0e9c16d82070412311c16082c31a823142702c4271369311e7198395074e0b6c70282070412561c62389491922560460b8d4184aa09042f480269293081c10489491296009a648cc9108d2119462f4c9198ca11b46ef4c47874e081c1ce8209040a0c1449b8915004e24446238948922b08144a58915188f0394648846d188d305e6a0826f050a305a6a0cd4104f2304aac6d58d050e09ec6a0558d9aae09bc6bf55878412081cac2c3eb004e17ac2055581824e4a2a719c395074e0b6c7028207041256040138d83048238caac0c395074e0b6c7028d832b0a38ce1378d5a9c0b081c1048243004e17a4ac38c6f1c0a09546ad4e0587d637ac15f894b08ce386c70286811c6538161f68e0507d656046f55587ab0e0b044a5958d2b1e0a1c635558f87d60b044a5958d18be11943408c64ab1b0fac23684691bbe562e14386811bcd561e2f483eb2b0e0b0c4a5846d04aa353aac3c25518a1560e1ca83a705b631bc62c958318b209ec62a4937840e082449b8935004d560e10382090486009c1f58c5f2b0e560cac4c2c118a1561e121820704120a4c6018041004e56162f48254ab070fb4630958188562512abfc197044d1cd6285873526ad55f60c08175070555ee1a38252aaf302d41095577892e166405a8213288e559aabac7070caa164aab9c24504860c12ab8c5af013e02642c98397044155be2ce947ca79b060c9e6556d835a06bc013556b83fa16743da556985620c2aab3c5992a01559618b807b0241497614f80df24b9558e2da81a90465558624587431011557e2da81a904694976189867124b955762ce9553253a16faaadc49f2ab31674aa99557a53a1702417c757105d55562c485830a650e1611582cf8ee616fa164c2cf070a0b22a9ec55b2a79554e1db80ad042555469008f13085a486aaa7c5e30bda19a4348554d8b421ad438992f92a8d194e3298458aa971574a6a55498b6215742ea554789621504271514f8b4a50d4a85511f8ac6176a759c17306a50c36759914f0502447a184c30d07360c22aa2c17526d1550e35a8bdeaa470f14a9155418c361be223cc599292211e2a9fc4b10f7154f60ba84fcaa7716b4932553990e61c6217bc0e50ce20bdaa9bc7230bad54d63f18778a4b319c492c871caa670f2c18355318146086a415c29f062620aaa97c6b5067554b61e583c107021c9c1ec550d87025432a8dc6cb2a3554ae1de837b07b154a60358264aa4f02d416554f9a9f22192a92c7a10671548e0b9821aa95b0534a565521879649eaa8fc3b728b21ad43b8886b2a15547698a871caa37068438e9519a496089a960c0d525811e263d88789058d545e3cb82f6aa2b0df41ec551380de09923c6c3b1063a0dcc12583370f1a0b3aa88c61904a5543e3ac87a706cd1e5e3bd879686530ca410a5289a5120ce2a26c5ab28994c461e09310aa1b0f041ec54fd892653f2a85c6610b4a1c4aa84c5a508f11e363d0878caa0f0e2415c8338aa0b1ad4a655503829a1382a80c45508e953fe2b485d6a9fb16c42ec54fb8cd61c6aa7cc7fb09c553de33394f58cca17faa79c6ab0f3153c62b194d4a9df1c94a3754ed876a1ad438754eba886146aa74c3c7018a086c0b28171010a4c1ca5d54e7882214baa70c0c329c153961f984faa9c715a4a6a54e1817a009aa6fc4ab0269537630b840ca9b74a641b554d9a87a11baa6bc36b262a1c62a6ac7232945534e22a846ea9a31c7ca5154cf82f613faa66c5ad2486490402280bf02ca009aa65c3b528f61c3aa64c7a90eed531e30d840aa98b18fc13354c380d60c2aa5ec3c729795306260814aa97f09cc8b048018ee22002a5ec5ad286552ee062821b05b60b540b894b6a9730b54a5bc61904ad52d61dd85a90cb61c42a59c17306a152c61df9466a95f12f429854ad8d560d42a55c25d06d152a6062821aa94f1c94a4b54a58702215aa51c4ab0bb552162d49484a94316c42af85d6a93f1154246549d82f60d42a4dc14d06a152660358026a92f0e04049549580c203faa49c72507b5524643487ff0b75523e098813505aa0184a22548d81ca089aa45d2bd0919) (q (ReplayFast.packedGroup 6 0x1a1c4104c738dee0d42637c0d5025531ae50f80b5147d31a61d383950406082406580cf008e0b5a632c129007a0232015c207041200aa630c34509fd317600580fe98b344ec2004c358b520eec3884c319b7e09e46ca4c039b6609e46c3482d890211fc70448219a0e349413d8d028ebb1d746b482931afd1d7613c82811b551cbe1478d6c8d33006400d863318f116463ae816282ab00a46838c4d020a043c6408061181d00be0aa802f085611046fe41559bb2379c21a8de2805f0554700402980521644020802f1a0e0a1c67f4591805e341c13d882125a6340a0aac4291c5500be6928699005e09ac68d8029005e090c103820902aa010401383ed180505566838029005e20b42c8824310220e9c1ca82d525761cbc0aa84671712109c21e8e0082ab05546ec4c278bd217dc3344591856e30ac2c88c26985701046a0459198564d542c84c2b88221cbc15f847d1abd309e63282bf20f920b61d3839d005e18e4014826d061620b4601cd1b1a2e11f469649d582be55324d7c15919591f0e67f82831a1516462c885870afe163463082bf1aa10ffe30b8043081500be68383ff005e56342c885870afe163496687c29023081c10483eb0086009a3e1cd7504de35421ffc3ff1a3611fc64043ff805e341c1ff8c772b191d265288a01016a288a1ffc3a7073a3172017cd1b0412081c12080290082009c0178c4d0412081c1208041004e204468884671c0900be1f68d1680570904020802680530e9c1ce8209040a31bc64883ff1bf200a470f802b060e03fc2438c96805731bc1ff8c2b192237e40178d0713aa300c0158055040e0824142828f20fa372440893f5273e4ae46ef8cc119d6389421687488e5f1cbc630402f840e0824017881118b10ffe1ff8c91184e00a423e8c388053341c0148c0318de324433c802a8e5f11f463943ff9a0e31bc6018c9100560ffc13c93591ae90ffe6378d0718063244015802926b211f423f86790b220e9c2c3839d0afe16341048205060e30d20aac47d1bdd029e1478dc48057081c1018209040a31ac6188e171c0200ac4ea843307ca015465087c3057e355c12088111bce2c3c4d789b5014e009c0258cc902aa1d2c04181bd037e31a20aad29f0e5e05541ff47c398d630c470b8e0113aa328402a84330056081c1018209050a355c12088111bce2c3c5c489b5004e012c1268cc91792055c0b080830f860ffa650c2070412119c6f388111091324660192cd1a4931ee370853298f3183c1d1858d0ca217fc37686e10d5131de33c802898df300c34c8d2498d34d0c6784c5f9b0e35d42438c8498bb0c1c6d74c59805600c462f4c5589b21cd2628cd11085a345a625c285051e352a017c02f00563142611d2f50a0e106a601cd070526303a5bcc5f50cd1275608a810f18c9251e026932c8837015420d493784ea351a3a4c81f037e1d2248ac207040a14ac0d948e7849a0b52445cda707da367c1f58d9b0b0e15fc2c686ed0dc236dc27d8dbb0a5e135c28589d49043081c10493648f3717b433446998d0e00a60148d06863302bc5c440299a52222c1ca83a705b600a418c879b104216342bf8043007e13f434c82c3122a11b45c78937198a239c9cb8cbc926f136469049158b1a15fc021803f09fa0b0c48a8de32b16377c648811317122e3c512854d010e2a4205cc095020a02e2473c4291711208618c8c0e8f370e541d382db111600a418c8c0f0d32010c6888043007e0104161846d104211b41ca83a3272e2e2465e842b19921bac1aa879a90434e5c5c488211a2e10ac69248218086010401f86eb04062b941ca857f074616341aa850316ee05845c746999806010c020803f2b0a31441438c6b0d321a0464886eb1896317c2bf858d18d213f426c8b8e8d33312c6288c5f072a15fc1d1858d18ee0d54281893686333134014888b0632208434c8293193636bc18082791afd1a6614986991bce013c424c2851aad1a66087842d0d3120869cb82931c011e6e2bf82030b1a140c4108b7715ca2e3c35a8161199d0c6618c8075182e0b0c4458395074e0b6c103857f0b1a0824408804b0c260a3c3cd957b0a0609e46b88cb31b1611b426e8b8e90431a04648479b84f235b218cc31900511a6623692a4863318cc9694029911600440098395074e0b6c2c88587073a15fc1d1858d1042239c1838b79050a0a4c14786990052357c71b83191ba11a661d1858d18a231ac62e83198c2618e495c8c58805315fc2c8888b0b0e163441083a7073a239c1838b79050a0a4c1478c23061600a40088013072a0b6c08786991a4a0c6423693ed1bb10c661618a2506324d546ec431985864de4424879b06311a6634c8de70c124de4236842d1087211c96784008d3318b41f282c30c9e18e462a8d4b1b82184c304937908da17fc42189470d321cb262ac639074616349cf92b918aa184c62cc5ff2af61aa262ac5870822163429c8d4f19ae358c23685151721308e0088013074616340278d5718aa352a5bcc3a7073a239c183857f0b0e16442c688211116004400983a316f2308c1f98915050e0a0c6188c1f18ab18e430892b90bfe311e37686a898472de460182c3074e0e74473830b1a5a08241028c2326f221243cd80f706330b84080831896f30e9c1ce88e7061634b45bc81270d224b3468d847d1a2d2de61048205074e) (ReplayFast.packedGroup 6 0x4ceaa59c29d05ad52b62d48710a9330374640548f840e0c7c934547d8b520eec9bd8210a8e31afc37f4fbf81e63efaa19d509279f50f46d553ad8f5e21aa9bdd2850f314d963c7876ca6bb093498653038d361ce26e0d25301323702975ccbd0ee94b860b5817d004d36ae2d286611b554aee2588c4aa55755b411a52a587420e4c1d382b2a4c32b2c0d08a88a2770e841c9834e9f7f03c40134fb382ce009a7d6c5a10e253ea619086a88e731ce46814e5992aa25642ff4e418d561b0438787990b422c7a71bc5a50b522c6a715c31f004d38961e1926924f20c842ff4e1f84ba3eb270dd51725c9385e189829f0772169433080b11b061e443de8da686bf0d7c1134e0f90ce1f8c6d34e09860e37bc1854e05a1d641f413a90929bd749046f582209c0305cc1aa42b3a4f20acc1d64dfd81ba31f26fcc04727a537be03592d29bd701140664de784424904022931c9bc72eb418a8f91175a54a46efc25d062a42326ecd2eb1e8e429c0838f909baf04447a34dd186420eb26e4c0db0455361e6c383549b8b093c16c4dc1846a494c03480f89b7f01242064dbb9d1e42346dbc06504c936ce19e83ac9b5f06041114cc58b5e33126d5c0b11b4f1264a804d838cc2360a6d1c0dd0455367e0c881f49b370abc32c481f878a207a6cac1a1247d363e0bd85009b1716a4aa94d8787420b726c1c0b1059535fe2f186d09af31ef43c84d75878a49026b8c3c3049e0aac16b4d69816255926b3c6730cea17fa0b1cc9129d100de01b81629827113460943a388860e8a6b1c2032ae1357e1db95769ab70ec4a834d578c36101a650c5af194127561da89d49aab12f4a9e4d51892e559a6a7c3c52965351e1d9947c8f6700e49e744bb87d212ea100c3e90f6504fe100813e8e6708f439942a9847a0aa266bc3b719ad310e2b38c4298630eec6184d4180ce319248ac071122934de30e957a9a4b1684a764d2188864d72681c039275933fe1dc950a99eb0f1ca19481f8b5e51c202ec05d103d33c61e688589037081440d4ceb8782087a3e8c04f0fa1339e926886d19b5337e1e6955e99b71c6491f86c5032214ca66bc5a72af1333e2d985650bad3326968939505a93316920822101324aca660c17f044532f61dd85a90ed2493c10894ad0f3132ce2d0815907760842652d24d10da48fc1ae8718983f169c60f4ca18302326e36084fe992f0f1ca664c91818a548a646c59d0b7d3226970923e990b0e6c1c782d698fb08aca0f811e8b230f1410f4095812a00cc2c84c7b832e48fa63cc5bf18bf4b5c38c4c558a7a49aa625c4550b3e15d2621c5770b0230fe36094ce98730c1c1858099293130c62d4821298572c140578bdc983f02bc1094c1b8e3e1a4a60bc4b12ac214620b1c4db066a058a609c6050f924d72601c063028207740db4937926e300c14982811f59300e7df82791f6524de72d8e5d04f63992445ce5b04de3962424cfa91f5a09cc72e482d989a040c640482180d203fa3afc06118bd1d766888d210852345a397d26114611a6600d93028747072c3af439d873a27a40ac89fc873b05840af89e0814f34a4015c0a700561d741ce802f005201cc053802b073a00bc014875d00d60e8c1498c9b1c02121c23f8e370cfa385a1d1c0a700561d741ce802f005201ac6cf8c89090e11fc6d9867d1b450e761ce8dab051a351a1cec293109100ae0158c0e814f19e40158c0f073a029c6d9828f1ba1029e0158821005e303c1ce80290e5e01cc053806b090e0e8a053c0a71b3d0e8e646828f19110e763708821005e00a40158c0f074636ec14782791bae363c34c86390739183e1bf81b487470e8c0158c0f0c721cbc3198c030de61c5461843a3904200bc014800b27a6183c12b801b04820e8c2c6888b068e20b21cec3a7073a01ac18582669117183c410802f0052002c12b801b0056303c12083a7073a0e8c2c6872f00d6099c18586510bfe1aec354472f91161cbc6b4488b84f209f46cb482d8d5253d2017c047005d208601588211836304c0158283183e1bcc62186e1187e19e438a8c38904300ac40885870b1a20846a38c4b273e335c37986f70dc214cc6aa8d630a1e35546b385870afe1a1c83e85d3089216e45fd482185120a146cb882111161bcc416488b874e0e749c494c3257120b64108dbf1b661c546dd48218c72090c63c86f71115204660b8d691a8e09cc60d47398e724dea3e1c1dd011100be30c82d304a900ae0178d0300ca00ac683802918561f0a017c02b1a1609dc683402b8b0e163441681bd03d207bc0f18c7d0056090c95c88110a664d64955802f19a6345c6908cad1a2234dc02e8c54805720b40f181ef0b0e1634410802b18f6354a015cc7d10420fb40158936904331f4410928b18bf048c0144821905a20840f186e10cf2317a63ec82d03c60184032806710421a643708c5f98fa317c64283651c1d3216696848706ca329263ecc7d190a339a416c82d192e0184032806700c6336c66f8c7d19ce09ec6484c97905a081c10281b119a530ae1698c2a992333c434c8c85890e33d2416c82d001600f40144c77830e0d52416cc9118ee023c0c885870b1a01840328067126e1a6437085391f1a325c1378d79105a321264bcda3105a322249bd58d1b5624dc6b44c9198ee186412a82d3074e0e54a47809098ef0244094802900ca)))) (q (q (ReplayFast.packedGroup 6 0x57463b895ecab8f3aec753828b1d8957062bb84fcab7b162c2be84fcab771d9c9268dc8ab6f5704748908f050242fa08ec49901be0472a5fc65b1b4d50c6a1881daa257168cadb4ea99d5244aca5f8ed89d533aa4140828d222956de0ac8210ab5b01840328304ab3b0c545d6559584ca456219ecedf22d209cc89842d187860cf41684ea99d5209d475c549982b2551a3c9c3c3049a1e4a92bc3c3049a56da7d4c013004a061a712c3cd07b106be2da81af0471377e00a826485ff02bc107426384c634cc1e583cf16aa377c55c819505fe0dc403d82290eee1d940ec81d10eea1da40808d711c4a2c3440f95e517da103426c900f278e3a4a712d04f17d1377e1bf82ff84c634cc1e583cf16aa0e6408082ff157201ec0ca8377201a565474842ff9a66098c1e583cf16aa0bfcac18e2485ff098c69983cb1bbe0f3c17f8b0d16aa0e641e183510d56495c9ed80a318621d9c926923f032206847d48bee85ff098c69983cb079e2fa42d283991a9e05ccadd8ddf05fe4d545aa81ff135226b41cd8da308aa1dd43da84af0d822fb42588bef0ac23ea403793a1034a14bc01392698b0602fc0504fa98ac24d540fb938d2be9377e1318d3307960f3c5aa8399078604047d480d504561dd43b48e25069a0934a808ddea09f0eec60f4fa981ba3e447c782771f253a1e13b8ebc9c8357ac3bb4d33a9de34cc7208bad298a54a46db960100f656f2720cd3329de5742712c14d02e62c346f1c3bb24cd377e1a881fb0dd62f8cae0959c9a6753bc6ef430189861b3435d8fa884c7413c69989a9135a378c7128b550602413c1318d331bc60aac080830b00d60dfc55c8e092b5a01ec31c95f89c4b413c4d489ad1bc60814712904f1bc60aac1858d3300d6098c704863905560814080837f157256b403d926899131b2c0cd8e8684c7413c1318b551a6626a44d68de319120c0618094991c4932266998de3209e4d541318b5505560c2c704806b0c8618e4ae38e410e3e1c0429d85610ace2fbc5f686cb191139065aa82ab06160354115877b10ee1dd492789a9135a54f4a308b0d17de39042d28be8ab8f040455c95ad2b8d390615595f50ac2069437f86ab0e1a196c9ed80c71871098e102904f1a6626a44d68de30556040471293551c120c2c32182630c7257dc720871f299d57de4d489ad0556040455c95ad00f60ddcaed8ee91d9e523c14395f71f7d39064d489ad24c62c34720886d28c22fbc0d495f49a67413c6f195ff16aa4a1c4d489ad2b6a35c47128d67014e1aec3848d32ac030dfc55c55ffa09e26b44d48de3250e08147125571aae21c6aafed09f06b64312afdc07f17c557e660792699d1e304474d9269050e0cf474555ad87865734ad655f7849a3aaaafac5610a6957ce2158f00a09f0df482755cf9d9a3b7c13d8f30aa7b0eeca9e55ad91ce0222827d27d1bc7573c1be8de32b5a413aaf5c76503b1378e5d68b5501b6378a827d5eb1bbd412e8278709209557c69268228abdf0c5412e8eb8abdb21ac38942d185a20eb276dcedd1dbe1c2476d55eb86fa573aaf4c0cb05a9579e11a806924a557961e1817d018e086aaf1c0892b9a00fc10d55e190be577e4369460abbb42347c882f3215d576eaec8c21052230caaeccc1d1b320a546d655d780c606c2aeacd991ad609f460e4e418b520eec1e1876710be499c6188e410e22053405183510cb60e8416d55d387420b52ae7d5cf07860f54ae8cbad062a428412d82671b7618e414a90aaab9f0f0c1ea8ddf9bbe2eb2ae6c03d0115566eacd8eccab974c54acb55c984ba3a32ae3c07b06ee3a42978d34325e15716a3081a12ae1570eae1828904fa41d2ae1ce8d04e23a2aae0d5c104fe09f474d55c1a12e0a54746544987765124933538b80c24e2aadfc561271156561e180632b2a0222a85d1771d9a0a2489252578b520eec32d87132a162fa217cc67105f2495c38e55bd8ce2037c7335595849a5652addc3c3049a05f41a655b980c606da1b6c7a906d956de01e82d4ab6b0aac182928701aa19acad4d5a904551d8e3fc8762ab67003c0db55b1879a0f529c8c30b27220c12ad7c06525a538966b886730cea38946b355ad84ca54a403782309c4b1c1471255ab9ebe3b5c0818fbcab53492c38d47618f4a1d82935c3cf24d135c63338d708f27031c16a41538a8249aa09fc19302a604fa1b4c7930f4a0bd438a836885f319c417c55a7832a0daaad2c191046936be2d78daeab4721b4a4155a18b4a11a4388559f80160992acec07f1d214e269c492a904ca01bc29a559b9d6e09d47985599893a047a17cc0df05f1565e0cd86cb06d9565601f834cab270c7c0a0834cab23035412d8308ab1f1e3c3bc558d81460832ac5c561035207d2ac4c6c102f60d4a644c4b103423222ac3c7cd183d56160568f46ab071f346d1558187360b72abdc04909f955e69268da29d6709243558eb2aaef11542098c16aae3492c91f5567879e034aab0c2471c55498e1e183cf2a46498c05f80c70aee15f440d948f004d4b0638d92c1045555369428c30aa7b493c3b485a918621c44a8bc0a30cb64f6aa85c8690e8a307aa83c59524c90abe38382af07594e6e0d3939aaa0301840464faf84ba3ebaa7ad4e9082615cc28f54ed83465302a74c49d0826122aa67c4ad0d2953360fd81f500c60232a61c55b097a) (q (ReplayFast.packedGroup 6 0x5c4e2bc814aae2301fcaf7570f8a9e01f4253844eae1b0ee45b5502d802a40b28a7c6610772453ab85c31506222882b84ca8f2a122acab83c5af19e95c16b2c87cd1b295c0e00b800b031958e635c963885eb0c4417a42c78f160b1ab80c2db009652da17ac29f05e95bf618e81572c8e5abc1399602ac8f0c741d981570452591c19b56af832a5bf2a56c3bb0ed2493c61894ad01465abab7fc1972c2231eab7ed60f04515bee93f8710adf30c74b6056f7a65e50ac10d4d558b5e3552b1bc5af04411a96b5986a50bfd03d607a9600a4c358dc93056f58b5e13f2b79c0c72de305c410d56ef9e8e3a3c0818f90ac2b0034b0a56ed801a002c07b56eb8082022207ac01d002e03d2352c699004203d2192c6a506495af606f96bcadd31b2cb129315a62a52aaa2bc3b30b46515ab73c2651b6e01bc0f856e583fa07fc56d56e38c2a1b0ab70c6b523bd5276360949cadbf0684b3956dd835601840fc54c9a992089a955c5b525555b6e33896a0aceb0654b3a563183a258c41135661877e0f2cb3056d9850245a2660c5af078e031c6604b1f82ae2c7ab6bc5b526a15b5600b818aac070654b01923eada7092c83b56d180960b52a3dd47b2d755b3e36286f8ad9b1b34261852ead973b5c76c84351da55b2635586f8ad8f1b3436794f685c70b8c1b346a38c821a8ab62c15f2a8d5a462f19690ad871ddc3d495a6ad830a7c1d88758ad7f0f049df55a7863a0dd4ad356bd8ce25a3ab5dc3b50e25149e2f78526ad731dd43cf833aad6f0dd419d56b5801a00740c5565b82ae3f62ac3d5871b4555ce00f80192ae5499eb2d9266ad67007c00c80f4ad630dd41b556af8cb60b62b3ec3b303fa59f2b56d28f1a8d5aae6a3831d0edd593e1d981572c9e351ab54c04503095a9e1d99659251e54ba353c6a7098a0c92b52c31d06715a8e33e82d8ad435894365819b262d5476a8e836ead3f13f427f86bd08155a7600e800f01954b06926886d25815a6e35a85a102be532ab4cc375066d59ee9338799029a59ea58fc15f163d5a5eb2c92851a495a560578da6ad274a1482756918bca19dab47c45509321232b46c19b2ce55a2e1e69689877e0f6ab43c3650e315496a928786ad0b0e4c699568382c23cfaabfc0dd2afd5a062d38da6841b4a3c106567f8c6e17fab3ec7a10f0d59ee35595feacf319acb3bc65b0d1d59d63d2924d06ce089c12d80d5060927464e8876aacbb0eecb2e56738d964c5ca3056718e1249b2b37c2d52cdb1864b31566b855649dcb34c2d72ccf011cb32c61304ad12fe35c84beacc7010412b56618556594c43887752581597e0ab9448acbb1da4927926706661e62a97c1612a5d37be31c8deeacb70cd43cc56598766168c0b08210acaf16a40b09504aca70eec2d48769249e594ab2ac03f0309594e61892830e2150fe436943eaca318d436853cb809e4f2ab27c76b2c9b1e8419b564b802e0612b24c1a106d6532491f56478f421ddab22c06101f1590e1b98bc6ac7f4a3c19d563d801e005c04456398d7a17faae8c5a907765744618562d85b60b5cb15c04727c1584e00f8011019558361f883eb09f557ee02380450699148e29190a8ab67042c747426384c656cc06655f78016061a974d2e926513ace1a8804b069d34ce185830700d64c22131c0150016033208bc1171a66098c55c963d17d1045e1bf81169a67592c131c37d022f045cb1f82632c72590a08bd63f1a663acc1e78263022e49942bb92532bf60f14afb55fb935226b418f962d1f7e1aacb06411784c658e46998eb3079e557c5f786cb170e2c34b0980ad1b1621b43b6871d0eaa57ec08b5623a65201041a6549b8d82526ab09c7672c8957de0b9940b2a453ace75996472c465924b258b5506e2207c55c961317da065411487750eee493c3b295f703b2136cb15564b84c62e1ab24c37f1d65588eb23962316a9591e1be8eb2ac47588c58656459b162c32239c473287a5422b11c2632c462e1a759c2632c7e58e47599643a14259061bb8ab8ac7f34ccb02c3bd26094cde1bb900c9d6758fcb208b5517d2098c5c3952302e60404b1c9337032248fc3ba878b249e58147598cfeac8358fc1e293051a654cde0f8803d266e0232b1fc2632c7e49ec6998263079658fe5c38b552c462c32090cc3d0e1230da08bc1210902045ab1ec0b11b5612643f387572ac958ee2a38beeac730c5c5c35637833606545b456358cd603541845633a83e089ab18c7650eed58bea198be8ac5b2e1c5f493cf19fd58ae67f8be8ac5301bc1845627848a090c183560fa9920d9aab9c0f72ae54ca61a6960f04a90b3699482ccac4b1b2c38e5623ab06362ab10c86d29f607fc926886d0456587406a87b1053a0c2ab0fd61900de0c12b0ec71906c648fa6e8c7051ba1586e022804706a55866185826b0609585e74d8e8d04ea3a2ab0ac00b01f1584e03d8ab8ac231ddc4e8c76503a927364e689d1004d582636085af2c11502eb07940b0699583e1a6861d06a158361e2817d06a6011c10d560b8fbe1fe4238857309bd58260c095feac0f0af43ac56058162198416456038eee1d940e8552b90ee1c726a7cd4f073254aa9b2d3650595580603481b0abff156492855f98b6a08e2afbc37700f60742af6c3cd24a5074e3b5876503a5491e1e69246a6f74dec6c555eb879a49ea8b0c28b22c1) (ReplayFast.packedGroup 6 0x11941fe4f559c0637a42168c328c0718143018df298b311943048c5909513d163408f4509563daa7a2cf550956033c7258f830956033c7a384ab019e09ec7a24f838956033c7a38f81050e3d0a7c0c0652b8d3dfe3e993829ed7033c7a645218b9614827b0c61b24a13d5625586830cfa1a0406797d31f063dfc7b08285051e3d547b58d370e123e02be9c2931e8d5f46392837d276158ae1e0821aac23585c146828120e954ae97286710ef654aaa85c15913a244aa914c3bf2ca5483e06e849f2e2d460e3b4924f0ffe063e0c78798a2ff16cc1e68234a29b065411483752c2144f61a3962aa0e3140425e850509f615dca57450580c600fc282505fa41e48a47874e898c6a417c00592d30db65f2c82f8e8900861b84027950b04fa09c475b4e89a0be5f2c36f86db1d1201048389355227a0a0c8a65071a0be3a2402086df00165f2c36d9071230644f28a6d1d9239210a48de50718c6a4b12744c63520be002c36f86db241e3a249629228a0bf193436d86df229a4e9cbe597d11d1248a49aa842520e245fc1ac905ea0e3110c8385229a3fa110c9144e898db63c3c9f886db1d9a5f2c21283591d115f46205920fafa23c9c216920eafa310a421b8efea29b1b7c36d93a72fa243f421490d6a27b44f48a6518384e20a0c8c1915eafa318d436d842321cd5f3e1389168af9b071c2868552af971b6c37090c4908711b401a884326f15f2683c908f04e63a42838d07106b24642be3c5ab09f5460e8c1842922fd5f1676884291da558de1e09636af8716ac27d97c18b02174abdfc25d213d14de26b8536abef005cafb4f239e3e3c9c3848f22a28b16ac27d85810bad44f68a2842922795ef69c385bca5570f3495557bb832a0b3a928c5ab0aae4942bdcc56926355ede6f187cd247d5ed66a387cd18f55a3618e968caf670354208848aaf6318dc20f57af81ca522abd6cd250d6a53e2bd5c3b304215ea60358948af275e4c22284392361501613382650bc6501217fc5a705fd353e1bd8d4e9c4b0f0471254ed82d253b271bc59b1c6d333e2d58cceaadf0eccab743a7874e029c32d839505b530e6b138c38a9770f1ca5d52e1878a4b84ab08354af4f5e9c5ef854b15615e9e2a7854915695d4688d9750ae4f265cb938940a5b34b642df57a59de610f478e57a387721c3abd0c3b704255e7ea848ae0af3b1584956558986fe56229ecc015001603428b5c16727b1457676a827322b93a1e743916b04f23b82743c28f1d0d456e768915b04fa4672bcdd2852a11492665e8c3107424922bccd50914415e5eae28baaaf2b20942e0513b89f244ea3b9c7730b815e2e32285feaddf57145c2410d8ece1da49268825045604342e04107adde041c72b810f1e6d56aead58f3daf16398c0878f3caecb5d944f6854514a95d069d0852ea26744ccba08e57022a3e6215ac2b50cb15e4e8db842d23815e466c38408aee75dc477997731e39462e8c58f1d04f63b0abc7c07104653b6676c8ed108563b4abc6c5e325595e2e08281091ca55e262c4857b09fd5e1e62f85c0af0b02c48a74145828a061abc1c26f050a3b02bbac2412ee94d761e182d726ba0b6aaedc2811ad55766aed95d8ac37586c98657658a9e5d92bc0c3a11c1136be1e28daeaeff11b44da576da2365db20b7c4c102dd5df603e81d8aef73a3c8558281211947fe22291feabb7576c14782931b9d5de6b0982d4aeef4b849205771aee2482c2169224aeeb091416b577388563c0abb8c439088a47cabb7c5990b2e2f92bb6d1a31dae0a24894576bac364c72bb4c9eb0a96292abb3c1910a695d962a189f2a7b313149ec5763aa12282abb0d2d1080e4b7c30d8352aebf3b5413e915ca31709e4149918aaebb5cb4204575b8c221032bacd759156a15145f557598a9614f455b5757a5361c3abaac59d0b32165c58b4d87809e361a726ce4d1d9e044c772575393c6152c50b572d878a05f4024821a9baf5cb46eb5751a252457c1398ed696f3179c5bc574f86fe07eaba6c3c52ac20d441a7824125c1446e88d8ec304de3aba88dc28504f2446aba5c191059d5d260578accae8f102c00885feabf757ec0685745964e335c568416f863e05baba1c619282d4f6618f93d88f37178c3cd5725868a5c92ba0d1330212043474b573f894a2f72b9ec39902953ece0228fb2ae77034409a5739a43248c421c8f10ae6f004406857358c2e101a6dfc6171b7d56ce01f8fb3011d041e08481051c95040ead9810702063d22b99c1a1059d040e0818e96820f041c0858e4aae63019cae3c04101191dce3b9923eab673e6479b81111cad44ce7c895b3214d0b3e167923ea23b02c40568ad49b670104a804341868236ca14ad11d052a44cc13a828d2b8d0a5688e829504fe571a899ceab0502445a88ed11d226609c414495c6a26745c41398ee8a23b44cc88e827d1d615cbeb97973104ea0a3476157319d5e0a0488d572fa28e3c74139918a9b0f0f0c024804d1b0d5cb6b968f49021e3a5ab96c113022a392a6ebd0a71bae3a3ab95c04905b15ca61389076ae4f128423c5725a5a20d1c2805723878a080c715d2791c560eb2b90c0670265426617682e921315c7e3ff85c0ae175c2c5b58317145d5c76034806103ed5c6e508831516695c668e88f5f058a44a2b8bc5c10ee608aab8acb27062e2842415c82b164d))) (q (ReplayFast.packedGroup 6 0x308c3e043fd80b2178c30c9403000630f41408d8c8007181434d8649107e4a7cbf1840307fa000c61b441b812a20f40f393e70dde18bc1f280590afa162c71d8c330c161a6c66a87c125ea106c2838ce919de140c12785e30c32500c71a8d8104761cb43278e390d061c2471f4cef957a15ac03d84ab14a533a626484dd27fe332a66ac60b00b2340c9b08ccb09924ffa41ecd2700b218bc3028649107a4bd402e8cd48fa71f4c02e4c3f812a38b46398c3f185f30bc1498da898e731cc6914843908631b2639cc73191f02546934c7398e61814317809500b2192441e92f500ba57649f38cd498e70254630cde91b860a446ce4c3f80823794302862f00b215f42c583dd09f638c4324883f107a4a7c97a97e500ba331c67783451f05093e02593f2812b0254127868b0c96184c02c87070e0a0e5c1cf82410bfe30fc44f966700f6232c1bf852987ae2642127c24f073e02540928c3f0c720ea434083070a52342261fc6130e0e0ea43828397048217fc343801305b60952294d7a904f23412127c6811a5e121c64140958d0e093c04a8c36849f184c383870500825064090808d0c961a62090c3a9072e093a04acc250c1202542948c410db60482294cc3d184a104402c85850afa162c36281210de213ec617852f03d7135c2858bf6812b309402c834b0dd6302c61786ed0daa3084620850b2839016604a8c3f2796149402c852903d64dcc68c8c11086e348a61fc0590a52303668c8c11085a344a0f5c3970afa0e942c586c118e613fa04ac0951a4d04debee8c290856309204ac52900b2346421c8c1080b314a41d483970082016409b966504a24f2c12b8619012a380cbea97d303d60244127c12905b507ae032806319d235dc0f783591b8d025609b93cb0082599402c806300ca14a404a97e902520244689842b085238b40f7824e812b5f5404a413780b20184294813700361c1c382824125a25f546068dfb192a380c30981eb0bfd303602c8529026e4b44bea801b0e0e1c1412080950c261a8e32585fe83d718cc2408e0a826f14a41d48397026e02440948d1903d610ac68987d107fe0b6a0f5c52900b201840328063026e02440948d190752006c3838705072e09040f58cf32832184c16d85ff07fe18d43198ce508521a8c37b8cee83d734643838705048207ac6c08c870c2617fc31984871b1107ae3838705048207ac64e86130bfe18d41b28ca683d7346438387050482349c30985ff0c66121c697413780b2018c032801b0a521c1c3828241026e35dc67481eb1c06184c2ff863506ca38420f5c05900c614a467480651aee0d646e381ef181904de02c806300ca04dc21a842b18c20dc461f8359072e0e9467781eb19c930fe1cb83a51afa35cc0f5c1eb187d31861cb83a5181a07bc0f58dc3187f4d341a84c0d8a5215f42c597d32fb614941ee8c60826f0164030806300ca04dc69386350c660dfc351c6a319ee121c63f46a38d46321c1ac8c8e8d471a8c6b7835d1b211a8e24383591ba5093e6798d8106b2373a09bc39f075201640308065060a021400d87070e0a09042ff8613049e36b493d970a80b3010429483a9072e023c02c83eb0bd2095412b813718ca0b6c35197d30d0e38b470184291bd11a8e0478397074a5fb43758d272fae0fac6894137872e0e946ff97d52fda1bac70180959bd2109c70c40598082023404783a90b1e0e5c1d28059012a04dc61f86a3279504de2c783a90082023402c8095003a023c2948397074a09046ff937703de04dca70940b04a104de020808f0a52163c1d4808d00b202546ff81ef014203a4a9481371a26109c68c41379b4a372c13b8d7a812b319409380a080b3010404781bd011a14a41d48397073e0e942c58241004e04dc6068c3f18ca049cbf483272b66052c0f196232c320b6cb7383ff00b236a46e682771af90166bf78d7718c632546ed8cbf047601641f184d901295fbe2148d731b3a09dc6e14c3f8082023c294857d0b1637fc9e58c3f0a4937febf797f11bfe109c70a57f1887610a46fd57ef9bb637842178de4afd30ea41cb825104ae186416d4c0da6924ddc0a545298a524b4468946a3a69a5fb2294c3ed0e0e163c1d585850afa0904bf484450a525e2c35197ef00e2019c6068c1906ca3102bf7d7e9088a0904294978b088210f4bf78c190e0e0fb42c2857d0b1e0eac3518c41185e10841b28c0cafdf09041f6978b0752163c1d2858b00825cc404782552fde4d249bb81ef0296009ca7080a1024e35ec67683591b955fbe6d4827b1af95fb69bb81ef06a114a6bf48441088a4f74038807300ce303460c8c2f06ca14a4620412182423112bf5c3ed0752163c1cb82411a82023c05082db004e45ac12857e98c82349abf3c23b064e023c0de83e30752163c1d2858b024e04a464e8c6d0142016401395b3026e052c66580952692136471646418482184cb3f45298e0a1904294578b8e0e1c141f6978a906719c45d540038cba000c41953ff80964ffabf2c42b1a055f8e302844526c159fe383870507da59fabf0c14103c206dabefc46d080114a629486d0afbb10e42228ddaafb7373421a8dc6afb31b3c29757d788563462bead7d5086210f46ed57d59bf610ac6f057d3afa610ac21a8de4afa737fc2208ddaab8f19041ab405f9af6017c6fd4f8383ba4c827b5c60709ae) (q (ReplayFast.packedGroup 6 0x156382861d069601520f3c0410cd601641d48585073e3e04a80808d1aee3254187806305e628c411c80dd166d044e68e80030cb60254089804100ce5cc409381212fd65e3412a4113812a0a4c13d9355183102560008d188007000402c80951bb6381c30c8da10d0e380c0898c290082095c19382911b8e0f741a28e0d000632fa089c6871c060a4c6d0409584820fb432080951bd238d430c978b1b5a360413c8c330082019cb9897e704ad02569aa8d0900bf09ec68240558dde106a001c6051a061ce494f85df2765000600183a300aa000470c805f1c46025402c802f0c323694149829104f630b46e58d7b00824e3412797e91c4e180c661409580060004348805500060e8c0008e190c0a189c02c8da5052609ec6168d7b271a18fc71394030fa633b202fcda505260a4461683dd1b95000602a83a300060164309805f0696330c00086eb2b79017e001805500be19e47108487193237bc02a80031c46017c33c8e211b4a0e8c02c83a9073e15f42c58d7b060e0bac13b8dcb27ea330c28184dd1761017e30980550746000c20880590e0e1c141208e1d012a3884316864f022617fc31a86391c4e35ec02f81e718ce599c6d28279185a1cd42438c9883cf08ec30483e503d61f0497a872d26ae1a6c70a86eb1c45044e00993d300aa000c04a83a9072e0b6c0898e2903ce1bcc6e541e79b4a184c009825700360ea41cf828f04ee30b46bd873506162522089c0031836025602a80031c3a184c02c870707521c141cb839f048218cc2ff801327a619fc16d8e290a520154001913d0e12388a02ac3a300b21c1c382824100aa025430986330d3217fc00993d304ae19e41d4839705b6044c23289b48227004c2be8db103ce20e46c28279186e048cae69265261902561d1811308ca119c04a8e35005e31b204ac0550746044c23384a90f6600bc04a47b380aa0e8c08984670f65044e02a81130f9200bc636847f095231223e4c11300aa1f246d68c6d08fe327441c8d8104f230cc0918db28f93015408987b3895211fc3138059193e1ecc645863f052630249c69403194e31fc9dd805c895320e413e80470f9235ac14984a918311f26023828104f63074254c0610246023213ecc5b04f6315a089c3a3022601643e48dac8227044c1d1805901460ea41cb82db0f9238d41618b8882270e8c23f803500aa016433d87c91b5a38fc089827d193a20e46c0427d8746016413c82771866373c1ee827d08021f143f8872109511ece64e8c8b04f6321a02ac3a300b21c1c120847d00aa390c01786190cd231d423387b31c721f2631393b48f671c144da864b29ed015623e83a300b2182423287b31876015401884010f964a7c3a6883f0f9236d408a828f04f2020c6e98d8927ea4e7c66681bf19ed1f2671c8627276d1ece32d847d00061a4402083a9072e5064b32847f19460b6c39ac061008215f4091930d24ca5baa301c32726050e8e0018de10e6a37a43018ded0cf20e8a301c0031bc20e8c301865b0e6a37a4309870707521c141cb82410c6617fc009825505b61cd46f4861304821c1438386330bfe004c12b8255107235cc34c83a90afa367413c8c2502465bac932935c8c07000c3018de08e6b000c6f0847d08fe37c464988391845180e23f8c92874711f46f840018e0a1b0c37586d50dda0c9c70a8e271b961364000427d8c0a182c71d41eb806a5f7a0f3c47f193d025623f8c488007079c29d809500b21c140f580031bd230cc02a86030c3a0d2cade8ccb0d860e8c0e584d9068e07dc39a8dcf1c7a09f49d08d808c0702540018de903d630cc0f380591c76135c69087c10f8e4bd4965885d2f9a38f467993a107fb360413c8dac800707ac00183fd1849000e04a81e70a7607ac38295d9000618741a5841b868e56f43614003812a079c0f586272bb2181402c80030c32093c6058293182636e2001c1e7012a07ac31395d907ca01640018c3d052636e2001c41b09ae1c246098c450dba000c620441b986e0a4c6d841eb812a07ac1a583dd1a4e180c20d8cb9052232da301c09503d60f74630441b80b202540f38d270c4e0b7a000c1cd0a16000439a41eb812a349c0f3853b0b1615f427d804100b20ea41cf86270c0607ac6f9841b270633e43d98c2f1b1a09ec6dc47b383d61f2220dc0590f9e4a7c3d98cd108361f263e48dd48837093c1a2841b0c320484a1541eb8c06189c0f380591efe07ac61f8c731ade0a446b54c7384fe09ec6cc4c3f987e337413d8ce0987f01049eb4c239ae609ec6ce41eb83ce14ec2c5857d09f64e340f58c2309ae136c6fa8cbb06ba56bc6e185e3049d308e2868585082214ec2c5852f00b22fda0f5c5850822079c29d858b0afa13ec9c6852f008201641d4839f184630bc67d81eb19c930be03293c7024e58646db4c2383ce14ec9c680950dfd079e64781e7107b20f46864807896211542cf8806907b0a4468447c9852236e20f3c1e71a721b8c04a8e2d0c4e38b46178de500b215f42c5804107ba13ec71887c9198e4dd41a281e92da91f2630287c8883701041a281e92c7a062a201c00f001606da1fec2931b39079e6398c3f1a261bbc04a883d03ce0ff426493ff1a6a137465743fd8836181404a883d03ce4f9c377862f07ca01642be858b07fa093c2818403181730f460587c98f92340a201d36119de) (ReplayFast.packedGroup 6 0x439190f307da439c26080090172171c1f783f10b2616cc493847f08fa56a2260c7231a7d000600480b90b8e0fac47c84ab136a227ca198945078e490c26083a9000234fc34482d6898302e4255889f0b5a1f0c00d83ef07e217242c984c10b663e9406e89268b8f080c47c40b987da0fac2e3400987da0fac00480b90b8f19042e685c70eba345c21387c88b9b0fb468c842b084e306c69345c78e6a19041f783f10b921d442e385cd0b251d461f68c131836044a2e4c3ef07e217242e785928e6b19041f690e7176210a43e490fc8c831cd41f683eb1a26435c8638d11085e1fc486543e18036004c04740b981720fac1f690c70012302c60d90cd086a432c21c8e930036004c851808f07d607bc14890b6817300246058c1b0036308c2168429085643ac87a8e9b184a42fc05c80a3025230c49b687690ee23f8c412886b0b861e64199864081730024611842b1816306c875842921ea10b474d8c25217e4414012801b002600847a68035185e02e49b693e901163f8c80b81bd027230ec1f0965d254230ca05cc0091816306c611842b1e9a441487590ab01720b0c61640b98012308c2158c0b183610b474d90eb024e3e7485591051e9a30bc01a8429004a006c009802101721d443e28c33187720942e189cc9867493c1f087990c161012617c46d185b1a2487f4c258036004c11d4c2380120fb46058c1b21ba439c22090db07da1bd485c82912149306e1f68c1b21b21a2c8734c1b9836004c2168429184643f47528e890dee444c862934906ba407a611cc1b08521bc434590e898370fac86b868b2191302e00483ed07d62ec460586f11826431c21790ca982710ec21390da98170fb41f58c0b218e10c48664c0b884e10f486e4bb187da0fac86b842721cd25ee0ac8fe092931114af947398e72378a427d79b19ad08fe427904e847b08f411f875890f70ef4be844d389a61ee23e4c7c91a3634743f890f290bb0f3c11a484f815e516a39ac83f0e6a0fac2e485cf1a263444937484388aa536241fc3eb21911fc62e685c724dd1f4e3b587fb09c11cb61de83da8c8322b408b898a80ef0eec3b4924f2b4230c2004c077138200242d4872d0c8220942e0849713691ce69428c348e5b00241f590cb0e5a20943b4924f18625dfc61a472d80ee32344e043e18ed2493c6f184dd0f3101de00494d5136a227c00483bb0416004c1f58021015e307c065877110d61e64355807713761c8c7b987391ef901de1f583f12f8d00ce627926e8013002403b89bb096200cc4da8569137607f44658cb304c31dc462540778ac600ce004853b136a16a40fe89c10b7e20943b4924f1bc630c466b8799186a00cc05184630152251432d846d0cbe19743da84b1097212dc4dd856710f60f84012801b00260fac01088cb1a8e25ec35b93db109e09a4047872d00ee1caa004c53b136a21ec2d481fd07c2009400d801307d600844df855d138216fc4128769249e378c6188cd70f3230d401980a308c602a44a2865b08da197c32e87b509aa1a7409d82011376205c004855b1196351c4bd93db04d2023c03bc07704c23af23e4c5d11a7a1f0e2e885c50b9634fc93747c1abbe208a3d9d54d18691ce626b84d928f91cd61f590d68c9308a44934641a49e1da41f587991bc61aac0a684db0a0226ea319ce8722b518b621691be8c4b475c28a904885bf189422082de8c5304a4ae6462780ca4dd2311c6e11e49181626e8d0306664a82301c1e32b71177e78e8eaf050e3b5a294c3c128cd13062d69309095316cc2eb441ba1523a640848f9a87fb5e4c76c4113822643d4874843121b50d461a890110a1e43921a8c50d0a16407213ec27d1fb6135c7f4427d89b6136486941eb88fe3e8a0f3c5670a010486260973c8227044c875843521b1044e223842f21b902562d585d480b31b041a8405588fa36d2001d2d1000302549aa8001012a19040f583fc8003000c000805907520e5c12080550c2619046ed8c2900825064b3281211c0e0b6c23281e71c161cd408941e78e0e1c1431989b50bfd048600086411bb6184c00180590e0e1c14120802f0cf2318c3428e0b08ce384c4da85ff0c6a1c54708405580aa0252089c48119290156120805503ce044c61b86192f160482089c1131a560fb4383870504821864bc585ff0c7a36d413d8d88822709040898ded0c325e2c611411380b2188c00186050c9220fc94f927100ce01041f68241022600bc30c978b04f9044e1cb857d18e2044c2408c9e83cf01541f6800300b21c1c1d48705073e090471a8de9005e1864636978b0bfe36b42338d810c7a38e418382eb175d01560f38d271a264d5400184650082196c1f6849300b21c1c382857d0b160904348863d0bfe187402a8d8d083635f427d84d70d2e1c945f2441b9b1a019c2be858b26ee32d4281934a80ab019c314827b04fe36e46cc80551b5208ee0f7808e80ab01547b541e798664d54090cc1904f63072089c12301324c34044802702ca490202ad29f107e4eda001c00100b23474001865b022601540908e031bd230cc3048d091a82210c11d41218c8230a4a0c86810242079c70540558226347400180010836380c25480551c1a1c243798e12895300046e38001051e368220dc1130c8236b413c93551b010e8e03187c284774e6469741eb8526576a089c1131a11))))) (q (q (q (ReplayFast.packedGroup 6 0x35f61c0940c9af7252c67b91f09297252c4c84d778cd64b6a6b9d13122a609ec8924d5f938e55ba69ec5290ced34e6335859b25b534ae77f8d2b1e1d02e607780b89a6b5bec38d4d2b88563cc268ec00305ad31461f683eb18a1346e0ac82fe826f04dc7aa4d19876e0b0c1094d1780060ea41cb82d69a2316bcb064cf982b23f3a67bccf71349306e1f58c1b21ad24ce1e3893299ef104c4c84cf388723bc2677c3ed07d64364864842d1d2d33b68a185bc99d344ac0ac943099cb1f8c4144ce18826122266ac4d10f71334624b85c098a3314460745038aee140a666c00911e5331e18a80df1c3d330e9698308996f037cb474ca7a2aa477c137919a99471b8434b4c9f893e226264ec497093626d263fc377049622b24edc455286926b636085671b1d262e06281309267031493b43f182ea159c1f8490facb2200427148db8d6a3fa212cc259135922b618e964e8bf70a7c0728e1a84b324cc48783c10bee17c42f48025002617eca7782591cb2262ca5388ad018a5c1c0c5821a915b22b42f8801b0026236c044807b1d1e09bc9698e8c931717c42fb85fb0bd2096472c801329de095c499890f0036262c675970711b63274456498b931617a42fd89db0d86273635a908684b353bc4c585f70bd2009400d801300420adc12c824b139a19a463f9082993b022403d8e8a93830fd4864496f832a3f3a4acc27d1fc124ce98f94ef04160094009893307020612499d31f29de262c18e8381263e0dc4499896f29de262c1d989c10be2006c0098959066e09b412e8ff5050a023c7364959a9de262c2f480130f461d1412b8959053a59f24acc959077e53bc4c583b31382563416a4959926653bc2f4801304b225644b7898b0be2006c1368c9984963256188825d222924ce39283cb29de262c10589c10bd2009400d80132962024c1ed895904b20dc41c0839311b60614b0c96fd049624cc7f880ef062e22b2649c71f28dd277e1de8c949383324c46d801b00262704047808107d6277c1f68e951d2610ac4e04c9586fa56c24efc9df19260f82622c3d700b30e6402c49df93be31121f8c3eb07e25bd24efcc9d1926236c64c8c9f192a277a64fcc9306ee236a4efc6f70dd60fac77689df1dc1326664c8e9a93bf13744ed855913bd327664988db07da311464e8c951e09327664988db07da1bdc64c83771dc5326664988db192b02044e04c93a94e26b2647c42d1d35277e4e0841313bd322e896912304f23ad2643c38103f531fe330895898eb125c23c4c73879a545260dc3ed21ce306c2159104938f4a742e148f991f226d405a8944919f271c0ac88ce98db20943ef94d298cf5a3c951876698c7570cbe44c618e3e525a62bc6611abd3126412924f1a4931162e689c0988312942e04c3f832206fc11c89bf81aa0462493c46d09ba085244fd2d70b751fc63f885db0e3e00023f8cc3f0fe217341f6801b07d60084343868b0956175c44f89b50b6216cc22a89bf01ee249c0ff80dd1b463e6c7cb8f951f3e1dd4284846b0f6930fe2e689b50b5a23e43f885e90036004c01094d50e46227c06585db0d0e02340578f4f0cc2251416c825727b603e408345878b0e175a61ec01b00264c2c0144c3b88aa1264289482da51620b460747f18fe230ce2e689908fe31fc442b4c2f8d861c0a616c4552f09189631291be984b16c429847f186fa17c42f4801b0026095c96992f28b9b1fc42e68725292e0f8241fc3cd28111fc63f883eb107e26b42a185490a9e26944ce88c51aaa23cc611c721001120fe41f85cd0036004c255808c92a70f2c97f483f8fe2254c1f68c230fe210bc41f4c2387d6431a609c5b3176316b42eb495387da10a421d90d8929f0f3caaf494b932e0fd44ce48378aee49023f8c94b0bd2004c3f8825700361734047894f06fe20dc0468953024e1a049ea8bb1181709dc85e4bb1a31e121c7d849538026006c2e6808f0fe220dc2f482570be20dfc4a9842723da4b4c13b918492a717c400d83eb23ce4b4c13b917a929f0fac865894b085643d24a5c3ed21b520de1f683eb106e253c8df48378026006c2e6808d07da0fac8df8837024e1a047de848723a51fc61f690db07d61fc44a5894fa39e10ac8da494b8fe20fac4a58837003617341f58c650d0e0b647af91b5176247424a5c7f1003617344a58c650d0e5c624a5c3eb106f472c21391b48fe31fc44a58687106d252e1f590f50856432a3f8c3eb12961fc487a494b92961a0441bc01b0be20fb41f5894f084e20dc1378952929f17c400d907d04de4b4c8c2494b8b9a006c1f587f11816253c63282d91295253e34986f3129e109c83e828323d9253e89c828323cd252e2f883eb0fe2302c009801b0b9a0234093894f04de252c4a9d2d322f5253e8a484871f55252e137828312960b0415f8f7a929717c400d85cd07da0fac4a5841307ea254c4a7907125a61bb48b74c0b803617341f586912416451c91c8c6505820b647bc8bb188da252a3f8c42b050e44e2316c62d23691f269c384e08f8b5dc421b844d088647d23e1c429086a3bd23aec3bf2761190620988328b9b0fac2e68641086e1d462148e928e6b110478246418b9a19041f683eb0886431a320c3ed1d2917361f683eb0b93432c86d842d1d3113062b0933c87df1b4c29740b9879e494a000c0b9001200042d688f88003) (q (ReplayFast.packedGroup 6 0x1a2c326864b05ae23e428285ff1132490400f973680ab34fc45d88ff0db6015247fc6f11a7d1a66378869891e700fc0318141036e4cfc0c54699864e1b94479803f0afa162c36d805503ba05040c593a909f50cc60018d991a920cc46dc40558002162c2c285331aa60e7c11a80030e0e0ea4382867f0d1619343258e092b5e17fc34c801f01fe3e3446780551b4123ce00188f31a9a35841998cb091f32dd449c967f1bfd23ce97e8331066a32e244cc0031132352462d82c51b61233e141826f1add22ee45d8d0891970a1c1378d80918b287406e8b229133000c46288991ab9231616082bf18e122ee45d8d27050e000c68048bb8de634fa44cc2c318a521be13782851831216e0018d6b1a9209cc60e405580aa36921d1c03f07451fc625e855709f51736437907c8593092c16445c78002030442d43eba01a3a440df8fd880675d640194259801e4d02019cbed17de150455c4025aef6009474d8279212d0096149827b1d19004ea41924b25c900263fd87e0800300cc00089910b9a00946ea40018066002400089a50ac230ca000c03300260fac4ce800104b20fc62cb853d1af50fae1f88008826f165c62f85ba804b15a4004401380260faa010c5c1003755e44114013801231346ea400980123754012801b002600842be85850116303460d40218fe2009400d80130042171c2d585cb0b5a157460d808b119e125467740218fe2009400d80210b8a16cc07b81368b8f009493782031b2230f46068dcf1376171c4d788ca801300246e543eb80663332004c3eb0a76002401988c511e615142a589a5133a582468889750d560ed42cd870f10d21ffc47c85c087d700242db80250066006c00983eb118a23cc44c88f9117616bc0458991129601f42568ef091f300940198c9e917700cc2cd85bf104621b445d9461134922ee019859b0b7e209492787df1046493400488f3004a226449088bb1282309c4cb48bb840649bc01983c7132e23fc47c80a31175248601985b51b4624822fbd5a3104517a60578f3e87db03bc1e792ae84d319c496c41b38b6a02e2012c3ed0366096461187211836173429d80330bd2009400d801307d6008464e859b133a265c4a585bb0bee20941e380c50fbe1fe410d814d09c215cc237865b05b249dc127808f04d218ca611c1b304b21c8460d83ed2e0e06cc12c85f78b9a14ec019972687db0fb401988f287db06cc6118258836706cc2d98205183617342b180330bee17a41f588c507da16b4a5e926f1282265c4a586690cc237b21f6c5cd0ac600cc4ce855d1b9e23cc0ac894b00660fb41f58cf7200d06ce60d85cd0ac615740198025003606cc46289a5133a24840cb8ddb1b9e33e44794ddb8066231460d85cd0aba26944908197004a006c0d985630bee17a41f594bd1282265c4a586690cc241726bdc6cb18f1306e0198990826f378409b8d7a928b15f42c285d88be303542f848bb8cb63542324c3cb250d17c684c95dc8067529c6ed803284db031416a40338066096400d8013011e192464e801b0be21c946fa826d1e36473413c91888c932514392803304b25a2c2cd8df509261704411924d10da22ec60d86489bef06543b94df5a96225126f9d24f184f1c84a8449459bb600cc12c859b184e124c4a2971f10d1251639281370bee17a4334868f0126251437b85cc9be3566c139828d2331364600d8013011520ee41d8d9105060a1c13791709b23364413891609bd31c9471249b5a582496a4a2c9452a1226d26f2c1ef03c614d245dd483117535ee6bd90ed090e3e626f0c1371af611f423f8fa09bb700cc6eac72104b1374e39f87109b1b166c68ec49f0b81309e09b8c270e4a1a4a628c7252d7d272e33880df28f100ce393803291f30ea468e403380661fc42e58d8c87c310c42258eee80671fc462885c50956272c0108013019623fc249856907c200cc60688f89af704dc1f690d91f2e12048704c51826e35ec3f84c0d87da0fac6068c5124dd373e3f88025002615a42b181869397080c4e5926f0fe217146c6c1371af71a5469ec6f7012534e683e978322b9272e1e0839f07b504de2fb85f11a7209644e581370e5234f209bcd3904b2272c2d68d7b026e363438f85d89b1b34e412c89cb0b5a080c6bd926f00060ea41cb866b1b1a19ec16b8941132e1c6c6e6d27f2a11363609b8d3904b2272c2d682031af649bc1f683eb1bee384c7148427132104de69c8259139616b41018d7b24de363409b89909b97000412c4d7b9af634e412c85b11b1a009400d85b303661fc41f683eb0ac624844628cf7032e252c82b4d7b9a7209642d889a4826f34e412c83ed0036004c1f586810956022c09b4c3d8ac61fc24e5c9cb1af634e412c87290fe212ac2e585c5187a49bc1cf839707b535ee69c825913961ca42fb85f11af652c433b4db5850a09bc1438ec49af7272c2fb85e90cd234e412c87290fe21a5c37b8856939734e412c80130042265c47989cb019622640578033094626424e5c997139612544c849cb9a72096425587f107da0fac2ae85631af523fe00d802924de0e5c1d4800305a9233e7d483ed11fe272c4da88cf08263f726d9d117224e09e47554d91a2b209d48d24d8f81fe04ca6c6cd3904b231362b487f080671fc47a485cb0b8a31340194d398e42327469c4d898e3e519a6c2c7250a51) (ReplayFast.packedGroup 6 0x23446a585ab0dda212a448c22d112221f44538884929b0efc00882450482007caf448db8ea21c9c116824300220064120809329aa023c37b8d4a8ea308b43a8889529e223044b885eb0022008c2fe86c3031635b44cc48a39fca3fa435a897d0cc22532440c8911102228c0ab88da9b2f1c8c60947518bd6004411687510ac61034011818b0bfa1b0c0808019011626dc26e807d118113761208e931cd64cc475084dd130126de0088023031617ac2fe86c3118e25dc4db8d6d82be236a3a8c1010022006404585f90be617ac2fe8cdd193a26342e4c7510b91348e2d98019003e4cac686c235079e03e24acc4871f2920b64c28958845b367c1c08d970ad235b438f85db1a46040400882450032008c1238241003e337404680cb105a38c42bc85770afa34340f98e390d0e1b8416c852f079206ec1d6822d020d38e612182411a9538c600885691ada1c7c2f5840b1a46040400c808d1b3e365c1218023048212a4a3481bb03e606348a28e2d8dda352a6cfcd970ad235b438f8d230202004400c801f1b3e12a407b808d0196041a6cfc5691a46040400880191a1a02340fd4d979a46040400c801f1ada1c7c2b485ad095203dc2ed8243002209040468d4b0d0e041c06683c72ee935b63918d429a975844b0b909704e642026a1c2430482422c84f826f2169348ea7194a51129343600880230b5616b40c64cfb9b3e48fa671c6cb2c91229e45388810b525ed266ec5f300324b1266cd63f1bc532d63658e1a995357c43b3498582b2057c475490586f25bf2278c35121b643ec28a9014865f13c4812913e845f0d3c1178971069e08bc45e832f0046338c1228019048e34341d683cd0362261448c422f865e25bc117890511de0f6400c8023079a06c446e8985832a4032482c96f02ae008c008834f030a0cbc7ec422f92de0cbc0118011069e06146718245048e26141d6965b0e3e0c74117969b120108be38f968d120a17ac0088559045e102c28046d38a5e14c4362819129ad08be2ac84bd0be61b4c37282950846006401185350a5e08bc0d842958486090414a49858e3e01524b7d31f11810cbe011834f19c6006419781b1036e25bc1e69279130a0dcc45e88eb039a05644c085591a4526160118011030a32ba4b7c97106ea2302197c02300220d3c0c28ce304860914123832f130a0eb41b988bd12e20f344b78918930b32d41ac8ca8865f0d3c6718245048e09044c28cdd06b233ec1ba832f118233646a54cfb99c60d3c4c28cdd06b60d642f985fd117a23ac0e6815912e226041e6901524f215643688cfa99bb090c12282471a8622f40e0897119ba352a6a1c243048a091c1208375065e23046a18d4b879a0eb24c2c34f130a07041b988bc930b0dcc1a788bd123223ac0e68159130216a480a88bd0ab2158c4c289870e420b3a671c203069e008c00c8205036208146a588bd12320ddc0ca8ce29a97090c12083731ada352c1378d96869f0044011824704820d3c1a686c1030d38ae06f80dd122d38a6008801f0199389e962853491c724e445a815711c5387e70f8e2093870b1484182bf21590b1616282c320ed25f64be86b51385273612589cc9c470f2cab94e218486090483c908f04de428270fc24304825ca48464e1d915e02b445a4e1b863a5ac270cc4971429385608b8a569c271f0c7774e118616589c60e4e0d802a002c0654e0b935a4b44ac44dd5802a002c6ea4e07a8be1b0a701c5a10f6937fe238857309c137ee1e7885898cf319c60f4df5894e170a167c1970a8a0b3a6f0c3cf01de08c26edc3cf1b0137562d98c3301d608ca6e9c82f023d373e1988d249b97169461dc1ff187536e692995e7181936c626281ad0a6536a62a28c8c88f711ec23e87b510e21c5a6d2d5b9001e4fa26d0c5970e421cfe39f8d249b3b0dfc0fa4d99882614624a3c4ff128e13ea40dc5b31035364633892da9b0316cc42c8001046935be2d694689acf5ebc972490f8b4605844874d6186ba0d648b34d5da0a20d6c8184d4d813201140004d11a4a634061c7822099f301b49634cf78ca218f42ff410ba1e23e8c0858ea299df165c2df4ccd89621462662c0dd08aa1264a3f4cb98b624e72425d4550ac6212a658c09b08b100060009254993f00049554c9d80025d1a64bc0012eed31c6000974c98bf00049704c5b80025582629c0011c5531360009722987b00047d94c39800258e2619c0012735308e00096c6983b00047df42b380020aca60dc001254930660009262981b000466249bb800230e24d7c001192d269600094f6933b00046b34997800255b24c8c001256125d600092b2929700049af4941800253820b1c00102c5248600093068bff00042ff40278002009a47fd2c50bda116247cd2cd00164e9a467c1272a011d4645d87511d2922ee2218437218d22662cd8dd2907b12c4351c5a12f591a66021840880ab015445d883c8663568c42f40559a4e34fc02a86f11a7e22ec34c86e50afa162c351861109f622646d48db9066230746ce84d708862f2a44cc003113230841418c148d47000c351824311f2233c44c8c1491f3090caea46a380021c1438386a29133000c142828f1a991a660018397074a141202acd27117634fc0018397074a0154282c6e5069d015669f88bb1a4e015437893a900020e5c382869900061c1c1d4857d0d0a))) (q (ReplayFast.packedGroup 6 0x91412088811ad6192464e83bf12a6345c16a867b1a5935ae120824504da21f4477891d04860904a5688710eea248a440cd490022090400f8881041625344608d610ee221ac61a865b01960b626b0c5a9048a09046188d47014649cc4b848819a92090c1228019048222043248c9d077e254c68b82d52612253433d96be91033524460889511de0f1cbba8d5d0486004400c807b011222041378db50de63b32440c24304823adc7538685110135766ae80110032022466e4d5d8486004400c824104ee0a0c14780891d4d356633d8d3e84db0f1c1364d49881e24f2697c22b05da1c6a696c243213e0904845812304e63a92691c5f12bba27367d082eb1f1d22e64e688b8852b00440118294905b090c4168d2322d209d48ee4d2384de0a1c8cc4cdd84860904653cdb304de0a1475d402b8056103a14ac18d052932761e5802a99330ecc60f4c8b86e625c263bc24304823d4c7ac82711eb9318e18b893c939b065448b44c7898e50e24e1c4eb260126de33e830893633afc13a8f04930f1c84a3046b38d661abc2f04985848e09041e1834c9303150c646497d8362337429a497b8bf217cc2f585fd0b5632743f84977848a091c6968d2f075925aea6a8d2288a301f42284587848e09049b7457f8afe161a377c34f0022008c12382410ac61bbc63b495586aa1bbc1a649398486090470f92f30de642d249ad5fd22250b164e18f4f058a3d0c1608f46925f0c74b4d4923845658d438d491983221462097c493025d24462d885570ba521f61218245079e21f2485cfd120da0cd481349018a9633ba207d4ef081d23d647a89011aba410a480c3651ac2456247ad1ad1ac24142453c243048244c4be791ae881f229c20783cb079a08b447a8939122224d44aa83b5063a07fc2cd872104ba1c3c485885f10da1ec4173871a91eb0ee411688a7081e0f2c47a895b12d60c7412583732512240247ac22d04ba23d44c387210622242e121872522d124062cd87212f4523d612182411931234633880e52a3522f612583112261229e47a872511a2103c39088a7292e0f2c1e68019004606c445c88b5832a407a453c8d10e4223d4392859b081e0f3400c8023114e1c6438d88bd292e06c41da8243063a22d48b4836520a522d60ff824304820bac173912520821eec0ca886b116a0b0438848bd91ea1c94468859b292e22f44bb88cb8a9e5eea453c8f50e4a21dc3bd88cb10ee1dec43881ff063a5b0445348f58e4a23442cd840f07960f3412182411222246448b83b90e420c7414f88f510be1c44338871b10e25b046b282c11b7923d643687b10e3636f41758d9291c70c74b6088d790e2520a468c22d081e0f2c1e68955125e25ac4c386b513ae1c9414f831d076a07fc3d887672d821e9c468890b19d6235c0ca837511b709741b348d18b52351ca4b88d69197525c11488bc914f08a4a4b88b480bf090c120805f1b5a352413a8d6a80bf090c120805f11963562207c40f114e231e0088019011d229e98f949307a6525a44dc2430482329a207c40f0e4a524c04983c1077a226c451c243048238b43a8489b9146525c47187090482226a451c6ab0022008c1209497030a228c49c87092665228e12087091fe60b047fe489ba16a0b04845489184860904bb6488184f63ac23a8c751191521f60778304905b090c1208d728daf090c120883b0d0a44d48b9826f234d1376767827322b1103e12180110032103c26e908d1c3e09cc1c0808f1d1d13761218011003209bc14182851d1a423c1c0808e881f090412192f30022006483a908320ee09e43428e8b292e023a1adc2430482426c858826f210d00ae1228247077e5dd401583ac852b103c416835b03f61bac14a435b89ba08b41ad88af12160a544c2854b0dd63f821adc24302c23f647ea8e6b06b63f840dc88d70a92231a1adc6d706b63faa416c40f0dda38e226ec243048223ac716822d130e0a5437581fb117a152c4bd440f881e090c1208c630482090c6a586f709ba421c26d907e89bb090c26e8751a13609cc75044dd8486090426d8d4b0dee42541398e98881f090c1208fd31faa09cc735422d8ea208b40088023081e13742d693a529e2062a26ec75111b608b42f58011004617f41208185105a1b0c26e88bd116a2734468482d8bd600442d5856328be16042e4c40b09f913760118011030a17ac2fe86c3136e17ac00880190102023c20684dc881f236c3a8822d0bd6004400c80230bfa17241e08185081e158c361808b136e103426e882d00fa2202416c011003e03240118185117a21f44578e1d2d062342207c023045a00443a885c90782061446d87270bf217ac2fe88910b66381ca2f85d7081e19a441688bd115e23440b088a2905b20b44c0890102ae228a448c023003208b40d8875111b6004400f85c907820324044889b112203dc083489b8ea21c9c0498243048216c4a3485790a661b8497945c98ea21c9c46d822d0bd6004400c80230bfa519c04585c90ac61574361818b081a26dc0db84dd1c5245fca13889100fa229c45e45c98bd6004400c801f19ba03e4066840b19e2509c2e48977113626c447a892312df0ed4ac348db8ea21c9c11682430022008c12083bf11b616b4920818b0ac6176cbba868725e5236e3a888db1299229e39382430022006412088af12de0c741b896a70112) (q (ReplayFast.packedGroup 6 0x1bb43a8473d866a18363ad88c086b7070c0e58e788273004400c808f0dda0dfc4b8833506b500de1218011003209047fe9131105a229c19e86ed0dc21bdc44d91e123b20cd426d860d0d361adc42a873d011e4f5c0de9053027200da446c68705ad2216715888501ca2232467c5b3199e15943458094906f19dc34a47cf848a09049b5840e8f9705cc99447c78aa61bdc2ed430d861a1f1c8c982731e511f1e14682751d8d0a5614a89d68eb70dfc4b8474d8cc2264a3a5c0110032007c11686eb0dee31c2318d2910435182e49e88ef016a264a302cdf12b36449414091528aa71c844d445378b36524469244dd863a1d62233c49f21e5100612e8fb686a30df4116427d897a155c299423b848609046d98cdd09b907ae25e855926aa14c20f2c7d100961402085c0250de642d47528279213d020e2d789752bfd014e9aa9740809f1a54328869680771c8ca34402da16600b4881804f21aa00ec2228ea308564394033844100a643ea028c837046900ee0169103007638ec751403b805a440c01d9089050e42ca01dc05100764274032802d2206013c02090b3052207ac86190fb07ba4f5c31383510a0209f429a8bf680a70a1c0f580412111014611d803b805a440c13d90b2807307946d2402d805a427470e805321f61bdc0288ea300a643ec9f3901d01063fac09c804f21aa00e401d90c303821814700408380a23a8c02990fb27ce40740168db12139014e016909d00a23a8c9be90e50c623414193803b009e43540298063203a4e0c3e7875b26e236c47f5405380a23a8c6828041005a4274047837f1c7242ca01dc0511d46013c86a803b21f610a49be90e480770144751803b2112010402990e500ce18dcbce808e80a70144751803b2112010402790d5084e43c434088cf0f8d01460168dbc807738b4016c02d27aa3a8c85981091bde3e8a016c10b27aa3a8c02790d500763fac01c90b31bde3e8c028802d0f961d34041828f0886381a016c0531b7e4f54751803b1fd6013c86a8609005a43ec375910f1a0610b49f890e480a743c49ea840100a638fa200d0f11d4604548594053a7aa3a8c9cf901d00a6013c86a843f021600ec7f5803901061d2c94f8d030a6d042e9ea8ea300763fac0df939f203900ee31c803b2b5e3a8a01dc55321e2013c86a8075006210fc9cf901d00a600ec84493f526b20d2c861806b221e0714085860b01061d2c94f840108ca119c884802f1ea100ee2a990f1051200ec86147c79c523e8a2a9c55321f61bac887868722121bc471845538aa6141c9c2939f06a1154e7218e59009e43549cf901d1a421f1c96586f70dda43ec8878443038e135c2a94d21809e435437b86ed21f634848874e598c4e3a8a29bc6ed221d00ee02790d5087e00ec9cf901d0de61bdc88986ed21f616e488781c70a6d390e9ea8e3f9c7e3a8a6d8d3f51b6138fe861828f216538f602693a69c770a4c8594e1d9c3a4222718c709222538b670e909c809f013c859423ba6aa42720f5c2910475013e9689089009e0a1c881404fa166013c872937d1d464fc4716404f809e3e8c0f58e3121e107ae02781ea9c631a04714c4872219013e027806100d63a8c6ded09d04f242ca027ce292112013c6de90fb21664d6484e827704f238c271cc277218538c6751823b8476430a6ded0b31c5242246de8ea326b238b613c909c9b7b14ec027808f1a0a5404292837f26fa43946de910d0cfe1b0437e4e299c3a4d6484e4e079c0e430a70ec26f2165383e02193c29c0f1bdc87d4e018dd6443a6dfc687221136f623e848721e2049c7d14db186b2430a271c5a302c2138a6d6c5a508aa15d26cfc00b258d11ce33084729b271bf474487029a0308cc11885771a01360e1a393e09ae713d46df4d6d80824faa6b5cc912975333629e8ccc98e70ef46394d59840a49aa3e1c4370f85252621e89489a930dd4b4649118b56244265cc557197134fe2da8db08fe316ac3f848dd87362372682c6132cc530560018c14992f0eecb3d4c1b8766499a131d02d04c5144e0ff8512939b5cd4bc849ad878a325a4bbc3992f0125961ba964692b70eeca9742d180060b4248bc3b91b0523ee40f975c8683000c1a048eb86fe527246ec3a9183522beac487d11359220639496be8e1b1ca4b4545f19a921c3444083bf2eea091412082d5115e0314a7785f08cf70ed438845f18cb6090c2f8895b12ca0ed42d2871110be49344368725213e5afc48b9687247d17c61218977079a5acc46e867b0be2273246ed09f05d23e92457c8af069f0efca53837d069d22be1228241077e0b5405197750cb61ecc47583b511f61694388885f249a529c39288af2d1608a446e48819a9234141209775078e23bc1229245132616a411689a9295a20944404d2d87e62072682c65b0e1a352469680a30f6623bc0628d5892ef196c05392790486341469f82eb0cf625da6acc895062a257a696c65b1a92091412082d5078e0f0c4778971295a16a461a882510d21d146a388c11326356444a94e3135222064c684a10b811c366a488811a5a35ac1228241112a1c34bba9245078e23bca5685a9104a08b468e89a88e1b225412282410cb6264c2d28d5905aa028cb098e0f048e0904388870d076a1aac70089709ab316941d783c70e225a4c4774d2d9a92090c3248c9d1ab2345a440cd490486) (ReplayFast.packedGroup 6 0x32623a8c5a50e4231023a6c3e707d21ed23a5cd2510d21ffc480473d88aa08ac3ba87790fbe1d543a18471023210b424546ef8a0a4ee405046d782ca1412368c49f1b211a9691488248cff32cc2a589c68cd31664620464988064f5a314ce15179d183e02596648c1b0f1c110460b863a54122ffc0ef061117f62b484a88bf317e42fe8a6f02c22af22fec15702be2c422fccafb155205645e545f3825200f4030930d005618a2041c1232b99004600880828be300446a645eb802237522e9c01119ed171e0088dda8b7300446c04553802236e2282c0110b8d00060088000881f004464f43c9802259fa1adc01113590d460088c5e869f004461e434d802230e214ac01118650a0e0088c22848f004460e424580223062121c0111819090600889a4847700444ce422f8022265a116c0111321061e0088974819300444a0402b802226ba013c0110bfd007e008802680331154a744011830e004400c8e210e4a182a008c2430482061c41d80190022007c064840e803f00ac008801f048609040c3883b003209144b894e313522634342868b05ae24f4125849b20f900ae00882430482061c41d8019048e1412008c38f072e00ac11782430482061c41d80190bd6004437886db0dca56241a98999045a22443a884d7081a18ca116c38f072e00ac1218241030e20ec00c824503ba19fc47a8307045908be1c783970056090c12081871076006438f8245045e322c1e482b70cfe17c4183915904ba257a117c38f072e00ac122801f048209b449e81870032322c3a686d6803f09040c3801f045e225411d83c7078a0a0a11dc01f030e0044123823b0f9609040c3822f112a08ec141c93d18c625c41258c8b224d08ee1218241030e20ec0648018845f090c12081871076006420783bf01931a14bba401f830e007c00c871f056e17c449c401f8022007c207893d019222544778317015a31da116c95f00321c7c18885f0830f006412182410de64bca044c21b043a0e3c01bc5770469008e33885fa803300dca4b80110032023c011405f9fde0a1c7fb4023806e1f3c2fc85f30bd600442fe818700464c34b5f8e230d49008e0c38037081e0efcbba8d430112017c3e7824300220914011824104da0494117834f1a72061445186ab06b61bdc9ca911b0a0216e414a4187806e090c120818725e6103c1df97750d0e04ca0c3c05f006e103c4a696bf081e0904121813912a60efcbba818704f209bc74541878032008c0d88243030e36d414286791cee3b2417688b8830f090c1209074811300dc1a880888273222c13c82851f4d0226049803680bf00dc0498037070200dc20787cf0bf217cc121801904820224754805f0c52327441b4089806e103c1df97750bf217cc2f582430bfa090433c8649118e216c01583cd01121a944428848811300dc12188c710b600ac1e6840f077e5dd433c86490d0e006400f8d8e806f04e41218241011200dc0c388c1069a263411d808104ee0a0c7534187806e022409c94e3048a090444a8c631aba08b4a9d83c32ef104e604485530486090441d898d1d1224d2044c037027202244d485530b3617c418b889510fa247441685f1131a0dc4be58243002209040c381bd0c1a092c8ab912506ca09e481793d71d6d061e46588c0811300dc09c822d06fe0c9c3068089030e174c47740898486004400c824710fa022444a8c6300f635644378c148ba708b42f98019004617f4120891d0362065411497b70eea05340ac87691332358461886c124a224f415f89a10da244da0c3c037030e17c441683170dee535444a4187845a0c9c306837f027200dc2fc85eb048a00640118241030e0f3c48e81b1032a174c13686690eb5174e121801100320904044889500f639dc1378e74830f16b411685f30022091400c801f189a38242c2805f0dee1a042e94139806e257c18a8311112a17c409c94e30aa504e601b83110be2154c1228315112a0904188893d04da08b425583c30dde176a01bc1871c3e00dc1bf8139045a154a0c3ce1f006e090c00c8241030e4dd475441879c3e183c0c3801900461b8437b897c8c1f268470f81870e9608b4307873c8eb712ac3e386968e7b17cc00c92ad123a068439e90448e97387c01b8243003209049ba855306791cf64c684131341161e2558132869b004400c808f29c602320c3c34d114e154c01b834d0486090441d8011004616cc2c39455030e1d2c609460b86ee23022c3c34d045a090c120883b048a15a4a9d85db0c161a1c922434d806e090c120834d0272154c116837f0b0e304c37b88c71d51161e116834306fe1bbc4b5434d8046006401b81df0022214c1c183490272154c2ae8c1312f6061a09cc243003209049ba833c806f00dc2a981390486091400c8023048208b41a6837f036206dc2ae8c130c16161c1e186ed05aa3aa4a6a95cc8c1717e42f58011003e19a4068860b127a1d347b1434d845a091c120834d130a0f14008801f01a2182c63b41398482090c09c92f286b7090c12092f28273090c09c86f70dbe23d209cc24304820d6c7fd912922be09cc1388ed70272468a1adcfd704820d6c810873d0dc20904121911506ca44ba39ec241224e1d6c1a9912d066625c21adc35b0eb609041a9873d066a25c23adc2430daa23d239ec24322ca09c48d5435b8486090409c835b0e7a)))) (q (q (ReplayFast.packedGroup 6 0xf941f3849f01be16f43f4848a8faf0f8c1f483e7111d1f4e0b084e08bb31f5c3e985d903fa168c42d88090a7e2122404c74d100a2024492917f0322224242dc7d30fae17642d181fd0e9a258a2ecc8b30fa61f5c2ec89b311fa14fc2d688f48bb322cc3e988090fae0f8c1f488b903fe17643ee87e110061fec42d85ad11024e94492814d0a7e138242dc8090fae0fa41f288f711be14fc48c917e8bb3216c2ec880907c60f9c23784710cc2028ca1388e52d16237a45cc8b310b6176440483e307ce221c3ee846f08e2196c33080a3284e23941df888ba7925a223e9c7d70fa6222c48385a10fa62024440892d03fe509c05185d907c60fa41f387f30fc611c44e4488b90b6176440487d70fa60f941f381fd0b461d343f5848b09120354335867112d20f2c95a946690b71c9c40445d98fae1684404872709261f4c2ec89bd10b61f4c4de85db0a7616b447788f68bb3124c45c85d90b66216c44548f590121f5c1f183e907ca23d242dc5d90b66176c29d88090fae0f8c1f483e52f7223bc42d88f5a74a053427087f710062fda42dc8df116207fc42d48ef83fa2122445c49310121f4c496888b11e922e624985db0a7616b4477849310121f5c3e983e307d20f9c3fa87fb09c222e40c8917f1206241c46f97b9032e22c2481c7d707d20f8c1f387f50ff613840ac890310931b2c424490390121f4c47ad7b911a922e640487d70fa622e448397b902b22352477c1fd092a23f2404c7d70fa60fa41f283e7131e268c29f88f5123e16cc3658517100a1d0443987190e3e202424988a30bb223c42ca88ee90131f4c4d188f5123e1f5c4c7853f07d20f9436585170e8221ccb1288090e860f9c245867101aa37ec4b048f583fe1f4c4d187d7131e14fc44d88b38b421f5a454c19101aa305a44dc1a11171221e1f483e70f7121be2d084e090b7065c45c484987d20f944b847d78fae21244cd88f10fa6268c2b1898f07ce216c48f81ff29aa225c06e94e910de1faa42dc5631b2d21263eb8727109216cc44094551205212645487d707d20f9442489251256237c40f8ceb123622cc2a3819b196a4a6428c48498e4e2124bdc849310b616b4675950d110e26e242dc4930fae0f941f3885b0916037460a485b83fe1fac42d874c9093226c45488f5032e1c9c2ed853b0ac6212440687410d961ebc439871d196a19c44c1887b12cd23d6393911f11a5226e249889b095607fc454889d10fe151c0cb88a10b4a22e2454c7270fae1f4c48389d31102158c49685db0926226ca5188a88faf1f5ca52895e910f0f2c4a047d792be07f43e987d713a626e446988f5127a24ac8bf81910b5222e23ebc7270ac651542d994a30b5207f43e983e307d20f941f38c0d125a2494459888700fa151c3da87d7093a113a606c7d307d20f9c3da87751b4622a463d887e92bf07f43e983e907ca0f9c4c7899b134626542d387b5100a257c48f89cb1186151c5fbc6cb0a2d272e2d589c78e4617f24afc1fd0fa6268c1f383e9132a169c2ba87710f6a1dd463d88c3209e257a4b1c7751b29257ea7188969117065444547d38aba1f4a447c59f08e2002427048898e36120411547d38fa626543e985b12a6e16944c785ad11e2535444b84a317ed1f4e2d887d30e4e2ec23e9c3e30fa6222439390fd21ae513496a8409220a010c2268ea4911322243e989c707ce23dc4278943133a0efc394889d28ce272c4b1488989264c6a3e9c5b10e3e2ec441b895f0fa61c7c4e383e907ce216ca688883110e07f43dc8767111e335ca5888888fa71c7c66f944d0bb6216c60687d3182b12ac4414c0d895621fa3e9c3e307d212ac44e88a5196605642a687d292bf1c7c4e383e307ce303466f944d10b608fc08083e307ca23dc48188b100fa15344af4c0d90b62fdc44d88de97ef0f8c1f3823e938f16c44e3871f0bae16b447e81fd289a27142ca83e907ce528c450874d0aea1dd43b88da3196626824e3c727138d275e0e18de2938f0f8c87e90d7289a101c96f89c50c363fb426d9110935f271467588cc935b0f8c1f385a529b254224d4c5ad2a6d26960518470934324a466f88cc933b1c9ca5148b987d20f9445c427d8b6209f24ccc5630129265e02a85929327107c96385e30016102a4c8c40b0fe1263603892c491eb23d42a6854713a523d6469853f11a9223e47a888e91830fa41f388c08b8f0f1c92180bf2482031c2e349858812101c00593dc92fb0f8c1f48d250d6a4bea4afce992196257c86d497ba67a14c436783569137037444d4975892a43624b8c74d280125ae9f184e092bf010c4a6c067011525061f3896701ca5204a3489d2927b212449cc3df18f524d61f483e728da518248ecd9f081123d6072889a91df07f43da48cb8b5a0f1c92185f12481231e365802c918351b4a4148b98e9a201428c48a78e525a22451c5b30b5a176244dc3e507ce4afc1154895a7ee11c243ec1ff07d20f9c2a08e0310f922461f483e50d96147a445c1ff07d20f9c2ba877d247d221606e947e90fb2014424486f932a16943a6485b8b52169447e4855a8d61fd2424c3e907ca065c28c48378926176a2b6c5b5295d13a603d837903b51396272856d09d120b63688a9a8f9f1f3c90a842d245d1f3e222843923f91f2e61a87110b4a280a3e3d24d10da34ba2b7c6d10ade272a3adc669253a) (q (ReplayFast.packedGroup 6 0x1c842cd88b3125a31444d146a387c60fa42cb87c919dd0dee2b880090bb227741bd87d70d4624c4a53876311b1212639292a68ec707fc2ec83e907ce08a41ba87751312380cb0489d88d470dc46f4437b8bb226ac2ec8763126207fc35188d919d621541bd856121791a8e2ec8763126207fc1f183e907ce224445089d910de057c4c48117115658ac4e786a3014603143dc89570fba2122450d311112317643b18931029a21bc4ec8181229a2622437c1ff07d20f9c2d093e310dd1d8e2ec85b5112205344d58cdf079a154c46c823513b20644437876303a921be1f183e910dd22462ec89ab111f16d41f183e5107e0f34b158099046a103c02490cb0a56431a445c5f104691d363a687eb0921220e0d4856102e6367243ec5b50aa51fa626281ad02d64d3a2b8c5d9121a1c842ec890d0b3617644868009120e0fa41f385710fd2224446f47e9910623c41f283e70b6a0f3492981b301aa1384474457191e217644868009120e0f8c1f483e507ce4f042df81ff1052237c3ed8cdf11625c3c47b44e18ce2520c3f68490806f0f941f3848a8013223c00485d90e422432004c0090ae2138401b87e9112e23f41f183e7132a129439085bb08f2209449f87df078e54c423847e9806e1f5e2ec89aa806f138447e85d907c60f9cb1580a3006e22ac4e787d7093211c23ebc5d919d627641f183e90fba1f8443687fb09be1aac35a89891a9e1c7ca30403789c258ac0518ceb11fa0f8c1f387d7006e228424b84710fbe4e3a01bc8fd0fd2127c1f483e7006e244c4944037a74a15dc1f283e7006e0f3445492528fd358ac05183e307d20f941f384a508e21f743f087df10061ee43fd8825199a07fc26f85bb03221aac35a871f006e353c48d47d781460f8c1f483e507ce22944e284a508e21f7440187b90a3207fc0c8887c89c323f41f183e907ce05340b8817502e6138444587e9014608643eb88b9138a129423887dd0fbe1ee441281ff0b7613d449548b992061f5e2ec89d9139e12643eb44e18bb226ac0ba8173132a053447e899b07c60fa427087f9104a1c844be85bb094a224a3f4c17302ea05342ec888b0fd2273c4e2897f11de239438f81ff2d7e24a2445c17302ea176445588a511261c8447747e9878205cc0ba814d11fa17641f183e90fd227644c484e111de1ad43fd871f10ca33fcb5d89570cb6222a3f4d2970aee05d447e83e907ce129445c87e9122707fc67647e98fd224aa45cc3cd046a077ca064571801215c467592b7043e55141c8838f018202ec44d88b911fb17642cd85a5139d22e605185d907c60fa41f38967139e24c44ab81ff0cc21ee43ee8476913753b448c87fd852a08c22b8c009113615c2351c5d911fa27642cf89ce8ae31a8c2ca85710b36499442a46a392c605940b8814d07c60fa41f388b909c21fdc3fe88030fc61a8c05180c5127a24a44248912927b031405d80a312320a549d1893c8d4705cc0b281710bb21a8c498898912d623bc0ef871f1c4a26aa351c17302ca05c40a683e5199a06444b587210d4525ae48c8d009173176445c89d892c717644b189d9125625acb15899a92d7030405d894112cd258e2ec8963139e24c44b580c1017625044d5496b8bb20f8c1f49523043626241e386b512ae25a626f92f919fd258e4b183e907ca259ca918969100a14640c88089123d25a61f183e90ff2137c35a897292cf028c06289671329223e365888e92cf24fc4afc3e307ce257a4b1c3e307ce58ac05180c1017603144a089131252257e33084770fc6219c6134941852a00da44dc89b001123f62cb85991389226e0ff88fd24ca165444d493d87c60f9c49f8849132923f6a5388fc90ab17644ec88551311246607580e7003d1a8e1f4892b0d46246a47ec1ff11f9240e2cd83e31206215435a8d0f01fa34c2481c3e307d225cc9d2814d09c2127cbde48fd933621544b948f5879e091c11848ef8b4225f242ac3e307d20f9c2d086b510a923961f183e907ce165c4b540098012176446c88b98d961c8444748b387d20f9c448c1ff278100260cd8008911f0fa41f285170e8254e243ec0371255216e1f183e70b3212942df8ce508e113d638f96be801313d439080089093198423b44f580120f941f485190e82209c2cd85be801300242ec890d09ea27620c3c18726d113d62ec84f5127a24c2404c6cb033622441ba831d29b513d62ec85af07c60f9c4e785a5101222ac27a849913564a5c05184710fba221c2568ddc901316942ec970712ae19844d585af07c60fa41f283e7252e4e941e680a3017611dc0c387dd01d6200c48c823089eb17644e785a50b5e0f8c1f3849913564a5c9d280a309ea11c43ee8d1f110d154e1e083cd0aa500262ec887d10b62434498888f0012202445540098bb2273c2d080090aee15f4424898913aa25f4330871f12ae5a2c4d54849899214941f183e9078a5cb498988490fee13840a6835504360e641d080bb2bce3132424c507109100262d085d907c60fa41f38cf512ae19844ea8989078a35d4110814d0146138400484769013168426485070bb20f8c1f48809022e221c4c487f702be1382447c507099217641f1856b2195216e42d84c90a0e202242dc59707d20f9c39093c09093221c404c5d90ad6347a01bc3cd006e4e923f4c59707c60fa4b15814d0e4213849c385ba8b7b) (ReplayFast.packedGroup 6 0x7fc07292e5053e54ac33887790ef60e341b0879505f5222624b888788aa4b940728671291521fe5318721036d13d636283e5ad8608a20dbc4f514320f9453181b7140e220452647b78b5a271a0dbca4d07ca298c3db81b690df1c9ca5847b789ea1c3450c41b79452213c52d4147828e06da1f2ca4d0b36296c668882310da520c1f28a368ec7166c3db43e59b0a0f920dbc06f036d0f961f2876290135a2c50c47638ec628dc526887b1486525c503859b13e655bc3b488252eca16fa3b1c59b0ce21d8c96d47b7aa124a6c66847638936295227ac4f5002628da1f3c1ff07cd13d627a87631b0a29320f2c251287607923b1ca4d140e0f2c1dd9661145258842d4876710be346461a474d8b3233422ecc7290a5113d652683e98e4a42d21f3d24d10da58743d843e58e4a29321f1c5052de1090e06a956284331d9c411885f186256842e040378e4a5a2a004c3e307ca06f401b8219001216741f483e72ad620942e081fd0f6e21a4121877110e213d410995a10bb22684a3089c88bb300240fe83e707d200dc2ce821909ea0f8c1f2838104861dc4108814d2ad64f0429d877519f513d61dd800887cb00241dd8009006e1674121877104260f9410c83e907ce55ac41285c103fa1edc43495a111990f961f483e7006e0024ab5887104321c64362859d03fa1edc43494f307c9103e4128cd087cb00dc004859d07d20f9c10c81fd2782153c12187711a8e0f8c29d87250dfa0df44bc43e387c600dc10c80090b3a0fa41f3956b104a17043ba88711112247a1f1c037043200242ce83e907ce55ac41285c107c6347424d889c87c700dc10c80090b3a07f4460893512c206cc4d14243801200dc2ce81fd07d20f9c2ba42198e4200da0c0c6cf0d9a009a01bc5d9135617640c085d9043227742ec800903fa0fa41f385a90aea1df463d8931079a00242d485d910de00240fe83bd006e0f6a10cc5d9048600240fe83e907ce16a42ba82190efa08a449842438bb2002445585a90bb20f9c1f4800903fa1ee43b38117131232644e742198bb200240fe83e507ce20fc0d980d512da19c43a64181a94e236201bc71f1269002601b85d900121c944d540098bb200dc00488d90bb200dca4b89aa801300dc2ec8009126206044ec8219131251bc4d542198b420f8c1f4815f0d6a139c3fb81ff110d00262ec8037135600dc2ec890d001206044ec83cd2c564a5c2bb9253046a050427a814d0b42176401b890d0ec626240be82428013176401b818113b22434004840f029a08644d583cd0b4220244ee854111b24994a8689890e3e1d8a404c3cd0b6a222c41f440f8bb200dc4e780370bb2028c0c089d91012255c4d585d9006e243405f80c70012103c4a089dd0a822362404c5a10bb20f8c1f3866108ee1f8c433950919fe1c7c35a898918e626aa0c0c5d9006e24342d78181274a26aa270c3c7018a088a0c0c5d9006e0604498890d02ea23641f283e7032a138438f89ab0a5225b40728671044e4af424844e18bb200dc0c0893103fe24344d588fd0e4a2304294896c8303176401b890d10fe06044c4817511b2002429d821710122772121c5d907ca0f9c06a824709c225b210bc21702fe0dec2f8824300da15b243fc5d9006e24342d79297135521be404898881f316d41178238806f166c07c88f1006e1c7ca4b886e806f03e401b849b11ed00de07c887d120e170441192a3006e0354436886f01f20fa41f394830f7223a40ff956711bd21f63e085c090df03e445880090a9e23da42dc21f071e557a42ac77504511d8e1f183e90d6a349419ad2f909cd03e600480f9066a151429e8763135e26523b1c59b066a1d8c2a18855256e5514051895f1285215619a85430a7a26e23e4c21f2a8a0e441c780c10176226a3b1c5450a86232219ac33511aa1d8c4e987c913911d8e2a489bc866b153c4de40f9866a1c842cd83e907ce03e4675821f29860e3c1d786ab2abe1c3c42f87b903fe247a07cc3350e42002429d876310aa06a4aaf956301120e3c1e7888310b601b407c8099044215e499e86c50e3221c443b924f0ffe34946c6889290b71c841f483e507ce14d4362871910e2345470148558a9214ec42a92650aee15e449287210b360fa41f381ff0f6a21c43ba8cda90ab21540ff892490ab1c842cd83e907ce1ee442f8d2512f11f5e0b9916b2a4614140d5808503e50226044956302e2059448c4763866a1c842cd83e907ce26e44cd8cdf125607fc3dc85719046126c2e0433580120cd42a785710a96153c4dc45718e42166c1f483e70ae207fc3dc87b5104621c43ba85bd911217022b8c98f10fa24921bdc5b5097a16bc101823324a63444117839f27010cd639088cd0b7a0cd445b866113590cd6004833510fe5c1c469854911910cd6390859b07d20f9c24f85c110461ee469d8725118500260048571066a0dea351c3c7295102260d4955f2ac602241cc838f01d64904b8985048b7b126c46443358ec6166c39083e307d20f9c45985bd278216fc1c38825249e1c3c6878d1f11f64b4467e93fd111e32ac19a891a8b7b1c842de88ef0992166c1f483e727821a8c0a68973078a0f8c687861f043516f64cd859b0e420fa41f393c1070e22644ca865b0b36198449f83c70b7a5c1c44b45bd90b6028c93b85bd12c11f262cd92b72a8a028c4af89508ec7))) (q (ReplayFast.packedGroup 6 0x368c3ae48b18d2a192c704475da09e1db43f1875d1b562cba3aec87b1692413c3b687e3015e1ca42d483bf0eba0aac1b8831d2c9e0924a5f82d680b306dc2d488d5176e234c5b080db04561dd43b48d471966378c4608bd317fa05341df88b106fa0162469c729036e0f34464968911a523560db904f015e1d9c92688c90452413c3b392a32d7a2cf2464c7290b660f34639968928aa033c0c488c91e7d234e0568b909193055c0ac8bd69187035c46488c2919b168435a96ba919306dc58c849908aa232456c80dd1b461de43bb87430f525af42468af50e2a21ecad38b009193115424c87290b660f34b448ae91c2e02c457a914f28ce0ef458086b528aa2c72461c0d70e5206dc58c88c315b203741b4849908aa50cc57a947915d20f2c33583bf0eba0aacada85dd1a6601ac94580f724ee0b54006866705a2095a461c729079a5a24a198ae8914304fc06b8be7036e2c2c8278767249a22846d18b529143413c3b687e30eaa1dc405785a903fa22845d588c31b562e12461c3cf0556126422a8dad08e212bc5f083f300fa0fd408c8beb01aa16ac2b18305061613ec31f8673069922e6189829f122d228606f904f015e12643b68755114204623a9c1950d4b0564bdb42978ea630c209fc0d7036e04fc14b942728c6028c0a685d901f61a9406e81b50f2706547c246a596c22cf42d2849908aa0da4b5e87eb0f3e1f7c42b947508ea0dc45a4870b2ce119ee115941f02310a5e0db813f16a6035c5f385a50d4a0a5c38f867b01ba126422a8da30eea1de43ef87432d1e122c33587150d2a1a4c5f0865b012201f42378f1908521b7c788467b97ce16b42498be101ba1cf405180b10c1a2e1214bcb5317ce06dc14b8499036e1c8c5f0809100fa3c6a14bcbe70b4a124c5f080dd2866368c14b873d170a1dd405183c7249e49dc6d7865b0cf62f12352cbe7036e04fc5a98bab01b64b943bc874310665a3a14bcbe117ce2fac2a683f5052e0fa630f92df10990a5e86b85d1219504fe06b85ad036e16cc440813f079e206c6fd823501e2232c1ad8b85178a0a5c38f88a3092651545f38beb0162115435a914e852f220445b413f81ae22042d985ad036e2eac09f871f1146124c5f08be708aa169470b8b850c1a028cb5e87eb0fbe515423883f517d504fe440836917cd035e14b80d717dd04362d48d4681af0a5c55b83e9052e035c08640d980121a6c35888190e6e12d409f40d7836e1dfc45c8b850e4236344148755104a493c3cf8823254621b415583c7079e127c4cf859b040a2f9c22a86a5178a0ed4388870f0cb6197432f927705ae345c0518249075a0c6c31780090d5e0ed440c800900f60de408c833701ae03640ad81510e6d18be33787170c5e1222352c2ab078e0f3c1028d711ba21e4c11d830b1c2203cc07886a5291d22e639088b7a8662f9a45ac54f2ef91dfe3bf81b6914301f45f046a58afa0d6a1f4c297156e0a5c0db86a516161dfc39083e91b1a55bc45088248eff1c842cd86d117550fa62cd8769104a0fa42df46a58e422c2caad8b84852f1a9414b810d0efe3144590477f959606dc2d4811717b6351c3b687e30e4a1dfc1df82ab0eba0dc418e964f04920b5c16a865b0146369c600477f836e2b2c08b8bdb18fe2e6214bc10d0d4a2ef445a8acb079a06dc14b968918021c7c1b4d6bd0fda520a14bcb9907722e6414f83130782277c3928bdb2dee38941b8807b04960c7412e82970efe1ec41b48d64916b06dc5658b21022e2f6c2d48d470ed61e843b2876d0f061d9c3d2815707761c94049837100f60c54274825d063a52ac14d853b06761b1432396c88d4b22d408681b7117222dc390955b1b1a1a9454a48b9916a043462888b89183362c8278b90917306dc24f872110f6166c2e088250ed222e4aac956f24522dea45cc7210b361704412924f10f62c041da87110cb622e45749433163122e643d8725077e59ac6bb868e916b04340db88b511662a8a45bcc5114e922d60db89df0e4a314439088b5094e2ecc0db809100f60c5476f48b58e42166c2e088250ed222cc57a956f174122ce390889a91631c94396489b893e15ba086c10d11362fba450d53d17892276af88822913706dc0868b5311271c84010c49f0b3600821f4c54f17c104360db810d07d2224c6c28b2091272da4565811717b6055c93097b687d306dc5de8b69022e2f6c4498dc8821b22840db889b113a04346c28a74821b1c842cd9661152a362c08683e891571c94a5848a1836e228444d48a9aca62092450c725296214a4450489b913606da450ca8715b22cbc390955d0a9e2d6a44dc89b11422a8c452c7210025228644d889d8e421c940da88b491372cf43908725062a42d244bc0db00f60c5463e48938eee1ea4565926111230dd418e88da911754a4132806f274521fe1e78dfb046a068c12348098e4651522fdd43d1aa10e363388497290d0b8e3ba87770eb21ea417141b790fe06dc38f8a4d071a28a41df94a513e617ec503888b1bc61d9c92682291011222e0a6815702b2290c52f837d188917ee4f9887f1102176450c81b501f628dc0ca80e51f090e36526887f071a281c4458a190bf628dc43d94a5148624144f9488f832a5eda445c87f036e1c7c2d9945518e6296c52f951f148517ee33883110bf50e361dc8a4d10fe22042ec8a19146e) (q (ReplayFast.packedGroup 6 0x55c5e048b595f229b41ba88b4935f2f943a88b08935b5a5c5df49ab97ba1d4458249a3a1b243ac21584392192010c74b49a183123f84874899b894e17e24cac22d09fd263e4c789950856323a4cad0dd088a3a524c7d0c7219a10e4749439d873a28144f881571481088e1e38245124205c411149899dca45b413c91a0930703941c246558caa027c22c496d92420b6a397c72f0a9e506a010c9830042166c2db8a47147629241da84a10b822094927896d0e1e156435594c313d6153c25690e8930758244af80211496291c52483f5094216dc25690c88b7b217c434924d10da1ffc2de497f942e3494507497d949228bc4bcc4971b2125ce24b89ee92e312042e0496d9496349451d496392c635524b3c57927bd258ea6394c292c3374c2e1495f9aae27324abd551129233cc8f84951924202824a1c4c30a651f3e3e78d2a9283129cb9f493f8af6028249ed35528264a1a267c89b099d24ae26186a8925300742629438924b02fc486c1ab1249091605f824491e3031c93b404b8b3237da010c0210095133e2cd8b9b175224a45d3421797ca34945e0404b899e012c5a785991882209492787df042e12f42d7881f0ab218345a080a3076a1c3c3558d2d09f5085e5a8892b16822d3c53f88fb169a01f41fa80911d25012e48683c7042e031caf2821b009600144784217921a085a498c08b27d201841194217925e085c2cd88f112621b445d4493192621b445d349358736579c4904931893e16dc47d84ad21920fd43688ba4925f16d41e79253046a06b4123490d8b36085c4978825249e0f1c1da87110cb62434063821b00960b62497c6690b7e2f942a58ab2921b127c1da85b50b8220949278d250e22196c96d86d10cd62ea41e782ab24ee08d40d689ba899f133c4868b41078e087c495492d98921702495c59b16a22d3c494cd2525363102267c051099d24960d2801e923f03941c6491b834a05940fa490dabca243248bc9210759244e24b8536921b05cc8b59523017e007c0d589078ac2367210bc3c70b5e156430682172481240e05f80a10af6183247ec375125d23de1b48ab2899f216c40b95630ac2557c1cd83c7099e1b74ac596dd02ca007c04c828305b5133e40b85612ac606a42da84cf2b1607e4b6e8165003e02643068579278614c242dc561102e558c0d495f51a7e4cf40368579003e0264306461580da007a267c37111061584aaf839b10b60f1c47884cf0db258b499e861509861b0a267c59b11ee0c7426748f7974e23dc5f244cf894a0da45d484550d6a14dc6928e452996217c26787b891ef0c54b7048f197820da45cd48ef802e002c0c54147828e0c12474d35906110916063801e83ab057c0ea423f80f60de40ec4059805601640db8245047e529418b8b84847f091402c94a5048a23bc02c81b7047e2d4c4748b0b0776561c5f348e98e4615a495b92430bb62f9c47480a309262f8406e873c847f1c8c2b48051138e333c2ed8b0b0b2a2fac2498be117ce11541fa823e91df06dc01583151755198e30386628ea3413c94e875080a30f3c15583c7102e014447a8247052a49a4929405183460594028436d86da21ca45bc3b3042517f602181fa8be7383498443fd863a595a17cc25d05f100ae1228059294a016412285fd036e2f9c45b8b5311de1c7c4788be70ad216b4a9d85d7178a176c2c0849301ba11540158b850162453c35586b526762faa015cbe12a762f142d68be70ad2205c95b802b0c1a10245f586b507ea3eec8dd80690be633e40fc86ed07f923be45b8b5317ce23bc478c8a1161523be45b8b5317ce15a43918be101ba50cc5c28817256e00ac7e0840900c201b482f48b797ce16942b485b3079e494c06a8455093222dc38f8c13199e2c2c5f583bb015e2f841fa84710fce1d5c3b8811b28ae085403a8bc5029a5d3a45bcbe7116e2c2c39180af199e2f847b28beb07ea187c8de48b78b8e22dc5c248e98b4216945fe48e587ea11c22fec1b70bfa2c2c1dd8bab1066037c6338be68bfb091402c85ad036e1c8c2fe80fb11823e4246fc17903e9205e1e396f28cc7205c33148d9870237a246ad27f1a49091602c94a704891dfe1e0877e91a70efc3bfc381260904fe09f8736848b1dfc12280589193166c461c5c125365422122cbef036e2f9c1228b53094a166c39085c1104655e40db42458e4219a44128769249e413ca848b0b170a0f1c122821f178a34945f548158ed24922154c2a91029230606e80df16791dfe02c94a70efd2146add904e8eff1dfc5f748459b921de43a196bc8d6f181c35b88510e15206639d80088b8f16b42e34817908a2052359c07d2b31002600486b28e77002439d472b80121caa40ac00910291cde00488188bc300242f0470b8012205a09fc0090e6d035e6d195351b55016609f8059156e035c0db8ac30bb229d41dd83cb10f62ab43859587150d1c2e2d9945f114e1c2a09fc059156e035c0db8aa3027e29d456188a1150e0f344538e17152922861dd95868e172a54a8f8ac6827f2204a139463150e028c0a68ac30ce2036c2d296bd06d2126422a87eb0fde1d0c3cf87df0efa21d423a82270e3a53bc385870906ba49b45564059827e0164450475da9062dba02cc0d7036e230c2d4805910f61d744698bd316c2560c6a3475d81ae230c02c81b7209e02bc3b388c9249a) (ReplayFast.packedGroup 6 0x30d405980a90cba197c09f43fb804236442cc8013169d0fe61fd83f9027d1806300813e816f1d3c05b460795a2351c5a044bb9566232454744578b361704412876908ae2b844648b0688af19fc5d98be487df12ec52f437b87862052010c59b00420dec5d3402180420fbc390897f119228821f7c7210c0e166c3f4845707de061c87940218c0e1fa401097070b361c8422b46078b361fa41bd859b0a0e2e9c4ae8aef08aa07f43908cd10cfe208c412886d25461ee43b4924f0c5e378c3cc8c35029e1a74303865d09761cda5d9c3bb19ae44ac5c14ba182b22f0a3f4cab3153616641bdc6710e424b6a0c3c5b5097a0dec6b180eb024a061a1f7c71f0b6a080c25e85af0ab201542c9837b01ce03ac47f83ef00210dee2d785b506f603046884457845e115ca4188770ffe5e9c2dd445797522e6c2a58536845f16d43f48457018202ec48c822f0465115e2da87e913b225ac117891908ad297e32f8736946b227ca4142f185e20d9a4ecc3c502fa086a4e9cb6b01622e9a4bfc89b16d623245d3493f892e292222bd253073624fc68842b588ae0ad216fcfd7214642ac16f90a8911b1b7437a85348e5f1b7437a853284ff0084397827f29611f1e05389d9074d1cbe01094a70f8e15644bf827f111a2dbc390809101f6274c3978a5e92ff09fcb458020902b493c40a47c78f8e09fca4b80208f8f0084a77802104fe5a241e680930e4209fc446859b146a2e842df92d910462094335924f12fe1f1c8ec86f70b6e533a5d0c88d00265d4a07cd52901f128d64f38a350e9628b25c8c1891fd92dbe2ac9388967b42a484a82791d312056a5a881481f3377c07c4917864a245a590d2d119920b5a565c29304f24662531c267298a18e43474a5f9f8239a413c8fb694b719c46334a55ac2a4c324ecc65b18d1275684a8c0b215126ce1a082d493470e840a5892093430d2c16c482f8a4a44ea07cd59f01f1170e2e1882f023111462a78450811712f44d189a10115268e021803f09f926860318067295d25f64d189d8911b008413f94b1111a09fc0108d3d111a15842ac853b04fe00842db809306fa25f4a6294ce92fb02444ea872100f6573a446c02104fe024c010838106fa09fc1df85b7012226cc326864b0dc226841ed897d01f60e6cb32888d226526861df82050b6a0f344d08a4d948214ca4d9c38101220df452689b3097a12b436786950c7a5f6429a85b501ea44ca526c4ad14312716b3482da93132624baf828f1389290e87a909504f642a230ec7010c3a1c0a2c6c58d134129069f7852e946f0714735427f8e4a00820e6d0eb217609fc84941b9837239ac74881cd1d311a9e2c686a6831f1dd49268769249e208c0c745c98d7a1722514ce0d2b99286634a804f0ced281e25691329347170c411924d0452268c59d49f3a47a30ba4eec6e10d1d27564ea807f2bde27665508da1153127565548da11579274e8ec8f2704f246424e2c2771d81187630e818093570b6c30c82d48d4f162c35383ac8143007c12280a092070ab448149a396661d2c53d49a189861a9c157802692fb002c9a18e2680431c84010482d88aa166440e928308dd1f2e94496ba85ff0c740ab96b6820711342208ef080430bfc5248103004227fc1dd859b07863344411882510da1da4927948318621f2c9418a2e88cf12f42ac93bc85ff0bfc23346d1847623a2207c3bb0da10cce2bc85770d9e5f6437c841d25990bfe081833305fe0f0c010859b105a26844ff8a492ca6103a416c559055616d41e79253125e27149ae433385fe040c1998a4b004227fc2cd83c32ca620942df856f8a92291a199c49f02060bfc01085b700aa12b44d583330b86208c41287690ade43a42b086f513a6329485d456f895a35c4180823b05560f3ca47830b1c2224f49ae868513450bfe2b781031c160bfa368c871230621da17fc59b12fa008424f859b0b82208c41287690fbe1b4417f456f8ade166c4be456f93aa127c2cd85b70ab220b4256856f0a9e43a24eac9d50b3628bcbb4826885ff2ea457782ff174d2406480929d1965275624f85b702065e9c4af84ad0ade43a486486f121d611140488e9693a72d445688a7f1a362d3a4e7c0dd01be2cd2474c2ab27b64d743478e0d11d1273634a86930c9609024e2c3c31389272625e852f00e24d42233c5b7095a119a4e2ccc92799134e22a849709150bfe2ce81fd015e115417f84d31039040e01085b70206166c5238a3b13fe126c2e088250ed25964ab78a4b13d6156c3b4965914965eac0a6924f0766306c38786ab0a0212b4968907c937b126c52849bb8a0226e696882d88207008408189a18b36483c4d049af8aee325a4d0cad10ea22d3a4a0c59d0b2e2c2245ac42b21cd0cce2a489ae8207008419984bd0ab2040c45a8332820706a44bd933d0ada1b3ca2092c5002a002c2db84ad0196040a45ac02111690cce24f85b7095a0cca373c64b0d023822267c52505b10cce01084cf0ac206244a08fdf0dce1bd487790bb06662f0c57c8159154d133e26780212abe2682267c3cf099d2686bd389a092f706a42da897a8adf15bc5d249b38bde178c367899b8d861be24a0c18921e6266c7f648b5916a28ec52389eb149227fc2a784a11abd22d62cd8559128226ac2e08823104a209c43687690eca1c6436296d7032222d48278de31566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x445f2854b03aa035403d831712c107561e795f9032204ea008c5b5079e16bc2ac95ff1a7e27240bf8011048e55a20cec0210096004c0ce8021032a166c2728772833b06cc5a741998042066413f804b14922e04390955b160d06663908013009600840c9859b160e24045f2819909ca17020ccc559097a03bc1e795f90b6a208c436871b0cd6014c2ff41938b36012c0108b4f2f76153c5ee415d913a181a09dc07b06ee0762010c04b004204ec24d8aba804300846c280128043004c01081b30276012c24f89bc80431c84009813b10f60f2c025849b16ae126c58783bb2c421d9c010413b8e42004c1e58725254e004c43d804b0b3604ec5388aab03fa0ecc2e088250ed2493c45b97ab014630d43cc865b065a4a54b038a90827721ec392859b02ba06cc13f85c1104a1da4927813b25b619ac2cd85b707720e1a0aec5c110462094926876904522b546a38b448277231457240d98a5a14ac37c40b78cd619cc38e834d2d9d012e390804a80af0dd40ea404b809604ec5678057009604ec13f88c9151e31443a688250ed227948278a668097125c09d8057002602dc464827f18a228842cc85c110462094414882725461e9492787550fb61d9496d866b2f0e1b140ce8b8306ee24ec025807d16fd012e2a586c70d921b143fc85b5079e16640ec81db0322064c0cc8363187e057411c80a50e76035433680d907f21f54269804b00b9067662885b5079e12f42ac8ca10a5e5b5c4e48b7308aa10440c88375076a0c7424583670e1e035412d86ab061e0ac400840b7827609fc2cc80b71186004c09d887b0e4a09fc2cc85b70b8220943b4924f033a413c56f92db076a19ac1c3c7110cb612b4349419d93f2351c50f413b80ae16d405c8012816f16642838457099211543a688c91046209449d8ae110da4a8c3b4924f2ad64b6c1dd87190c5e378c388869f0cda04ec1f74057870e015c53f872100260e1c02b88ab14f21984a8488670fc61c942948a65016a354202bc721070e306402b827f159e12ea02bcc19070e125c00984bb0b32170496d97872e2e208c926923f00ae30cc10588250fbe0adc499865b00ae040445f819d016d30ce411924d247e209492787690c5629b445f819d027d0b2618b82c8983b12944644c19870e004c1e58725254e30643b183cb14ce0eecb10821898330f2c1558c18982f1db43f18daa964b0e740c48f3e870f1c841c343398762386c18e824b0d8a5b2419c4387870e166460a8b25182e1702592cc15183a0e1c13f8013104a20a4927875518662c94a848b26964b21ec39284a50b3235a459297870e960ed43628b2d0e1e12f42d785590d561be4aff84fb0c9a05fc2054c33904a493cbb14c2390da493491f89271245305e2528e18870f1c841c3482d8f7a1e8a136c2ab04d90e1e3a68c17182a308c0098825249e1664a848b27078e031493b865b0e224bdc1c383b5168258245a88497104a1f7c411859908aa3354416416d82fe05b4395c0e901da007a05bc59901c23544a6980350e5602da617c3f529a5308e3908c1d982e307460a8b27109e2b4260ec013182e166460a874d0c0f20943b48ad12a7a181a60bc0130796212460b43a785562c8c06283a698371a0c1844c19a582208c3a642198776166410c4c178e42004c60688ab182a1d8c5664c0d90f6213c6068c15164a25f4ab74c15913a1d32606c3bf2ca620943a64c0b826204cc01e80d085eb097417a4c0181aa0e325fec5490a6d17eea848661016a17ea5fbca6514fa547c542489f913e1c5a5d9d2a7073653bc591478f99ae02d49b2432b8772198466b80b50ece1db4ae887b10f1e0caa5b6c3112da51dbe0fe9553076e1dba59cc77525c9154e2a9869696470f04062826d2e0258aa567c4a512e5297e4438a7880271c840094a1d8622497a462cd4716ed042eb7b92f2804355bc5e44013943a042c0108013153e166c39288c516720f34b5f872d15e631fc5ce4a1d821600840098a9f16da166c392968b16722316bdd854f175d004e0108013079a1c9407c97be8027166c085801316ae2266338849b25b5042e24b810a8aa71e6c50c410b8042042c13f88c5143a19a4412924f104649345678553184e22622a9c3c1079a16d4af685532c2a4c7452f4a1d91922872567d4330ea22b7252fc9df046a4c8410d49b381625d224bed29d0e9923ce25787b88217008446285992f2a25f439288f30216257653d854f166d23ce39288f32d7e2572479c8f302170f342da883f2bce43cc049812704ca042a479c769159e29ec66b88f316460ef44bfc37d102925f62cc85c1104649343929787247e1b140c8897d0a7614d49aa8365213d25f6392822512bb43f42ac94ef12f9249e9aa97669243199c6e248f3959e357c59948c58b32364244cc8c504562c8a253c49f127d114625384508143248405043e3801e0f8a324c1e30c91212e24b949e85ff0ecc17f47e98b5a53fa3a7c53d19dd1cde13f80588107018404143a7a4fa0aac1e583a7077e26ca09bc53d026d1a760ee88f288d711ac493469b833632d233fc5ab109514e6390889880430084272c49709362f72178c1ff0452065418e83750eea1ddcab887590f520bc21fdc1572f6d008639080208097064426f84e5095e06fc29c8411089d00861fd8021174e2a6c0258b34827f1e6434d80a99862) (ReplayFast.packedGroup 6 0x104c22a88848f1f06d407d941b25de3e122a9c7290956528c42b86f70aa5008e1898023019e0c4c011958514e1008e4408023150512de1db829f096e0a7c4f083b711851cf65458a5f09322792268c49913c112de189878e875f0cac26888e505562acc2d284b713d61c8c1d78a7f0b66171c1e78a6d03fa02bc827845509321d9c3b687b910da4a8c3f184af1b4e196c39e866b250e0c2c6f7868e8e7b1224b12871d08220164362855d0a5d0ebe55984b713d61cf41d783c712211cf60ff8ab3096e27ac2d28455093203746d187750ef21ed43a184af09161044558873d003225e2488d58714d912de2559453297a29fc536872312c2244455389750cd608ec18084b7156d25d653f89cd15620c0424a8975156d24461b9831d11b65a9c55b8911156923ce0ff88f319cd25e6051805924ee16c42ae82830a5d13fe2d584fe896f12dc6ca4975904e06d40d0841320c123964728ab292c31934333869691cb0cac2688a9b0b4a25844f5872312ea29fc2d9845509325af43f587690fbe413c53685ad0c1a51540518ab111ca2ad24bac84513d52586255897514fe16cc4b04975953611543388d67092a2ac2487c6b5121d258639194551562240455a8495138122e63be8dac89a30cac45c8ab309a22a3c4f587231b561f743f3924d0ee2368c8278a7f14da0f3c2d985ad182651a440d82352fc2098c42649538d960162268cab328a612ac5478a7f03fe1694330872312a629b466b80b50eda1dc4ae887e309a1254e25585ad2a922ac44138ab7082625d2413c827083d0986a298a7903fe12c4130965892035cd496a869691b70c7467144d18d56115423b8dad07e6134455a85632f8523261e28d7502d6141411048b991722acc54d8a8f1c2e27aa45ccab306562a3c45c94d50aba12ac39188a30b66266455a8a6d156e12c40fe8cd70ee236b245cca9b151e16941dc8661053e29fc45c8a6d11870c443c748b98e4616b4a348ab71562115424a851286572ae419588ab15720cac01b8ac5154a2a2422a86711172359a195cab90656230c56248c5982e335a461ca970cc216946c28a77016a335c3b687e308aa11d445cc495157d0cae55c88b915120cac4ef8aae865722e45448a97154a0a7c55c8ac518a229dc0fe832a91732a5c5528ab9117253bc55748b983fe0c74b608b38916b3724ac788b887f308bc1fc489d951a5a0c54942dd8a4a0b7242ad2012462110c7894853a58a0d5cb90482799f218f23ead7730f8a384a3b9ca6d156a0584553463d8c7a4d5418447618ec202c40578a668ec3278405a89e48ebb0ed426e47178aba176a303cd95155917fe1da8759174e0a7c5c042f18bfe351a0eac1d515fa057c58b41d582ae05645e840138b36004a0ccd46103360752009c721002504ee3b0813a8027181c178801300220664a778be685e3004c008819917ce2f4c1da8d850e4a2edcb5f82f116c1181e2cd87210332181a339c2b1003d181e303801300222f9c390801100262c643398d4713be2f4a339c769104a16fc2a78bf28c0f1c8430386698b360662303c01100262c645f387210022004c5b08725120a2f4c1de837d0e5a0e6497582288bff055c4e8452d833601620a9c19b0d96054a163c29f063a0ec4125832d06220b1c3d340578ec2015a25dc6b52d890fe61e380c507f112de3bd88772c49004e390801288af21a43ff874c8833542456e40a98152122220bca0519ae289a1fcd5e519ea086c2bb816b12320672054c419082e12dc05443ef9442335c4ff43878f8219a2196c37711b5075636594ea8027004c00880590b3206620cec233180604aa0aec4971469053e7c6813280970f04982946701de02e46f08577274a300c025885280ef125c365813680b703bcb0f8de080271664008801300b606646c28c1516a602e42bb849719ea23245c2405b80261664008805b0332166403b8763170901deb83975910664b6202dc0110e4a5afc0da901f0e4a53bc953839b16465afc049805b0e4a5afc2a793aa80b716642df90fd25b2209437b866b0fbe441434a868f0926196c3cd841f275622d4a69404b80de306c09940138b320044009804b00b62c2c0ce85450b7e208c412924f2f3e21b407783cf29f64aba02dc0110b32066445581d480970cb402580770bf62e12025c04b01de0f3c2cc92af0cd6016c2a292d880b7267c10c8455092e1d3443692a30c5e122424688250e2e016c3b4924f027e053c6f1404b809605746d48823104a49343b48c7b2e8905764278b8480971664025815d1b510cb61e58725181a0c3e0778de128ce0e4cb0f42cf9ba208ea0c9cde101de0f3c4a992af00de19d496940138b3200440098193059e2c2c57782698a8a09a2167c5990e4a5a2c0cc81d58ec62ba20cecb0b059e2b420c9c599032606662a28d7a83272b644448af4802701dc00880130b32064c392968b0e9a208c412886d0ed2335c3ae419392f22eaa009c01300ef1f046d440138026012e5a995f10431004e2cc804b0a9e004c2e08b5b00ee2152009c8250ed2351c66b8013104a1da4411924d13ae48fa025c5990b7e20943b48d4719ae012c009c013165d012e2cc97ba80270efc4bf8b488023012c0108ab30e4200840ce84a70042012c009819d0326166c13f8b81149206642e092db2f0e2094413866b0d8a493c3b297a30d56)) (q (ReplayFast.packedGroup 6 0x2bc0568b76849b104c90c4199826e066401b8137033211ec44586030e421c94126833d15b21812301d38b2c7a4e8c41f8602867b50a4048833c88f704dc98f8198849b0c4418a8a1e833322cc51d4137833223dcaf58721049a30647058671290621c443988750e821d0c365859d026e2f9424b8455181a227a09bc59d03fa12c429e847b026d09363908b4518321674a4188710ed21f7c92783bb186a1e6432d8c1b0786382c5f3824d17d6125c22a846b1349306e5a28b85184e2f9a60cc721069e2d1458586cb160e382c24b8137161111ee23d851691ef277c0cc88f70e42306402c859d1136520c43b87ff148e126c2a185ba983309fc44d8a21290621c49278c27149123de4ef872111ed30563e085ba91ef306444180590f820f1410f976f1106016425385bb0a7a150c5ef4199982a06644ef8721002629b440f8ab30b6e08bc01983f918ea2a3a2a5c49b1609066660a872113be066447b89ea8333277c60c81992c12166c44d8a4b0a96520c43b87ff127e16ea0ccc0590a8a226c40f8a4b0962066260cc89b13fd30563908c14982f11546064c158b3a004c4ef8671290621c443a88770e861ffc0088ab3156e125c22a85bb181b55ac331c509091108f62ce85bf104a493c96c81fd077614e4387823d0cc5261e43689869533004c54c48a18d4633d440b81650af622825fbcdf310e12ede438946086430f0c1904b5b99ae2a525a4c4c512312c66a418dcd16312d162b089bc869f4994a9180c101760d3a4dec9bd02ee26f40d4808703e52ce6365946128863152592c40f28c11bf6a30886d04310c861bf85670d8223ac37e870306425942063c1732a4635d406380bf0aee0a54119964503e10ca62a78df485c707fc0ca82e3044e0ba4172950e81a3034409542cd8b520ec405a82cd2a12217c43487b10e8a0ca2187c3cd0e4a0c3a166c661016a0b34a844b2384a65a44a8894290d1d2b66a1493c5284a4774b6c95ce959f0ed435a85a1159e12c429f94f8959f1ad47d6427584ea3ad48a8828122452a2e0818a8a958b003c00581ba84eb2b1413a828d1d952b168cb82731e59040e562810310a92b1621d844708923bd255ad0f71d3a072c7f24aad9fc23f3c0e38e6a95573c4cb9c84351e012a2ebd28f10951301342054a739662092c5a54a5f801a3172096d5291b6e04b252dc153288658924f2d63b17c518ee31d802693af100c99649a38016061216ed73505b909860728260849b0b6416d824d07360ab414a82350462160407587611345274618e93150e39270603781f8937b558c8b58918869f0a542bc8577046a08cc1cc80eb12320d3c0a5435f853e19c4072875906be0bea461c3b1053e230a4bfd3d912fd267e31e92c492ff0344116957a92f303a4ab440578d36066c2a08056858f06541634975a18a00b438a90c092d7068436593172c4924462a0950a87bf0f7c115432bac4a1fb419548e592f6558a3c3c4552a7d1e1618e87850f0e1c543d494aa918719c498c48b5855635aa02dc2ab00b52286062891912d6069c050489d82e20872442c0bd0192243404281f88fa712c43e9486f896251b4b124851a87e308a400c77128ad016e1e7805a8f1f021400f476182ce05dc00f473d970e02d458647178e5235ba303d3231b55138ea2b880109c5173606e951a829f19c40a745538e4e1c5a248c5ad007511deaf09508875f192c12089c48657115424a8ce0829f0394a3c402386560ebc011886f0e1a053c54f8a8308ee54ac3658ac30aba27bc54f8abb01224e24b8844778e1a053c54187292946215c1b894ef0aba2aac46d8ac2829f1c3423b814f092229ec53289e309a3037c1dd8a5a89231694248855310a213444434553914229a2248c1ff13ce506c11584552a5619c43bc877d0aea1b143658743095e016424885b10aba539a0a7c4770e1a03ec1df87290b5a509c051968910ae53bca34839b06e201643c7814f14f629f4338831d2dd111de3868729095652f4a5188570ac6157437b86e329de1a54016866b08ee17342a986cb150d17363658aa28aa711549728d670eea12543b484b78bf2378a23bc6cb14e909861c482fa829f115424c8da301ba1de433d874316425af42458f95085a2a72011c3af0656008c2ec814f019e098454889ef14e202b418b8f4684c3008c43d85d9029e033c3b0826114ce279444e896f1519098601185d9029e1d8443d80cf0e52098466b876d0fc611dc6d58884895316cca2f447799ae1dc43b687e3076e1d84ac3886b0b4e07f44f486612a3e5aec22a8dad13e21aac23b84af0b56158ca7242618ec2278453584d108aa36ac8a787dd0d6a49345398da30b56158c2548a64829f008c2ec87290956528ca338857077a158c2ae86f71202209c34b9511029e2a4455584b71575053e4139453095609840a78bf684c3299c5468a9304c22a520a7c55319ae1d9c926822b0c0e092c06a814e8aa729ac53784b784961732011c553096e2a4454f802313dd12de2a9873d019e1d8425b889d116a29a453d86610b66277cae8945f15321ad4550489d94ce29e42d989df28be062444e48b5910a0c4c7a3488593c616cc4ef945f164912de25b8a691142279a25bc4b714ce21444f244b7916a278433084b68e7b154c39485ad110251a402c873d0f1e221470b8a7a910b22d454e81a10946) (q (ReplayFast.packedGroup 6 0x16200dc12f031e529ca83801b047a15bc525423d825e063ca83920e803704bca5385bf104a493c00d97991491063e023859b063e063c5968acd081e1c6c38c862b102a2b34207871b077616fc29c88250c9e1da4927821104260a2c26a86ad2ad6118c11e418f863e04bc0c7952115c1063e18f812f2a422e0c207818f0e32248c91f86c50322365435f8b84863f011c18f83e70dfe0ee429c866115a91bfe0979521109e0f9c0238b4e87cf0c7c2cd812f07ce54842df882310da493463c923f2e66248c362819116161afe9aa95f487cf0f9c18fc0470d7e0c7c35f8047109e2d7c427854916ad1afe43d86bf16121afc2a4887b16091b963b18b068d7f1afc427887b17c91afe29d853d0a92103c0c7887b17c21c6491f89230d8a249a00dc01b0b7d0c7e56b854915a50a2e3cc97a3159909564d9911d16550786355975682cf2b149948399063e059a0bbc0692c51059e56281bb26525c740379366808f04bc023824706fe37840d381a3079e03bc0b381fb02ee19ca0b3c12f008e091c1bf8de1079e03bc0f0961f0726059a123cde1034e068c07783cf010e19ca0b3d61f181a04aa023c3cf025e059ca91817324ca15dc929931d268a011c1bf976b03f61bac99a4167825e091c0b387c3079e557c1bf82550d7e1b94a0b90c521160a2c138910527aa427a0b3c16702ee077447a46e5825e0f3caaf805906fe091c3e188af0d561b9435f94170dfe42f487a828b20fd1bfe2a186fe8f8704bc1e7955f0f860162123c12f079e557c02c837f0b3631340fd81f902ce05dc0d382470ce51bfe29e88e684ab0d4c020825527a62ddc37f4a538f823472473ca5316224dec5c54417882e29621f7c3ef149105be8b28edd0502476a097c721002604bc0b7801111ce29fa359c01115061acc37e8a64952b1c84097832704d22a5443d873700262b0c40f8abd0e9e208c9268ad89587004c54a832704d204bc39b83c310f62b6453696530ee92ade0408e72953319a439b4a958e420c9c134887b002604bc54a95c50fab57843ea4a9580222ada521c01115861d8c54a49a5950a14f45434183830642a2473d5c5156d1f56541950914f11f164d28ac28b6f00444528b5b14e9140e1db93652f410d46ad6808e830742545218b3d04de506483f416f864e21ec134412f8e420c9c13485b7025e0b3c008820507860aac36083cf188203c4079816f06820b540c18cc106a1060e98681830806012411a85810a0505be07980f102de3304638416f87860aacb0d88e707860aac1e78205188203c4079824718a605bc0019592825f16dc2cd832704d20f3c61f80ef103e2a64097887d09260ac440f80ef18151f0e2cd8c4c8e6b5dcc3ea87c50f861cd2097d619272221f49ec812e8b6f0c9c1348c3f10f603bc00883cf0b6e317411880b90aee2324031806f02660c24340856b2f4e290a62ec32704d2004461f82cf0b3621ec54c97591af5315636e8ca2989b14ec6bd4c45892e21f254cc01300222a6453a4c4185562b2a61fc01312e6004461ec0591873166c43e4c3388664892611cf251d061454781489f8a8a227a60dc6eb06a52b2e1e7961f046128deae78acb2db247720e0c1c1146d0b3e1e78205055635c41e182cf07d9306602094068ce719ccb0c4c0d8742502a4b9c49f12e530061db859d0421051e1d08146934b269453a48b9917252325bbc5e71afd2af6ae28a8484d353bc134489f8a7a150c55e42698e420b0c134813714fe20ac44f8543156109a641582c30e42166c1344ad99b2a29fa54cc8a5002626964278a94930715647cd478f810e1e3a415d4ef1055222624d8a3490570b0c09b882b16a622245f348a580262b0a415c2c3026e1c84452891f002220ac3318e0b15a225c65a888f783fa166424b8455290628d4438924f1c0613343cc48a5914a2d3a415c27f105628421f3c3bb07cd063e1dd818e86c30d8417d48b38f2e0bd21afc1ff290621c443a88770f2a1dec1af489f8b36260a40acb2d0a922ca23ebc1350ec304c4030808e8ea30ab4098949502691ace0098a868c0706ac3b045c380262ada161c2c30b860e1616194a7026e0b0c39083850e422cd43018ba91886159cbcb9609097a2bbc5d38ce70431180e3598c9115de103c38d83c30b360dfc40a8775104a180a359c27f2f2d0e1635982c316d60e145d4859115de213c5d34385ae1a2dac0ff859b0ea22eac29e874f09624b641c28823090a1ee23a8c7510ac21f5c57783e70a922e921f3c59b0a7216fc411882507ce1da415e8c308ea3166c9078a2e8d6704dc59a46638ac21f5a161ca9929de0b0a301c9710455129665e83990e5911ee24f8a2e826f04dc23d84a50b86529c3908b4517560d3c577859d0c06518443b87ff0b76126c5d24603968a2eac2a18ba4894b04dc23d84a50b87529c5cd44a593be28bc5d3837f094a031c2e144a5945e2e9c5b584a50b871d4457744a5945e2e9c25283c5043e220c5d480590e4214f423c447b826e11ec4ef8a9888f704dc161c0131535066635982c30b8504de390819908f604dc30188a1294e198a301c47b294e04dc5b981370c05198e57c859d178218145e294830ce2115424b887110ea55ac51a87430cc5181660095628c072f045fb948288f71c8423d872511165efa23dc13700262a9a0ccc137033222cca538a3a867b) (ReplayFast.packedGroup 6 0x4b8c1fa8c6c8d7f006c02d8673a94e2b42260c31d098109362a1824c831f1b2c0c740c79922031a2e1c0110b850b7630f82dc8c171684305465980222292327c5a32931040e29d81028c571c945d944bb8b4212ea302c973004517fe2cd80228bf70b0c5d145f7856e006a134c32704d10e161938384802706f40094599840e24a22cbc05b026d115e0939390842f07ec0fc817902d21cacb0f4047a8564f140fd401ba94e006a00cc0dd0031006e10b8b8100362dcc023859702ea2e0c22b8d248b2f085c03b96ef164d085e3b1801b00ee2d3c02382172b8a2f9a10bc17517822f9410b86b50ab721943d084858762092c242453d8b3212841fa85490a7a20942dd453d8fbe1fe46ff417582ea35549b4804912c5126e2cb892c891f126c5fe448586e65a9220cc38f2d090b361619659175104fe00d8418808f123c29e859d03fe0b34023893b17021d3424b845504322094b8b978725b61ee49268769249e038c315923f027a04fa023c5670b3a13942e0971725b6208c4128047090a1da492789af11e514f63728ae0891f01dc5688b270bf62d3a126c49b04990b3600d848f16122e0c5f2897d0599123e24785490a7a006c4d6453d891e1524582448f9282006c2df88250ed2123c58482cd1705123e00d89410b7e20943b4848f0a7a2c1a247c2cd091d14f6927979e891f59645b942cd99ae30045f2816117810a2e0c68207264d01de14582cd0a7a01dc166828b00b216d40d49353091e127c2cd86c52f0d123e14584a700ee0b3414580590b6a06a49a986c50ab612f429884112ac603544a7871910ea1d0c247867109a628ca29eccdf00b10f9e2b381750b5e4cec27e86bd26c507862cd85431b2607842dd42cd87ce529c145893f187107d647a816903e90a2e03b840f0a7a0a2c3e485ff059a529c5c242cd83fa04dc30282cd053e17da302d4a717cd17fe5748b1915e915be22a914e8a7b529c145813728c221c4927831d0bfe542403b87c90ade21d43a1859b0a7a2daa2ffc13700ee1f24927856f03fa529c2ff456f8ade529cbcf456fa94e2c1a207c55b081d14f62b78671092e305a145c077079e02e46f080ef0516091c2c08577034e068c2b3812b12fe003433944c186e65ba2207c4bd11c902262a1888880ef022403b840f0982236429e408980ee130404488d9149514f65d4925d1705103e207849f0112253c61e440f811213044a78059144e103c52c44c18112193c29e805900ee558caaf838f1bce15e409b84c10d8a235438c453d8c0a127c29e8537026d193e044894f00b214f42cb8605129e016424f8c148c0b14f430295e11a49181600d8a1f18ea28fa044c0890c0a529c5c1460580ee02243028331184e1afa302c28b294e2ea22b7c15d1701022603b828b026e15bc6e7828b011217dea538baa8adf006c29e859728c221c443b924f0ffe16ec24b94a7042d103e5fb9460851702e46f080ef0aee160c0d381a30a0a1bbc44e801e80ef17dc66f856f0516103c03b45f78ade0a2c03b859d2ab634743e08b94881f556c5c14077851601dc207456f851615bc66f8b088adf0a2c58e8077140a0f9e3e08d8c851701dc145969707ce006c66f8a3b0833556c5b943e780360f9c592955b16f50f9e59281b685170a2c09b859700ee106437f8cdf07ce1cfa20cc59713fe27ec3388cdf07ce4b62145c077129e01642cb894f00ee0f9c6bd407780ee10642b794a703fa04dc1458ba88adf01dca538b08883301dc00d894f048e37840778191083216742b781330256124c05185c1253a22da2b7cbd7188a2f4220ccaff163a0c741b9967280ef01dc20c9697026d1066a5380770b2e17dc20c8b0b0a92558c06a8af1071a2c1a265cc490e9d01de2cb824701de01dc26586050c9e04ccb2c84932aad132e03b8597099501de00d856f0cb201da2b7c94f01de091c2b78b0a8dff2b8492e8aee8d7f529c5f2464f99be0f34102801b026e2f4c5bd8247017237840778585034e068c095894b0c9e31d2302c60502c20db2302c1371bc2064459c44cb964a132c00d86bf03fa1bfc3e18b850c0a2daa3e1c1fd28b21d9c3b8886d0e321c6c3628833189612bc26046ff9702238c5d344cb80361afc0fe894f17ce2e1405a9459092e11543b3876d0ed21ee43f18825103a132c2dd46bf826e253c5e24659879a081412380b91bc203bc2c281a7034604cc0958493129614dc327c53b190d10662a585bb104a493c5838a35083117de29e946110ee1ffc2a585ba8adf5d5429e81330926305203bcafd026e253c03b8b00881f529c52543f1893e27f21f3c53d00b10db629e883c85170a2c46b431f8a7a14da145d6f91705090e1218b0a83e3237432c418f86da51820b3c0130fa9006e2cd816703e2063c193812f003620ac09b831f115e14f4145431f8b7e20949279509169d0a2e2a18b5883e3063c193801b105604dc1c2812f03e222bc59641f18bee1d3a0c7c327003657144154167a94e04ba023c823104a21b43b48cd728c22f9a00dc12f1c16011c097818f078a05cc00d837f0b3607c4331828b063e16fc29d816703e90c7e411882510da493ca84946116c10a2e59683f1165d07c6023801b025e529c5938a11183a2d3a00dc12f031e05cc1e2801b2a46499405d80c10b2a0dfc0f8808518b6588a0f8c1fb03e214ecba5423dab8a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc390807713d508f6390804b0b1208f4161859714f61c843a58b3b076a166c5068b3712ba0ca403e8539104a196c927870f0d562cd439285bb00b215640488f228b77352453d45978e42006c39b87c10e4208f42c48d8d14191626390889b047a1c842cd8899142514de39085368a971c84ae2423d8e4209fc11e4549834212e218fc721063d0fde1fb8a168a7b127c70c4537a56e006a265c7210996292a13fc721002209fc00d44e98e42012a272c7cd0219134e07289fa897307fc45c44a1952a27a224dc6712d7a1fb4b124497878e49da247c229032a390223cc29f28b911c63b5876509d10fde06f8b3a81970b5c16c8621055a0124065413b82760cb21f6d32f285608721f3c3cd28290ec69a1934685770aec83b43a7809e18721c6c399097d08661d88218870b0c7414f824b06e654921b6c3b50622092c14f831d06e61e243849524859b0dcc46d42a986f240cc821826f20450a2e3b98243174109a6963942100da08c2126c28f1de1090e0ab815f161108b6258890e84331ad433087ca842f1ad49f2420188aa22520cec3f50d6a25a20c9c5730911059e22a953f0fba30ba054c3e72a89025e2a18aa88097025c02580890022004c0b380a91546064c1d38a4283271f14b308a748153022402580a902cf571402540a9923e196204bc089009657142e1404b8096064c054404b8152025c044801300960044543822d2e0e059a04bc0890096004c359404b8152012c05483cd1092022400985ff012e0674521820110f9067601b80a9815202240098a7e815302a40ce80b90aee33d410b419d8112004c2e1819d048651820cec0a92e0e0672054c089002629fc12680a90112004c13440a98112004c1f6866b156622fc2e18a6d092e1d3422a8219104a55ac9518769249e12e4054426995662a3c4278a6c849b0224009824d0e9a2aca126c82310da520c54d422d81123144009809700222a144d28913150506760448013012e00440ce8aa31b9e2b1a0cec0890026025c0ce808900262acc0448013049a125c116424d8112227a116c53708f22a4a0cec0890022004c35180c519ea05342bb819d01aa08b41b68ac0845b0db41c68aa083273614044801300962a0c53288ab18ae29e2025c089032600440258de101de100c816934701a1085e0448013156602240098a8f2a12217c43694610b8503ae07593a300c604ca100c0130112080410b81fd011208b4009849711862a42121d27f2e1108b624b8658842f125c54f4201892e29c204bc269026e29f2044d4a70402006c1558089012e167427285c1104a594c1c782168403022404b859d09ca17044118825249a1da410092e50599080604b859d09ca1704412924f0ed2006c2b383bb0f321c446f18c310d56196c0a680a3137505762c4857b0b925e22074c3c311d5022600d808900b62d3c24b8455012e16740fe8b4d01d22d445fe86e50a7a545c5a040e98036022402d8b4f012e16747058b410e9a20943b4924f295a5eac3cc92d1029a1aac0f3400784021ec400387328113022400d83270b2e0e1404b8e0b12e22d3a044c0970b3a006c0748b35169e520c0ae8671071a125c22a88f710e221d429d80d516a21f7c9278743186a1e642448b4d0112196c355841108522074051812b05b24b4483840e98036165c04b822d00ea021c0748561048503a6272859d051616ec23883b303fa0934438887310ea21e43c0874307ee11542a180e9175620cc12e831d06e612243dd843505ca0a6a116c0550036025c105822d09ca167414585bb08e20aa4126447197ba150c5f342a990ea1d0c43882a907ef2e945f08671182d0aa622a88750e8621c43ef80e90a860354419812b0912028c214881c8517208c436824c845b1584472955f2ac616d4207822d0af21624262838f073603ac14580c92da1093638d87190d9620ca121c8e51692558a044cb4d166a02245a9422d835207ca10bc59d136903a626986411095025e00d809702c6031467a81350256165424980d52e2e03a20f0cbe517d61154a4040e98036025c0b180c5026a124c95b8c91114203a45ac849b168503a600d8097256e3244450862b1682123c5a840bd9c16257a04bc097294e02f43398aef123e2c1a05ec59b012e529c5838aef160a152c51a838d0a86090a04bd4a7160a1afca53801b0b36152458383b5064e0aac17085f709422ff44768b090ace11540748371063a5b7c04b8b0b0cb602f41c781e107e64b4416c80a301861b4c23841e1855608b205ec4bd0ace0aac59092772cd658b406180bd03ce13ec48681e90aee07ac3978a3681d3529c2508bfd1612159c476801b05560b842fb81e1063a0dcc04b865b049a0e3c10b939101d2048c4dc424d80360aac59082a883c3209c58581e10a86104c126868b244a47ac14891be8553529c2508bfd1612159c476832700360aac17085f7063a0dccb6f8b0b012e196c93b962d0186079c0b48884812f115425081ff0e2234d442f88670cde19b443687b90f621f8c38c869f08de35441fb809705511b4e20587dd0bc621b4a7d8e08845b03a49c88133255e0c14341868126aa1f3a074c4bd01d203b449e822d2b821b4a2a4d4a7160e2be400d859b294e382c35f8b0503fe1bbc32d93db01462c2422a853d8942152497183f50a7a2094b0584d511291bbe58486e58942) (q (ReplayFast.packedGroup 6 0x216c40b8903121a57d42b089672aaa0f1c920807700e6019c0fc821f081212b419a81170dda067208bc11705850b260088bc7076a0c743e542c380222f8a111c1ab00da57d20cec011175a2f1c5aa8bed04ba036c35a8fb482cf00445d68b5501b63eba08bc07f1515031e1e3820302e2059403b858f122d02861e38579098a088c353407782e20594050404b9b36009a00cc04b00325484028c011003254ec08b8011003254ec527401980960144a96805100ee16b40258a3b1782031c5b989c7168200645df40c7978215a428383c705564adc5e182dd177e209c164407780a2012ca96807700a21c8c3f485810ad2176c05484930b5a271c0b380c7169a2c9c5a88b4f0a7e12c40ce40c78a0e078436580c683c32f7c06e81e0818f068425886b50b420b0c18f853f018e146a00cc607003106762d0819c863f30b45ee42c383fe2e045bf8455281e00620b3ca49144228445258a470cc216940ff816680ef014439187e90b0215a405483e90b5a271c0258507078e4904413814d05861b2c03b8b4d16a22d3c164c3f50a7e104c8f940778342037411587750ef21ddc3a1874129ea01dc5ef42c3942207fc16140c781ba0f7a04bc5b310fd0146008804b00a21dfc5e3405180961dfc0088a4f00a22e1c5f4866101620b243c887bd1b5501460088a4f00960f1c0288b5517d2169418f80c70d6a025a063c01103421b2c18e83b5070e1c7c063966b2c86196c1b593ad2d750c7e33585cc818f068418e868f0cb65aec42f924d0f4a08acac8836e811316943ba8779249e1d0cb5d96792d1d012e02580c72a760c7c5168329110233ac5998b9f03fe12c40d086cb01ba089c044951a8653031ca9d804b17360c7ea5380c70b5a271c063953b009623445a040c78022012c06385fb147203ce0088116818f529c18f832906fe031c0798334870f578438740f3802203ca19ac011149d0ca6008804b178d0c7e008804b0626045c02583130022286c0d083c514ba087c53084b109710c4e0088bc684ff4cac11a812f871e379a025c04b0f6e00440978bad11b2012a097c01100962364527801109362fa2079cbe91c2e2e1a025c0f3294a03cc39185690fd2176c07d858101520fa4025827f139e04bc189832917510c4e24986b506262dac5d389d30add0c4e2d08c3b17022f74189831e825f0fa402585ad078e49040a6812e84ff28bc5238a49149614fc1fa80e51f89012e07d8a11169a2d3c5a889cf009504be07d81ff0586273c0978ba9174a09fc5d3412f865204bc5ee853f1f3504be25881ff025e1dd46e443299b962f9218fc53f1f790b0e5238a49149609fe29f84550b4a12c410b423d86262e02079d4a700222d540798a4e833300442d084b10a76085c5f18463159d04fe2d086b5027e1fd43dc87fb10be139c23288cc827f168435a845d08b60cd4466412f8b421ad43fc924f1c06139c22f88cc81e700445d680db03fe0ed40798b87053e13743ba822a81e7004404b8011175a12c42a48be8812f4adc5f640898eea1ddc70187410906147a03bc31d0f3e0ed435a83730675012e1fa853f1f89008618b878c80370f3c118823501e203cc2c085771329004e1c782348023004403b8721025e02242cd823d2a42129c43e40118e42012c0098011070e025c00d81990e42556c5464011812e04fc00d819900221c844fe8a6b15be166c1dc827f0b822094414924f0eaa1f6c388865b0e4a2bec96d854f004219ac243868f0c8e114213fc19900220fc204bc13f0036066439b8329063e09fc04b413f858611ec09f838780360e1a24fc6b70f3111ee39b801b03321c843348aa6827f0664390813e865300440cc801b14d61c8454c401b80360ca4390847a8653006c11e81990e420ca4411898114790ca64c3823c803701dc390801b11a60b0e0cc801115f109fe39b8545063d0666390804b05860664390801304fe01642a18329093e1d6c55d449f85860e1e13f805906521c8400986fd13dd0ca613f80590e42004c00889e1070e29c2161c72105860ca423dc59d14a608f2194c721003601dc4698199047a150c52342c3833208f42a18721003601dc469801116090666390804b0e42166c2df88250ed20664161431f80ee1c8418f41f591be07d218fc3bf11523232161c013002208f439b85b68023004c00841998b361c846bd402180fa127c39081988023008424f859b0586008408087210b820c7c0088058863f261c41142c380420b0c03b87210036014411e88d30e420e1c5a742c391260086390804b00ee1c84161831f065206dc01089e30b3611ec2ac89ed10a215c223dc59b09421c844f885bd1a490ca618f82c30a9631444f1431f93d60b0e03b8721003608f402882c30b361b2c29e978685871c84ae2823c826f352402c4077802601dc09b823d00222a8a11ec7210036022439b413780ee1c840258137047a529c53482c313cd08f611e8c51026f1c8409b804b00ee2bbc51782c38b3a294a09bc077026e14dc54d41378e42012c03b823d026e11ec18f8ba880ef004c390889b0e4201dc02587210b360b0a03bd4a70e42226c03b8721065229b42ce889915610ca639080890b36226452340778e42226c03b823d09d21c841e6859b1afa18146c840778e42012c03b42c3913227b203bc23d026e01dc265853713d5008666f802080ef) (ReplayFast.packedGroup 6 0x29456684b30e3e333c0558ae089672ba40528acd0a9e114ca308871249e34944e58ae689432b842a784a10aba02aa250c0a5159a12a42a7445395c22b7c0528acd0a9e11463938c72814b029457044159c8248fa052c54f014a089420a94a514cd10565668ae9032e02ac2a787290ac6528c4fc957f01ba1de43bb87430e82128457140ab95ce2ba4258854f0e5202ac566917f18e606445728adf0b3e2b8c35a853f07ea137c3fb880308a102ae573841508a602ac56e40a5882a153c39480a50aba2b74a5189f9108a2b92229ca6715ca153c571859f08aa1254289889715d2552c4fc4415a94a153a055cae714ce0294574887b00ae2b7a052c55b14ce153c5718493095627e406e8ae508aa368c3bc874309161054208968f0cda19bc03e867b015602943bb87a90fb61dd43ef877d03fe23842d28dad08a62b9c65c86c510f6569c56f44538a9a0fd425984b529a61804229455b8aa6153a1ead5af13824b4a106c157041a0a3a1c2cfd91d2203b6b1e965480d70fac73981c91f9d00a61c28207040a01ac39580ed0ebe00a402280232c020e566568c0f037e334a035c39507960f543e3837d2516002c035806104a220421c2c381070910063949466870b0e5498242ef98a218140ff85c107820ed4177853900ee087c2cd86b70d6a156c692871f28ce0e1437f42ef98a218141e085c105de1adc0ca84010e3e519c37f84db91221eb43bd948c880306f462886050782136c02c85590e4a519c9c486ff01f6039420042ef86ea0ed418e815f0c161ad438f833b0f3a06543d2836703fe1ec492694670dfe0bbc113455586ea0c7435a947a8aa31b2c338925907125a8226dc5391a921702149c1c91fc90666318856703321a32147c31d02ae5a6210cc5a10431093e30886170d2d071e12e84e880bb0e44ae9403180ba44043c0803080bb00c48578293050e0a4474f9085218207bc6b64031a15e43e4018910105260a1c1488e9f210a43040208d6d07ba4e3431393d7037a442c0168fe72036143c26d855126aa203c87092f5086a0172018c77f0062441c87c90af00ea0a1414781c70e6e421486090d10c26093c22186090aaa3f9a018d0f90d0e1a149ea873726aa176c74f90d1117600c23c0c6f7215e4304147877fa7aa3a7a0e3c1c7273e406a39bce9f215e4b443bf40319d3e00c487690af022a138c39b8135220e00bc3bfc28521091d8e2d894508eb7110494987be8e9f43d428690dc8e9b19c452d474b910211ea352c1970d4900460088b1e8e7f00444f240238022008a39ec0110e7918a600886288e6f004462c473380224982397c0112c851c8600896e48e230044b204707802256722aac0110aa91c160088a968dff004451c46fd80222dc2377c011167d1b960088aa48da7004452e45518022154235fc01117f11ade0088a608d6700445b3469f80222b22346c01117d919ce0088bba8cd300445cc465980222fea320c01116d118c60088bee8c4300445ae461d80222b6a306c0111695181e0088b548c0b004450d45ff80222ae22fbc011134d17360088be88b8700445be45c1802229122dfc011155d16f60088bd88b7700445ed45b7802229da2cec011157d166e0088a2a8b2f0044598458980222e4a2b8c011170d15be0088b968a9f0044575454b80222c322a4c0111629151600889088a870044581453d8022282229cc01113e914de0088bb88a37004457b451780222ef2274c0111759139e0088bf489c7004452b44dd80222f3a265c0111769129e0088b8c89431b2ca7a449b8c621832241ce0d18c911ee2d692650141064e38e887310ea1d043a181930a2d11962d988591ac616e2231d26500e5117e3828707004d11761c793c888b70e6c15687fc88a312c429f8d98883b4df485c43f18b5a35d2195c01117de02e45aa88d11759066625886b502c207f429d819909c502e60088bef00222f1c58683f100b60f3c07780b9048e2e1c09585810aee2f8c5f4951f06562fb4335856712f225fa1f8c011175a00445f4867106562f8a1efc0110d962e62194c01117fd0c960088bd485f300445b142dd80222c6a16bd15926aa467a050c01900b21584050801100ee006402c8b87178e2fa416b817517d90b5e33093cf119904be00c80592ac604bcaaf42238af225ea0cec0112c5e2e1a081ca8b0206067442a843f2415067622591fe82233b3c8d081111eb9059e0088b8704962f1a08bc01114e5044e0088b87062e293a03bd4a700e7006402c85610142006402c80730556205c1e3856100ee1b3c141927705ae02fc08984ad18a9044e00c8059121a07e425684231a0a00440898be280ef006402c83c70ac201dc063816503be07a419a8967044209141118a06818f205c1e39241043624944b3407780320164039881705560f1c10f8561123601dc05f860d0436259c0ee833524ee26ac6eb86890d0e27ca03bc561121a007cafa81f9083a108a039c0730d8a01dc3db83350022567417c8bac80ef006402c856100ee02862d889a880ef006402c807307a20a0c3678817078e158407d8903121a01dc36e86e1022e031c0509241043607cc2bb85311a82315208bc3c70406005c19282af0cee12b434640778022006402c890d01f607e46db964302ce0cd2039c01900b2216c07d801900b2205c2b08903121a259c01d801900b2))) (q (ReplayFast.packedGroup 6 0x20343c587f90f5e0dac1c4838b0596380c05184612a06086a32ec0f3066918be18a851a8c17037406f86ee8bd7181c2e6896f0a95167e080859e8563181c189854b2e0a1a3202dc34f00b6091c0778acb02560e841c982b12bf517a622e83048b93258411d89cc8b3f1b5c05885888adb054c94c959689cb5ab417f432d8b2e3144052426184c20cb2211c05f0b850dbe0ff87b1053a59d214bc4231bc907d6282812a81db3a3c0768fd6833b1394972401b879e557c3188567003607d436c88c682e707f405788011b59034e31882c30e7e5192003c0070b5e1a3419a80f306261ad405085ff02be165418e83b506ea0cec3d187e52a8e18c42e685550cc215c41e3879d2546493432d8da30c0e5af427488f1125d001e00381730a960cd40798313063a034c346811d8e5e5a9a069c5950aee17342a583bb066a307c3b587a10eda1f8c3b392a3015e03cc189811d0c621564b5e84550932369c2748709079e0bfc2ff81a901a65ecc2b6411d8a960cd41dd8c1f0eda1d543b387a5015e03cc189831d03fa126408e84e9079e494c11a86cb01aa064414b811904f20dba08ed2a328ba04741738cb682e70cd4303854b0776561c2e64051ab065962003c0070c6201442a583bb066a173460f95df0ecd001e02883350a0e152c1dd81fd0b2a17dc0798173062613242e680af183e213c3d987670ee2197432f886d254621ac38786af08aa12641b48dad0c5e0c7400480070e1505ce079860a80a3167c19a80a10da60144318916b02e6241c0d582450339167e2d783350bfe03cc3af44ed8b3e17a42e485eb1e050d46a4b835089774b0c96241bfa02206fc7ee435187960f6c1c984bb06a212ac04985db0dee04d49ca869686a3010c1a844bb812613b41e5872d29624a9ca2984ab29aa552c12886f70ac606d441386950cea008c3db83e12b5e381425d8495039512ee25d843d0862415a3dbc1b50bf24eac7e744ed87961cb495381890ac6528a22fc18909da513a159c45f05651e462e1950906490946128932f008204d23c7c01911060162369c1012a460282058c0b10da602d429e40b1816202b416e46778ca21e6c33b428b8f1a2642121c28b04862be23c6c7f1009a49423c4cf75244e11b48f947498dae1d223c3c0b5144d1e062d688cb1bd51dfe42085d68ebf0c4c47e868c8eb7192c326845e8d6f1adc253473782b216f236bc0af0162029223cc4cb08f2129a35bc7b1077e52ca26cc4d90eb51a1612e8ba68c5b2f940578b088c4f02bc2e646138e0e0cd2305c3130a965a5c346460197c20f9c582428185024604139914085030a3414091188bd717a42188f1c8bd3167c2e48447085e3c122e4c44b089230ca2cfcaab2e72113421b921a8ab715e49e8454f86e62a9a26fc50b0a1a41ca259c38f2b010f86259895712920f82267d019099e3a721cac9150729133e0df8fe4898b405c0df8fe286ab14941aa861726b512ee8339065084e416a0e5c19b032a2d820e1caad038606fc0e5901483873a640e18e7284eb1ad413a418da59a4fbc00b800b03f207cc1bf818c8967255c259843f084e3c12259cef5086647d2238c9192655114e072948b29190c6604280870252049c4a8878e831712f4262818a84ab1b0492841938d96064a116c22d2f8a3b5a116c62d088610dc8d84223ad96088c8df844d2381088e21b8439239d05c62f585b30b5a1b5c0b889191a210796b9a84ce827f55d41a6405f80be04fc05281e5044614ec2ae8563165e08b4596422383ca2ca439180a502ae0c9c0de94d51416033c12a8f3f1e9606242a3944d165d07963918327037a07942b185ab28aa5134a6a858100b2065c1118259128e4cb42e44223819e029480a8f410a8e0c643a441e5814a055c19381bd0312088c5c5819506ea3f3c0da954b03c90f9e0cb97b6844732a4b2c413f80be0294482859680bf029402f853b027e088c229856f08e215c418780930dfa0dc412e831d094e151c33485b5097a0f9c0c8867106ce54743d386c50f3e14bc17f93ef0d560362238c59b094e02940ab854700fa19a42da857106ea51241e695a488a70c741ba96a6827f017c29d94d50b662024229805f064e06f40c480a502ae033c09f854d1705114e2d9805f0a7602940ab8327037a45fca2f81910312033c04881b906e204fc2a681e5944e01f4a24413f971217a4511405f837a02940f2847100be15742b184b30976016409f849319e203548bf819109be153cabb8452827f06f404884df0a9e04fc229c453144d153e2298a2489bf114c511413f8962055c0fe8081027e39ba25dccf122fe157425580e708064d24b9d44b383fa2e145c185a909762e043c387f6894312ac510405f88e20794052822302ae0c9c2b884530b360c3c04986fd11161bdc12e8b2300be3fd2238c1e5064e06f405281890ac6156425386690ae20f34229859b061e1bf444589d704d209740cd84132069114e0ab84711bc507960528157064e06f47f0818903ca16cc40441e5814a055c7f081e504471c942b841e58ae20c9c0de8189014a055c0f283790446166c03d94311bc5088e187809311165d44055c03f2c964dd2052c54f014a2b342d98453064e12840558a6715c21ca42eb94a30b5627e45718ae70312153403e815f012239c2055c4a10a9e029456680ab2ac6088c4e340ab8a9e) (q (ReplayFast.packedGroup 6 0xa3e06b855d0ece4a8c228887b133a2d5c59b96bd142508fea538bcd06fa4eac2354137826e2a046d189ec830b2934380413781ae529c1a892e51539042e08580d70e521dac3d08767249a04dc5f884a90ac6528c5ab8da314a104dea53803b00421ad417f8022821700ec01085a9063a035c39483270ed61e84a53802302ae0dd417f96a70d56042c3848b9100aa529c0118729064e00ec2d58563294604dc2d892510f1a0a2c0c285e50b31042ea53802301ae1d9c926803b0042042c1148b590e1a31fc02f410ba94e008c06b87290eda1f8c3b3924d0952158ca5182290076008450980f1815e5a0206bd4a7007600842ce80d701e2137408584e3047e1db43b587e30f420bfc2d487092d2a139a11fc03b004203c426e94a7021a1672085d4a70b3a03c426e803b004204343b3924d07661c940fe82290c420c3cb45847881e31c94a53859d007600841de93bf0c4206541be872d0ea65edc1cc949b0d7d035e39294a70b3a035c3ba80f1077a4efc114862081e31374a53859d00760084086876702ae1ce432d876b0f4203c42d48c7e81e300ec01083b3294e16740fe831d051e092435b40dfad3a5aa206bd4a70b3a00ec010876901ae043426e40d78e4a00ec01083bd06fa129201dc2c701be2f7401d80d708aa291c24c8ba50ce25af41b48d670e861c7c5a68875182615744a9871c81af037c16384ab00762e945ee954b0e465354a71856317c2228c0118bdf09622d340cb84b88077037c163803b28a62d340ff954b29aa538c2b18be100462f7c63d877d07d500ee06f82c7148e11ec0118bdd0932115406b8b7f0b8e2d342d281ff1b4603743ba87790eee1df43da87430eca12bc245803b0b6201641f585110a122f7c2b18ca1047e2efa01dc2c70e46171c5a681ff0b5a00ec1f5945517bd035e06f8a4717ba03c406b8b4c81e32f7424c82c70b5a16cc40d8dfb01e20c7ca19835b0e3e2efca2a954281bf042c62882c70782100407d84cb0bf2284c06f83151f2117e626582c7021616b439485f911a251a45f945f98e52115446886711ace53f402c44cb858e215c0858c510782100407d8729284e028c5d78b37146203746d18fa50eea1de43ef87432d1e19ac38a802d0b4a369c32d89dc894f3e443c0900a82170b1c25594bd28c60f0439484010bb6024c0f694750ac61bdc477826502150b1e16182c71b0a132a163c2c70586314431094a70b3a138c06d8629032a089c3bb87a911210b1e16184e70c560b0c6288621094e19842fc84dd294e0b1c2ce45f9a9de0b0a2eacd7106021b422c1c3831d211526b0a9500898f15744cd44b7ab0e291a1f5cbdd25762f821e9c14d28c617e20e9c54102b2074c895433d836a0ddc73d42fd8b56158c64d85792f81077e4fe86d715f9070e19e8c6a8383107c2f785ed034906c636b8b17015a2e3a0d2d2c7002a005c263418f8386008a035c3eb038201aa063c5830bad015e1bc8312802300442db85bf02c21a7a008c0110e6e150a010c54900422c4c063871f031e2bec0d28a6f0362528c2b18057162106c62a48b05018e1c7c0c78afb034a29bc1bc80211626015c18e8b112db612a457894b1036106965828c61018d063e58280c70e3e0ef40108b130a9211441be93b115a6234457840c7960a15240c78ad3018e2c142a4818f15a60084589946110e2493c69281a4831f0084ae28b12804315242ae8549160a1ca4a4b802115a629bc582818f0a921ca40d882290ef21d0c1df8b0f14025af4a338af083632c3c5008ad301ae02920c7c1b1160900865828549079a337c0ef81b11402063c38f944d2d1231cc58780a515f617e43a486610041077e2ae8548836326742a4418f960a152466f8a6f031e06962548b10831f2c142a488fd018f114457d4073a97a54ec03940c3a7aa0c2204cd39f013219640618135031e0694037813310720324aa794028133063c0d883d3018e063c06181a90cb24e7c12d819106e202c417e8dd7121a026432440c78186077c0c793a12806031c3cd43d3a73e01bc135869085fb02c46eb804902061884314923f063a583a0d8c5b10ab6014a0d6c40b1ec21022061c0c32805052610584b6818719640c7939f00de096c32286430c7e13b40a485b5035a14bc2bc81b105fa3144af6855b0162246409a80c32a9d0bf634a810118a20f342da95ed07a6156c6eb8dc105fa197435341b18b6a1754161414983220dc40d881490a5e16c4310859d04521ddc3d48367063a13741be82c28cb3063c0f1865900a616d49a193d68cb301bc0c78db703c605240d881b30121192609991330161063e9c2939f0c9201bc12d819106e24c941358659031e1c7c34a4649a73e1924276465d81e602c2177c2ef01611706a4186ee8b3752e422e453d87663362058c65d016200dc19a40b1866a19744ef859b0da614f429c85a9076e17040ab824b051e1e8c3a280b104291b4ea5383348cbb0cd4a53865c8d5f596494288cc8cbb181429e8539066a24142e0837d0cba197eb0286fe8cbb0df4170825d06ee06548479513201911ae0da933688c30eec0fe85a1015e11546d6849927f222543b8846a8717157c0f943898e7a17321b5c25d0a3500ce32e83f905961c4401942cb877215c2019c5cd0cba08bc1fc881f004618c41e285a503361a342b88033096219840a986cb100a) (ReplayFast.packedGroup 6 0x7a40f781e3003603242d98235079e152499540c98b6608d41cc932b010e049c48c855b029502161cd838f0b3501763a7901680370e0400d80b10226058c042808703c607bc1b8837f062601746db832b09d2071c33889d10d8a14d414b937d272e178c8b1919504ae0a1c890405d86fe006c058811302c60dc40b083050556021404381e303de07a40ae8121019253041c88399164258640f3812307ba01720b0c37f0626006c058811302c6152c042808703c607bc0f483710e3e173417f816102ba048406485c906465302090c2ab03c607a418c812108ad05862e682ab0d1a10240b0948502160e3c22b90088227006c058837f278a059c1b881e90ae20c4c18e81130a9616a404385cd07121984a8f82ff05921a3483e86ab0252079c4318f568227173417f821920fa1a3409493688037044c1c080750036071c6dd401b82260e040f181e901e60284189854b1fae058400d4113870204040f183710c26044c00383870a9603cc189831d2d4e006e346801b0bd50086227802080f301e401044398886008221bc445004110d6220802080ff01fc010443389460082218c43f004110be21e8020885b1124010442b8a8e0082214c53f0041109e21c8020882710dc0104401886a00821fec43300410fd6218802087d710bc01043e3885a00821f0c42b00410f66214802087a7109c01043bd889a00821d9c44b00410b0e2238020851f0b0c14741afa58606ba1d6c4a10ae108361d9820c82ff05fc2324147828e1dca0f2c34f0f1d05c630f81e482cb05940b8438799ea118a1b4c1010e950d6e080847a81430404050433d80160f8a19cc61110c10cd61b98338816f19d405b422d876a1f2a00bc0171345088e010822d25aa088a18fc43b00410c3e30383130bfe24142a5430586261a341fe854a85ff125401042fda6a212f452042ef8a9a0082167c6cd12850b1e312850d0a164142161c4df20d2145491d4293a08a189428791c6851f4194912850f24590a262d8877e850b06f402c8c51036a008c0cb802101222ada03ec07d0041077e24e8020822b0f1c16d41118222045472641c38386077a123d07d1dca0a148d04243862e2e020dcc1fb0372008a0c7c1f3031d08fe0078017011d0326064872b0261007600e801701fd040e081802083eb34e46c189888367185c43041afa70a4dfc18241a7882600820d1c1a3034e03cc0d780370c19068e07981a30b8506be6d187750ed203cc8278324834f03cc18941a381e6362c3b687e31b560c920bbc3cf258612ec4138357035d051e0de8242822b04540878f688103020401040ef80ae17fa068cb7728e102e6276802080e3093c206405b861e01c405c823f00b501c605c82cf036603bc6f0902d080603441e780ef1bc206cc05c8147047e494c2c28577040a0f146ba881f11920eb4601882f00e205dc099868101a7263c01040d1851e034205cc0b928a6034c2ff40b983663784a2980ef048e068c0d381f50171034ea298de1032206cc18986310d361b2c3d6880b01a508fea29823f079e03bc9298577036637841c182891aea207c4648c0300e205dc0998681004223ec2b58734851f37840318247011d0a26077823f080640b416793d701a108fe07783cf2abe091c6f0812b0346069c28280b906fe016a0a4c3e1004104de39a8020822f03cc058410b87ea0082058c0b1066a324c08540b1866a042c1be811705c202c462886050e4a529c29c819506ee097482a951322ed045e32f810b85de0cd204fc09f0c29035e2cb83b907820c9c39281172dee0dcc188829f1a8a1e1445e403b89625042010c0d700762f7401083bb01ae0b0c09b810b0076008439194550b6612dc5a6413781ae042c52382c3007600840fe8bdf0b4604dc5f084b102920eec11f83870e3e176c2498bdd18560c7c0b9845516fe2efc43793f90cd619c432d88e9174908fe06b8bdd01ae2f7c09b8be10962042c523803b08c200820a4c0d7026e00ec0108bdf03fa05245588cb30ee20faa0a4c0d70ad20b0a09bc0d70216291c01d8021026e2dfc4628bdc826f00ec01080d7077604dc5a68bdf021605241e7955f15620564895876d0ed61f8c3d0823f2d2e1ce45df865b01ae0b0c01d87230ba908fe06b83cf2abe2ac40858a470076008438f8bdd18565a0432d87090baa0bfc5df414981ae00ec010810b148e2e942688bdc826f00ec01083bb01ae042c523958717b9042e06b8149169a04dc0858be08293035c16185b3095605244cc8bde8293035c1619453174a04dc5f094e30e9a2ac209bc0d72a960b0a085c507007600842d480d7058612aca71872315621804bda86a5029a2efc17e8bde81af04dc08580d7294e00ec0108727047e05242b18289209e2f22144c13701ae528c51e423f83a6042c01d810d0041074ea538022826f51d406b410b82161d9c92694a703a62aa4a5380d70e4e114409b8a8083a7035c393810b0ed61fec3b3924d294e00ec010823f1b2a0a3c5a183bb079a45fc254819107a606245e581d312223fb432783710e120f6414983bf2a220a247e9428f81ae1d9c926823f1b2a200c228828f0ac6054c5ac428f86fa1144a53899d1426024403d850703360cf211fc10b01ae32a41478bcd08a208fa147c28f01ae1574393810b0eda1d5401d80211686176c249899d0e1a28f45ba81c32ac9))))) (q (q (q (ReplayFast.packedGroup 6 0xc1a044c0d508f211a42378097008e040407d96ed24ea0c5c03f808902f602bc5a785a9077608ac3ba8769042205349d78e0b097a2f04166805882f7393c72883d91ca502261ad85ab15a2029458381ff055608ac2d284550efa15d4257815d09f605ec3558723010a2be43738088893b0c5c121807f052e029223cc46908de0d6c02381010be611a4237835b020211e401e8e0d0119125e24b8fc51f920f847e64497892e3f0c21a8fca892f0f642008fc688f7044c0858ba688f311ec234846f06b6025c02381011c1a273c4cf810908f112560d3805888f3040406784791d32122e74a83d91d2511ee234846f06b6025c0808e571c1a11ec245843908260ef47e192cd1f8d122e7e2843707c63f349668fc888f74fec9b185e3258a11ec7e684271f9111ee20983bd1f9511e61558b211c1a0e3cb0c446fa94a11a2235c317014911a6a5384638202045c18980a1008e17aa04bd4a7012d006600c8058889f5a241df839b13890da677e83d31e190b16903922107c63c62158d0eb086e4322134cf0b07a63c5a0c1cf97084e3e72083d6ed020d025e2b485670202011c08b80a1012e158402c40978202045c1584047812e15a40c18097008e0404134854919e109a60c1805d008e025c6db810104d201641b4831515de2e9c05782c509064bb40d38f6704ee3d6a162d325012d044e080811284d3025c0c181a90e460c120c1c183012e0da402381010ad21c8c4e38ccf0af2113c4728059085205cc52a841a8307011c04b85690e46333c0fc818310ae040402c9513022606be21489d48307157c94641739d32043c7a5409f8b5612f4a57809f0b25025ea5380470e0d025618c804d0bf9011ea538463079e557c04b881b06d2040402c85690e46271c2ed8579012a09a466780cf035e192c32686870dce4b4c1d0839311ba05cc37086d51d66011c162818308522e0a0b9c6a90d7605ca0d7c319080e2ddcaa040958e4615a42ed83cf2abe025c15581af012a05c43738318812b16cc2b288cf199e025418c868925a25caa232ce730a2a3a52231c101129e01641e7826903be069c25690d882e70c5c1218b8316e60294258817288c3515c947895a88af069c781444f87020dfc0808bc302260c5c5c183810d1a0aac391856906fe02841da85db1612124c03f8be50c5a307c4b7876d07de1d544df8aca863f113c216831f1da1113e76a8439236511362b0891c88974bb467c813288930be402d8536888f09740408e76832710a40d3819285e70bcc22382ed05d240f2223cf8705d63e2a179d031209a0bcc7c444458856308a1dbc6610b4a0edc6bc83e685ef0a7ca46879705ed110e2118704888316b400c94a100b110fe8259052887b40ec8208709207d0e1e3818701070e1a5221dc3bb0e26217c434924d0e8a32cc11483ee88330bbc0408ce887df2d44056c6b3015a529454240ad96be0d4450b86b306ee106459683170cc202b456b871707de2d9220cc351142e01ec0de86b30e4e0244a588b3b062a57bca9483f71cb90fbe1a886b30bb22cec1fb8550815b0d4450b83170b5202b463f8503168e0a7c43d8b3a86a31acc1a8885716a10d461a8837d16a10d46359872316a22d1c35984ab06a2176c59d85530dee2d9434a866b09810ede1db9526842f02e42798148842b0eec1dc80a48403520c33941d78a7602040eb41ef842a02c40f78a4b0ac61c8c41b8201147629240f78a4b0b4a02c42b184550b6206dc2d98a110a2628bc10b89ff003227ac20c83ef0f4e1a6a20cc65b0cc2125c5104201816207bc52585630b02328410089fe87df493c3ef85770b0211bcb5d83f30d5613ea1f3c0b50cc211d21eec45d255d085605885b1036e16cc508821513fe00644f58197149216940f78a4b0ac611540d3842b05fe144c51781b5104e418a10aca490b4a02c40f78a4b0ac61c8c22a85b3142216c40db820b0776080406782ff0a2628bc10a939527f602dea3b868f0fba21b405b42158556158c39180a30b6615dc2c093af09f6053435e86b9042a08ec3b684190fc60ebcb3b8474842f02c42d98a110b6206dc0d083bb0b52082c05881ef1496158c2d98a110b0248fcbdb8775029a1da43ef924f275e13fc61886ab0e26196c52483ef08aa11a4a3b4201816207bc52585630b6628442d881b70aee16046218c9b13d605341f341ef816216cc50881ff0b6206dc26484b107ba08044f5801913fe168c39185db08522924249845502161fcc3fa8513112a1f8c3fd8a2f014602d423781ef1442196c9ed8a3a8403292c05885b3142216c40db86a513fe085c51d83c50e4616841ee84b103fe176ca118493014629240858200842f02c42d881b70b66284452585410b4212c40ff815f042e115452443dd949602c42d98a110b6206dc2b489eb032e14ec25881a7127214621c3c6a10c7507be2d3810b0fa507a61cd966f08b9017600d81e303de07a4a6a805c8647259ca5043198632437487a83d921990176391830525da016427886d90dc219fc02e8699063106b602181ac86330c642008435218d0c6686d83e121950c16a50857912ce510461242c99f363e5c1ec8f94852f02bc06e84990cf5079e2d88531111a15e42eb416386125c2a0b0c043081205762d5969e818f15ec063414ba36e47041ec91ce824346d420091b082272ea418a8a4a8193) (q (ReplayFast.packedGroup 6 0x150a015c02b294e16da015c0f9063a00ac05880f50a36016c30e87210796036c10a8375032a08a43ba87770ef61d643d48877053a0d9c12d94fb060d03e618e802b016203d428d805b0c3a1c841e580db042a02942a2871f292e16dc1ba819507ca08a41b787750eee1e743ac87a900130a8c15083670d920dd418e824b090a097c19b800902b6054439d40f581ea187439080db014a0a7c10a80f90e3e525c2db82290eea1de43ac879501ca19c41b0952a81f303d430e80db014a08541af40f585c2036c052888b1439036ea7794a70b6e00dc2a180db0a36187412184da81b700ac058805b0c3a529c2db82430796150c1ba831d077e08a43bb87a906ce096c6c495b4805700ac45580f30e4a4c7c1c085b7014a150c235807b0496043c83b402b81e6150ca5385b701b618741e6851b063a0404317836b00f603d401580f91d724e2c66340f5833610ac09d40db81e6150c1da94a70a36036c11280f30a860c7408085b704860dd4171900b01ea3e4215bc3cd0a360adc392872d0a862c8c5b642b98b4a152c157c45507cd0a2e2d38cd7288e0f9a06bc0d729de1832121c1950c3909060d18542828717d40a182ae8473436486483e121d5084678d83e3244508360ef8c7c80530f2c15583bf0bba34cc01496ed24ee0b541a094b683c310a40d3851883973b5c1f191b48297104c1ec8ed08243052c09083e1086a46fa0aac4990b99037e7ef80df1e91044e1c190a082230654b19410faa2250ec9e28eda819703cc050404b8482012a057c59f08d2008c2c482dd063a083415c876e813b0c543774069806a011c04e802300fa3a44057843300d102be0658035015e008c04e8be5160e0eec20c4069806a011c034802300fa3a5a065c0350706032c02380692266008c08485ad00fa375c74b83f12a9210cc2f881cb1ce5042698786f51145032e01a8101019502be01a8101015e032e0aa8117070502be0238035004601f404e85830ac6011c0349133006a008c03e809d02021b0405781111dce586c215960900b102be2b185ab00d20404b9280af2a920162057c035004601f4023810880d3043c3918047006a055408780690ac60e0c06586c1015d0426215911b0bbe4d549cf86e1088902be011810100b210ac03e80af03363c8c43184031d05032e2b197250d8216ac0808255097a5824233828b1c7a0d0ca1780cb04861c8c04bc68f0dae3d12034c069042200d4087802300fa011c08081092e1605c4089855d2712025c3428ec2822701a410881550202016401a802300fa02740238113291250846444109806a05540348211004601f404e80470202042402c88270227069c78186f71e0a09ec2b64109821e00d40aa872300d208441c1802300fa011c2ae83011e4e044c6b8810904763c0c9aa830927da462a089c07d0486025c30f92d125aa5cd4ba88f3d10721a3a084c1711ae23bcc11d83e11e423c7438a862280d3084401a81550706043c249802300fa011c0898317170605c4034855d0472462c7798f1d26aa1272034c2ab004601f4080805903c2209c0cd81a707de39fc61485b30212356403493928423043c01a815500460bbc3918101085601641c18301022601f40238317170605c46b8823b0472084425242398e46040434384910ba90846250868f0e2a0a0c251417ba6aa4fb4340830882ab027401a802300fa011c748410f820212b2084c3cf2c3e08e2083d0b921760ff474840af804601f408087f100b210ac74c409d806a0ddc011409785de125a044c3770a9d011e0808091006b022401a8479008e040493a8dd8811311e46eb8035820e011c04b846908de0d6c23c809d011204040aa86810d0e1a2c084810f020a05ec05780fb1bde00d47798f1f08da090c22e9286806b3a4c1ec80351e0e3c24787846d26f2182442392cf0e2a101478684d70daa3c2a0bdd35527da0c247338e5f1cb60bac23d410f821205ec9aa93ed0612273c7234109821e0424108843906964fb479c4211821e3cf47b793ed0599055604e8155021e12dc1648210896f10e41de8f7082ab02740aa93550049129679884351dfd128e79784351df9128677c84351e5505560aa82111de612761f08f02892f042c779415582aa0d2c24b415588020f640aa44979dde10d4782434b821e10e42098f6c859b0f8c7ba42c9821e10dc7b742119ef2043c78e41559dea043c7b84139886a3a4a083c04708d211bc1ad813908d20404023927500ba025c237835b08f20274083867d0d0e05540028db710750556343810124ea5cc47c089b7139e125a083c101008e49d404b82d92e623e0409f89cf059102760aa8101013a4b4408082d9020e218a002c005071e4aba0aac3ff137204e6080809d893a5c52044c08908f2025c04e8139015f02bc0848154827304e404e809727aa0c620aad5ab015e104c0878f3a82730274044847908d211bc1ad8047027204144e783091e8a04fe4db82ab0bd104e604b82c8815f56ac0bd81051cc20f6472f409d811211e4234846f008e4d5404e89cf015e12f497697b1126d02be234846f012e11e4044809d02025c2c02389cf26aa16ac27e84fb06960b64344876325da04e204ed3550b560554413863d061216c425e813f0fe1022623485ab08f20554023810101124d54a09806d01f64b1c07b92c90b6212f404e8593073e) (ReplayFast.packedGroup 6 0x173430385a508aa07fc07280b3018a0f1c6b58cf5067a086cb83812b055a15e42bb800102e2056c34680ff019618cc01d806d03da14c431840b38956043c25594a70776047430380e503fe173422a85a50bee02f424980cb091a114c28987eb0fde1d0c0c886310ed21e7c3da874710ea158409e871d03f207cc0e3835d0d920d8c1bf814d05f6067c189820f06760a9c15280b31031047625594a7017a124c0e380cb023a17343188455022d047625594a7081e557cab1817102b60e3c1cd812522fa19f416d4117834e1b2ca3940e7832a114a05ec0bd024e04a409f40bd804a1a1c34092870612049422e40b78956124c012805b294e181c2e688b50e4202dc1b881170a7615842b386310d1a1b2c0d08806816f4d54a5385cd08aa016c30380b7294e0dfc70580bd01cd02de9aa825b116a043c2d382ab294e04241898137063a05c4590838f023a07cca1680b6823b0644b0f836701aa532208bc701274207e204dc2ab0d0e026c373411388aa053a084c10f0ac217340cc831281cf056c26540cd819a431c85290e11f2e0bb404140cd819a0f844ac90d0819b44042438f9c819719c427440c189d217344438606817f065430340838a6e042c33940518162014408b808300260902050c013021d020e08b808300a21a34077831d2d4e004c2a54083822e02c4050810f06261a3418e811c80a3045c05880830c0e1a341898051021d026e1c7966a81070c4c34686b5076a02c405085ff02be181c0778229063a5ae203bc6070c62056c0d381a120ad01ce0588c51142a1c5c1424057a8ea02c2019c2c70525004e6288057006601cc2d985ad025e05944269241018202ec14a80128067015c03b805718a2032c01980b080af020c02b83f9022d020e02b83f102d605f4041805707e205ac1e29423004631440b781090136091405f80cd2656035407390a11d1e071425340e780d20ddc806819b098103360b7806f02820ddc84782791d21026e084816f00ae0fc40be83c5284616b40118c510406039c13f80cd04c642846848e8f0136073c291410980ae04240b783c52846044c13f849104c5044e1f88345067e0d240be816b103e0f14a1185b3017e24d4922848506aa16b410184910d0e199406981a50bde107a041c22f123211c4adc858680af008c041805700fa04040b78c5100d23a3a02bcc51010601a40118057022505061bb90a08107008c040808281cf5c2c98e8dfa8107039c15f80c5006631442d6808302810afe62880b102de0506044858281cf314407384d1248616b40b783ed09ae05040bf8e4b1d160afc510417f8102008a0a0c4d12486039c13f816f1d1e2134a11838f028205fc851843907c642a421090a489af1344073816f00463144034928089a3314407380b100d212b40ef90a681cf039c1fcc3f90065039e2d985ad28462134688838f01ce16e401f94de8107020c094823726561a7492044858b5a0e7c1cb85b9248111e623c848484ff16b42d9827e89973b848f1842723d10d3e8cf8ecf084e46920bfc81309de05fa0b7c16f00c60e8cae6884c82df16cc995823500c20e3caf1403398a215c402d84e9062205bc1a7803282df15c427483110626059c83b942907da50ec9e294250b5e05bc35a868c80ef0fe40f2807687f333d4450859500460fe402d88a1018a1a8cb838c5111de09941c18057029a1a3418981c70d6a0ed42aa91750cb62682260c491036d12ee0a48d73017104ee09d810e87b3104c20083d91d1e42ac9d490a289731a049cc90cf21fe0f8486f42118422482225bd1bd23920f648ec44b1a372470c1ec91d0894b47548e283d92375122e24584390826431a250d0bd1d2210e485b449da33a467c1ec91a2890b121490141cb839646fa24bc71f0b9e265a242d21d07c63c5223dce9307fa431a23cc47907a60ff477b4479a3ee10c4783446fa152429c1f590a488d7042c17f90c888cf2a2427b82b18bc60ac400a92c488b343dc74e83bd0872104c87f90cf11f2437a222ce93085e3a6a219cfdf1fc60ecc735440588661014218842f1dd110ce8f28ee5086e47ba202cee1076647a21b5c43121990d86833843120b50d2e1a58f1e86b71bdc60d434b87fa489a139d0291d0a09cc81c434386860f4c1fe8efe86873c3c21891fc84d309a490f8f1707c648121a0d23508623ca218fc42f086e3c52171c2e3063e10042138f1e863f3c1c1de9226860f1be433f8b7715110b8e7949239082648aa170cea521ae0f8c87342dd85ba3c7c77b84351e510b7616e920d077a484216ec437087248e2166c2cd1e0e3c7c1ec8ef6859b0b34906841323ed0b3621c83e3244d0b269e2941901a2505a134c26923f20ff477d4269886209a2158c5e508b10a861588e96812f025c0de87230021025e480869925aa0a8474d81bd002212ac0de839d00220b242e8809703a90b2615084070bc610240058699258a0a8e74c84011d29025eb9a92d502e2025a150c1bd002201f4255839c82733a6c09c8e9884bf187c34c813484870c7c8da91cb08623b5a11cc239048643341e990dc848710bc1fa90c6830b15dc2bc818483c327643eb415b8d1a042c2e6415189d20c442b8413b82ae068a087c02b0a9503e60d3842b0a3903d60d080f5101a1df46ca40f58962078206dc6e10dda1934495823a805703d428d802b10f6))) (q (ReplayFast.packedGroup 6 0x1984004868d092616940ad94d30fc6219c46683130fba1154401806d0c0e07fca9f86310cc6008c67f87b909aa23ec35587e10eca21b438f871d0d8a020c37d86f906e2075a041c6810d0e485a036c1e5004608bc0a98630801300ac25585cd08aa124c004860700b6061c06581170c61002601584ab0b9a115424980830c6205d4011800909d2032c0734009805612ac041863102ea008c0ff881f062600042b885cd0cc217dc165806d01de1f743f0831d032a1e943d087b10012386a041c02b095607fc40f8313000215c42e6866108aa1694249851309d201b436587dd03421e943dc8e1b095e02a4011402b8056020c00e84ab0002124ca5380230166065405bc31105ed02ce059810f18a2035a059c1fd01660be44ef836d064902ce22a829f06220eda015c1d301060074255849307721c7c05984490b4a115405b86ef18a2277c01580930bf60f9c1b8831d02ae1f84125964c816f16941dc871f0a5200ac1f380b50fce1dc410940b38166115438f80b681671c7c05980b78a6e14a443d802b120a0c92059c3b90b4a1984145810f1b0a53bc04985fb06e20c7412582190ce616bcb1b93a50146053423a882d066d020e00e871f095600042498589294e1154011807701061bf4294887b0056026e48285c2810719c40734077865a165c10589df084500c622a828a803b00c40008101075a12ac018801d0b9a13a41989508803b12ac01885cd0956124c0008031003a01dca8488670fc60ae203bc10107590076000803102020eb400e86612a12219c3f1806d8b5e1694249845529a611d41f980a326d208840b6838f072604ac185867d097100c62558001092600c4041809b00b601dc036409b810600c425580010926026c2cb86fd08aa520c338887528f21d0c06a8489107e069c334409b810612ac01884932a12219c3f1885f10da16942e08c51055e0ada041c0310956169400e80010926089404196370146361404d866113b65422041c03109560004249802b044a213c04d808310be529c011890510f61e42041c3cb042a588203bc5a70b2e1154a1b4031895600042c48083095600ac018805b05f201dc43d832480ef24140e940318956000429b948310ea1e5433882f50b1100762558001003a00c42c483b9010600ac0fe80b30a6e0d7ca41807710e2493cb7c89df0f2102ce194805b01660be2041c3b918a20be41af8d850a6d00c6018805b0956000400e80830ade165c6c2802b01671d4c0e9408388aa00c425585a509260074a8488670fc60f9c036cd85021d00c62498001095600740368c51005600c437e8083016500c622a85a5290619c443894790fbe03541f3883f006102ce05a847280db12ac2d28493000201b404dc5890b2e044c37e401d8956000424985710b9a056c2d2801c80ef12ac249835105f21684085801c80db1984a84885f10ce21b43f182010216534a018c56f0dfa19a43388192803b54243308842800b123c303400180da033400280010d0e1a2405b40018062001406680c100da0074000935509560dfc04d8109016e04dc341807680630014036800126aa00c4341868b01a601de96882d9190a04949574031800a033403680b70062001406680c100da0074255807727b6183c08481fa80ef000431c868125a2033403680b3003a4d54255966712ee03a41ea939f0ac201da018c005019a01b416c8c85024a4abc34080b6800b0334060806d003a000425581270252006c043800527aa00c49ed83dd27c21a0c0848702806300049ea80cd0956019433e868925a6190c00d802d006225d438a90b505224412066c06d0002033409381291ada0016b518004819b008c0009355019a034c96880bc819b03341c7806d0556000434086391c11033600e84ab0182008c087806d055600049aa825b1642034c323868724ee59ac92280a304921c44618876d01021e0c14c40c180da0aac0009355078e24cc13688b516421a1c6b680d280db01b400040bd81023a2c74d82871d1d01b69aa806c816700049aa805b00db512c13282671b6e002c2f1840b01a5007600093550e4a52c4a2582651b6e298c005886301a5000600e94ef003a0efc000812903d2524a01dc5fb006e02ca00ec4ab0002049c05e803b003a006c39784e92142423c1748f92803b000401d84ab01de08fc0118127017a0e0c850806d2bae423c7c9900d05d20072036c03b07060004094812700da01049a38085046101b616c8687107500ee0008127007601b411f80c124ae0e6c92982310b6a56e2060c06d095600ec0008129024e02f49a3823108ba19f469184e880db12ac01d8001025224841e18127017a021cab1845b08164bb416d867d0d0e382c066403b895602f424980c0800300ec31580bd09560004274401d832a1bba000c03b018a000401180810956039400e83131b5e05c40ad8ebc803b00ec0628c6f092612ac00080230076004c03680e5018a020405e801d1b5e05c40ad8ed080db01b4303401d8026008c04084ab09260074306806d1cb9039601d8013018a000405e8327025600761e380c514be007424d406d8b9a11541758d668077000401d80230102572201dc4ab021e00ec05e84ab0bf60004011806d01672414377406d817a12ac01b84e8807753bc25580bd09d1000625580bd0002529c27440018956529c05e8493023a) (q (ReplayFast.packedGroup 6 0x34416480310e3e0dec5db40af8042001c058805b0002030405a883b015e1c7c1d340af800e02c400b8013021e491c02d84e9038e520c8ac80af10e103069548db7017102d601080070162005c923800100b61c4405a812d298a5b9c9548db709761a4205ac0070162005c923802100021c444de89d5039a0fac161844b21b902be1bd81508043001c058805b002e491ca2580210e2226f431881af000e02c400b924700b6512c3188711014202bc36d88c6815f427c13b90b481431c7c3468321115d01ee00380b100b6071a010c07b004242f203dc0070162000485d402187d610b420e8e90802f008403d8037000e02c402d872f0046005c009810f0b520eec0fe84e906265aac18e82e72dd25a9c31880a116de1a32050c07b004200dc1c1872f013b001c058805b038e423a03dc0210026001c058805b294e0cacab1955f0b6a06a4a94838f0736158416783af004a048c0f440178042004c00380b100b6005ca53832b2ac61cbcaaf85b503524284a94838f073603242b08025059e0eba00bc00701620084009810f00b6008c01b872f07060c4c0ab8ff9038e005caca4021800e02c4000805b00420544128816720ed0086a53800701620004128805b01d60994009872501260dc422180210bf64bcc18892cd00a31bdc23740218026043c00380b10b52016c5b6824b115a1b92003c0f3000e11a40508020800f001ca53807a8043001ca5380f30042001c0808023027602bc1df872528ce02d404e8050816b03cc01080230482043cac1810c815f0084079802300f60c5c211407b8042008c09d80f30202014603d80ec8043001c62880510c16040407d94a7004602bc010913325e21e4a057c00718a20144305810101f602747c840519b0a001e03f8007004603cc39780692142006c7474007800e181c079872f002604040de807b02760e0c1c2400781ba001c231807f0419001e0808da30eea1da40798313000e014401180ef00f6043408784ad02aa3a5c057957d217502be10e9241078e4ce2050c0a1016a008c0d1810d0eda1f8c18e837502ae14f42d4820b020212b42cf80cf01821c947a380af093203c43848f76816b008c0d1810d0ed61d941ba81570416081408084ad01820f3439283bf12c2024403e81df016a39bc0e881db00b206240a181910a760604b6b40c1820212b401181a302ae082c0ef862701bd02d603e842b03b502ceb159637264102a6b8192c481070d0c108405f8162017c04194a5004602c4a52820b28ea02a41f7839d111d02a605894a501221c9c2b1944d036e06d40cd842b01023a0a041c05f01621144254820b00e61c34a528a27019e02440118189073a02d4054405f80be0294011405f841602c40418451099206f40c4815900e61c34067809100be070c054c0811c91017e105951f00bd020e02b80b1294a008c04186b500e6169c27240838ea6283a039c073147e015c524407380e6020c01140a5a94a02c2039c0a5142a292405481b7032e0fec0398a028153029450a8a4901621c5c4828a02814b029451f808300460dd418e8a4918a2280c0ab80b10b520eec0fe85b328be29644ad84610aaa1e743d88037057a2892052c0b108a22922041c0b1294a2922036c049026900c602783868057157c1824029801203740188023001201f4249802902220462014c06d005600840188023001201f41128001014600a436b822b0eee1d940ca887b03860dd41f288db2c0607643628059029a075429d84bd010609f2036c0090062008c03e8195044e1dd43b484930ef21d5408f877d00da0024018802300fa0a5c05294ef021a2e72052c315001101b6015800900da0c54579406d804200c40118195005600240ff8493198a221c20881a715ea36b4a7785b10aba12bc57684f50a5d00ae01080310046002403e946310ae05341b880dd032a58c200ec42b05de06dc2d8944d17622812004c001003a0024067806d0062008c04880811c95002600e80210062008c39480010b5a0f04a3180571bd6215c0a696b506e2513400481b6803b008401880230e520004042801d0bb2015c01580bd280a009200ec0210e5252c400080310046124ca77801c810b0004048406d8062000404880a3010a01b2014c3bf00421ca41128001276249dc33e8028803b029400e8a02814b221c4fd890514590216a778031004602041df8225014a0e6c22e808516421a1c9a1819506ee39f4742843508290296453802081074d0c0ae406d8042028ca13803100460004040806d032a0ddc1149603082a1dd40a6842b05de1da40db8255082d01e6183914480db008401880230146509c00081c306f2020439481ff032a241411483e511b6580c20a80a50eea1ddc36281b7073a14ecb7c879f0f5232e44fd817b066900c6a52802080571a1c2274021800212b200eca3f033a28ca004c42b2dfd0006255800900560004249810f0ae200c42e64009805612ac00084930ae217342d284550cc20024346815b29a61f743f1880310ce2334189806d0c0e07fca9f86310cc6008c0ca84ab005600042b885cd0cc2002434684930b4a056ca6987e310ce233418987dd08aa200c036860703fe54fc3188663004633fc3dc84cd096a1ac435687e10fb249342fb822701c6038400e866f0cda121c2f0802100f21cea00ec4ab0056007400085710b9a) (ReplayFast.packedGroup 6 0xaca018c02106e200442ac80070162000400287250a5221eca5386510cf21be40c0824f0a0202ac081402f800a529c00980ad0d3e24142de4011800a21eca5387250a5200440878de30ece493432d877110d600bc00b85a907760f2c009831d0aaa0dbc056402f8b7e233434f4021a63e001200dc5a900261aac1a6843b0d3e1abc2df4017802608a43064005800e02c400080130c0e005c01084c9000a08ac06a8649003618c400986070342001c058802109920014000822b11a213a436592ed034e00bcb1288730e82147c2b9811705fe1732002c0130c0e006c31881a10d9600143bb877b0f5221dc38c80a106261cbc418402f8cd60354240830920c24e8491040218026181c00d863101ea1a3200dc0070162001400b80210002158408785cd00360dfc017815b05fe5d848f285cd000e02c4000824302b60bfc126402f8b9a1a64017815b05fe46cc148827724024f548bc402f805e173200dc5cd0d1a001c05883130e5e0c7423080a3026a006c017c69902b60bfc8f24021800e02c42e680011c1600840bc8169005e0bfc2b08007016200c469c95bf0e561922018d3cb0c1e040a017c01b0e5e0bfc85d4021800e02c470585cd097a158401786bd004215dc27e8031010e102a018c4bd0ac215dc27e80070162000439793cb00624d5417f8d388063001c058800101720bfc37682468043001c05880010d7a00c435c85610026008417f81f51a722624006800b1a6e306437485c901fd00c62b080070162006c043872f04ae008417f91a11c6645b2017c007016200042e685612bfe14042bb92d105fe008470293a91a71008625e805303d5005e0028017004205d43464021802e0014009800701621684000866306261cbc18e86b5004222d46b580c50ea100860038313076a004c30381ff016215c40b38251045a0aeca9240178c621b2c00b868d0026181c31881a103fe10a440385cc802f001c05880050026181c46884e9116a15c42c8821f0b9a0c4c1c7839308ee0c7438f800111621cbc335896a800b004c3038005002e57143184017800a17fc01780130c0e17dc0108711010208a4ab89603082a1dd43bd866f0cda0534177924f10ee1a3438c86c7002e043c482849f1869005e3cf80130c0e07fc00380b12c1216bc18984e12bfe1d742b886ab1ab5001600380b100021c7c009860703fe17fc01780210e220014018808100de1a4c00b80d510720144113831307061dd43ae805b053a50a4b338114802f001c0588001131604c409985cd0ae237e49ea866105fe005a037c007006200140588001004219e4037898b0266030c0a8406f8062001c33c865b0bfe020400287110162000401780130c0e008406a8def044e1dd43bb924f0f5201441898383119a569c346871500b65c1c9e28eea80b7004c15483b1194d014600380b1103e23ec0f085cd02b6048c17f8ef08063001400380b100021c7c34b8051000e02c400086950d2e17fc01780130c0e00c4a46822709d2035411d898b16f1014600380b10002178c30c861710a617340a482ff2b5e3812018c77b10ee1ddc3d487790f2a1dd49278007016200042ff802f0026181c34b86950cb619acb12863100621a344668313060208ec27481c704c100c6b048559070600c2002c711000e02c400085ff005e004c303810f061e1d4cbdb82290d1a05343ba86c10ed230c40518131026a01d403080050a761404036808e8043001c0588001004100be00980be804317fc01093550e22004c303802f032a014438f805b208a411c23e847f209a20e47c4405b80de4e7c135869480a3014402d847d08fe546438d405ba39a411c37a809880a3004c8e486f50dba026429a8733208900be12d91a105ae11f423f91a910723ee2010c71121420e0c00380b1214e341c01792f32156008402886f5058642a2028c013000e02c434a869705a20b4c1e88303026100860108024805f192c4298050804b1a5c012974325e5008637986f50dba4bcc01687d1068a0b7a00bce33230d004e00b89df005e008400980070162016c37b864b04ce0272017c02100f600ba010c0210ace004a03dc9df002d00be009802f00f61bd400380b10002016c38890a1217642fc13d83f5211e4aa485c407b800e02c40008697220a43cc1d9842f1d4a0ffc86b402f800e02c4000805b0e3e1a5434b94c525e60094020802f0ec100860098017000e02c403d8021021e08bc0f2856a80f7001c058801729de004c02d86f70c96099c03d809d8e22027203dc0070162004c36f802d002e53bc5a286cb0c61008601080070162005c5a280010896097c11c4021802e53bc38883bb002e53bc06085fe8027005c01089df002501b6021806c804300841bf8016802700841b88017000e02c4000805b0026043c057871f00f617fc06486c1016a21c443987690f52378cacb814d0c6216d4aff833314321b8417e40c98bfe0084009810f07760dc4060c4190d1902d6057871f002e1b0400380b100b6032cb12871d0c621b142da82fd0df102be05780070162016ca4184e8815f001c05880210026043c02d8371002e000443888730ed2493c3d48de318621e6461a814d01461aac32d81c70bfe3154acb81590c621a342da8d3f139214041c483c31b0e25b2010c021000e02c402d8017248e0004009810f018220ecadb80af0c62)))) (q (q (ReplayFast.packedGroup 6 0x218a08bc1171e1a1004797411788260ef49164115858a0da421883fd23f5044e03b809b09d603b2088cf9707c23e72087c09d00ee12f407640f9827203e421b83bd219502360d3808c81db03b42c9806100070e5c001410da02640441e9900e82130e540114103801a194a080ce811cfa10bc74240f981f204e207fc259031d03e687a8439219903d615183bd084e436a079c1df05fe01ca045c09d00ee022a071c4f903f502567ca8f9b086a3e72046d0df21ce019638490e280c7009c11d81f0807f00fc0328087013a018c03380e30af201840798318807f019402e8087037a023401f809501ea40047ff900326fa10d480240f58a0e03d485b84d9217903d620e90be812b01740468041012a4d549be883a812b010483d809527aa09c4848409580ba021c04a408d810e00bc046406580ca021c0178e0f00ba42e2032c087005e010c02e94cd010e00bc70781dd229601948088359212103ce36d8534802b003400a808c81e3134c4fb40ef810e00ae009806e800b00ac002401d803a0012076c497000901e603c800481d70e2c00240e9835a0012073c1e700090396191800481c7309400240e182c2001204fc09f0009037e38b800481b7131c00240c7818e001206bc57f00090356144800481a3117c00240cd87d20012065c7e9000903264678004818b37ec00240c398260012060d463000902fe8bf80048177148400240b999e2001205bcccf000902d6a1180048167509c00240b1a8d20012057d44d000902b6a2a800481574cac00240a7909a0012050c237000902762d880048137171400240998aae0012047c5650009021e2af800480f7157400240778b56001203ac5b3000901be2ed800480c3175c002405b8ba2001202ac5cb0009014e2d6800480a315a4002404f8c6e4d541ab83088077158c00240318e4e0012017d4d500090096012802f1e3210bc797402f886e10c491b4025a4263bf41d99206803700142c2857d0006175c2c783ab0b16125a001c01b004a00c400180050ad2158c0c4855d0eb612ac34c92ed073a332c65d83e1197d000e0028031004a006c2b485630312000c1d48101004628a416a8caf005e0752018c005006215a4011807d182100c60028025003615a42b1818909560e74657402f8dae313a012c0050036000c1d28955095600142b485632bee00149b6855d0eb64ff4017401b800a15f4110801b103e187c3ad84ab004900be96380d2804b0014a9d80911a26304421b8d26803700142b180050afa49042e88001088223bc2ae92c7000a15f4110861f073e49042e88001088223bc9b683db01a61bdc044801a8043001402a871f1289006e6e38c2107c6370a00bd2430009004e3918004800f072c003814b236100462458e9921b60f8c86540078396052c21c8ed2800b0014a778725000e02c400b94a700021a4c00d80230cb6004400980210c562734141810f1c6e0eec01d80250c1a055c2aa802f071a5a22012c37704ba1d4cb57802f063612fa010c0070162000439280170d2a1934008825300421bf42fd824b20fa0bfc29b4021a94e008c0108025016e001c05880010e4a005c34a94a7004600840ff8081004a191c2e183b506f2097418e88910f4e1eac3d687590f061dec14d82e5044d0096a538023000e02c40008725002e006c0c886930cb6004c0ca94ef0c1a0ed4010862b139a0a0c71b810f0986055c2aa802f0ab21ae44b3942e8043004c30680110dde001c05880010e4a005c34a864d04a62db403b401b8e4a001c0588017294e008c00d842b00021a540098733036a1b2c04986e10dee41ba00dc0070162529c01180010e4a1a5400880130a2e1ccc0da944b088e0bcc12e83771aa6018481b9033206a4dd4a2294ef0dda1bdc1f5890b0b75005e00380b1294e0044009866b002e008c98f837106fa006c315810f0076008432089050b75008612e95cb2c49006e00894c5000e02c43928001004a4c7c1be8011298a004ca538017036a1ccc392867928521bb421e843f0042006c137902a804319ac98f837d002e00441b886fd07be27442e1401b802219841608c950a6d005ea778017002219dc00b86790022531400d883b2cda56da00dc0070162529c011862b021e0eec00b82830cf21c941b8801b0df2156420c802e8037001c058862b021e0eec71b8017077e199c32d86790e4a0004355871310d21d1410980a300365b8c2e9821703d25a2200dc0110a4d005e3358725000e02c4a5380010d2e1934325802329de006c00b83bf138a0e841cd86570b1a0f5c0c08c47004d005ea14801680371c9400380b100021a5c32594a70022004c0498c550dee214c29a934301664f5c05d88210265005e0878011002e026c03b4017821e006c2fd88b3002d006e0098b6d0496259437740118022074c0024011800a006c00880070162000439286970d26024ca33839101b5006e0de8013000a1ccc43d87250a52006c08783750102597a008c0070162000400294a70022008c00981b50e661c94294810f0b5221ec00d837505e2597c413842d0826418200dc005294e008c00987330b76005c36587770e8203e2008c0070162000400287250a52043c43d94a70cb6008400886ed0d2a013c33a801a802300841b880070162000400283cb0e4a196c0538011006222c434a83a10726193432586e1097e) (q (ReplayFast.packedGroup 6 0x960028013004a009c38087032912038c09b4027804a001400f800100b2004c1c0837f004e04dc9c292c72912107ca10800b0df217bc2f182570d8602dcb97802b0a1e128c03f81a1142100aeb978139077a09ca013c025000a007c00080590026264c013802b00f21022015c6f925a2002c95c81a7050200f2013c99325a21b6430d8d57081602dc562828f065e009c21384011845009e1478027051a3c0a013c117077a143c73f402580ba004c38180250086531a012c00525da0c6200ac63902c5001604e8013015a00b40098087005e001434c92d525a2355c20484070e06029400585e325a60dfc0124005802a004c04380b1000a00ac0fc4005810e001400a8137002606ac0284015800a021c01f841106310016077802d0026021c017809d0c9619343438681294e009c9be805d002a031c00280d52d9a24341d186d500c6012c020970b06a600d424e4027813a004c0658087004e1b840c680d4804f021c25080ef294e1a04343864d0c9600b4043802f006a0c0401382b503f2180c0fd403586e628ea016c035002602c404e80ad007200b40d5808700920134028d2c5084a17bc2f1818506fe036a026c039013a021c00980ad044501260438013013a02b4065818d044500e60168013010e00bc01f81e307461044037931f01d2035403480390d0e1b5425284b70e1212c201cc411024100b60098005010e07e4009802b86fe02740658087015a039c07280eb0d9e02a2012ca4b04ea28ea010c00300dd007e015800380f600b400180210dee1bd400f802500ce049200fc0210dee007c016c00300421bd437b803b007200b408c812b07fa0ecc86e403d93623ab2016c051005a008a01cc1b30d2d00b600180210dea1bdc34b800300421bdc097803b29ba000c03d806d0a5a404a012c2a1025a111200fc239000701ec028803b01360154001802525da4b1c00581c10412080c10381092bee007a012c00100421bdc012804d27fa034a012c00100a2024401280210dc600b400086f700f6014402c8465004606fc21384c4804b000401086f700f6014401d80250262034a012c07b00710086024807b00a2008c01e807100b6008402a806b25da10140e284451d2d008601e807b25da009404d802100e2016c01e8051004601ec01d81c11a160714607402580260194038805b00f600f4028802300925224296812700490086001802080e3108401e406b80f600f441a8d5300a2008c01d80532bee01aa02dc07b00b65ec401e4065823a00f202dc03d009201ec01d805b0202026c02a800319a6070202dc03d00f64bb201ec05b007a0124086805b00924c7c03d803b00ca2f9c2358bea80cb01440cd802280b7012402d807101a5016e000807b00b2016c02880490dd61a1c048808f05c2069c032403d809201ec01e800100b6016403880d30dd61a1c0464071800201360288090807b013403d8c03009a01c4024931f00a200ec11c8fdf27ce00f41ad80a7028d01c60268049263e014401d823927ce00f41ad80a7028e3f741e98fda807b00f49a4404d80a2008c024804d026a04cc2f8812902450136026804902921b7c08a86f1010619e4079871521d9013602481490de2020c37582690e12023a024c07b00a200ec9fe8049009a008c34c806a809b096420440498092026c000807b00a200ec038804d2eb501c602880490002026c03893fd0076187c05397350232149498f807b0112025c006800b0806343204bc04900b601ec01d840d01fa2ddc37d4089a4a602ac05080c5073212cc20192e92e1602241a74071808624c2026c403046608d41e796148093004c01d809700e2012402680a6812f046401d8525263e014404b833926e60d6c0448106812f014401d813b0086013404b413b802600ec0384025880a04041ae802481eb03d474d41399d0639f421a8e8481e303741fb405f80be03c2087c8c1036d035e29d803100de031c06b802908560bbc1fb810f00b1025e0119761012e10ca091c1231d2d04be03d812f00760144098c403081104be2108238820304041b0843707664162096c2a107660daa095ce9b07ea3a52094c47b07a610c474a412780ce00046a98125a5ce1a52091cfdf039242ea047c125011e048c23c92d50246049c09483fd082600ec9194129824e023c091921d085a00ec1a54127811e048c23c81251e0e3c541f5812706950496091808f024a3c1c78a83f51e51049609283b307fa48aa092d235084e4872091c08f0246049486f842721fd04960478125059a01440bf8122824b0494093c6110076101a092d0f70246104c04790de8247023c09182e3024a1bcc3708f3522121a0438a8f32824b048c04782cd05c638f40dc411380aa026c2c981131386179c20341238002023c783807b0929023e694808f07e6048c16e81250136016c02a8127186e01ec05681c0824f10dc87f41258246023c18f83408247116408ec07b2f61023e047811d1a52433c08fc11f1325047671a8ded0c220f22047c08f1dee191c96893550619046603d8118811f433c08e8993011e14ac9fe84ce823b433c1de808f132602747178d29156a119c96f408f877a023c0919385231a5084a44811c82470ef40478e2f1a52047e04e898500ee12f42c982b10816003400588fe823b44241b2906a823300ec48e408f8046023c22641038206) (ReplayFast.packedGroup 5 0xbbc3c3801c801700241e6803107b60e4c00080b9017e0014005868127de4e7ca99938b2c2a4e9c0018010801700241e6803107b60e5c1c9872d000200dc05c80bf000a002c21080150122034a00ac009079a00c41ed8397017202fc102811302061954347400b819e01d4102802300c2031c2bc807701a2005400581b105de05cc76b4015a71603840bb8318801739547298c05080210d4728811f1c9d0026001800b004a002400a8681009e004200ac00301f1003604e80030d02013c326864b2d9a018a005c00525a2009401180bd000a1a2c96a8e3d274e00ec05780fe8013000400b800b2e3600540028023001201f4006800101f6000c06f8059012200aa00ac01700120004001800b000a008c00c971b01ae005200cc0050121002e004800101f60014011800b0032035c0018091083500660028023001201f400080fb01223972005c017000a008c004807d001a124c4e78b4f166a002cb5e83c70fde1d5c00c811a802f002400b800c8033028c05a401780520014011807d0926037433d80a31bfa005c4e98887047900260008073001a014c1018005004600245068a110062015c05980c10126283c02283710ce20c74b6d81b7013a02bc0c580ed019a285c96e810b21a10026000800900e50036000801900e60034004c0090002124c4438a2e801b00640008a110002006402f800c803300040028023001a006403e80031d3228a47a581052151006621582ef021e03c400980ae801b000407d80050046007c00c807d1906320472b811f129a4bb4033937d001a025447f80ba8033007c00080fb000a320c640811f1f2a009c79b8e0d14524b3400c84371f39009e6408c83023e3e54000807308da3e7c34380030129007e00f8027000203ec0028023005a06dc21580031f3500b67cb802d1cae060c209898325a900b634c8099011500ae2158e62804f009c00080fb000a3cdc7cb8f9514520f8c72b4027800203ec013801f804a007a013c00100e63e5423681110d0e3e7a012c0050109007e002802300fa000407d8e568033301c604811f258a4b1c9668e5f0bda399465884350176398a00ac00101f6106a007c5ef131a0b3a005cb4f164e385c59a40058006007c000800500b2007c0128019274e003400092d50192002c07b868725a24fec16c800f275238f400297b1002a06ec0fb86e1006500563408001294e0054661970a803300b400c8047000a0094bd8802f2149006600c802d004e001400f80252f621a1c3458001005601ca017c3d9215100b600280252f62004200cc005003e0094bd880010032120c008402b83de069c05687890852292a013c05d263d))) (q (ReplayFast.packedGroup 3 0x2403a8013015a002c006800f8d320c62006c003000e03d4005c013001201d405680b1000a00049aa800f001a002c06c868f084a5b8c0c283470122352a005c00b001201d41028005000202ac42e87312b8e4e2cb0a809f0a6605140c7400d801201d4a09978f272d002e1cb801a800f000c004807500161a2c03080c700ee4b54008801501aa18d434380010d02002403a864d001a001a00ac00927de4fb40554007800a0244b66800700965c2a008c003000a008c00080592f6210ac048845680170024000800b000601cc1e6803107b60e5c3968037019e01d4102800500460184063807701a20e740488e711c92) (q (ReplayFast.packedGroup 1 0x2400980c28003000c003800b00024bb44c980f880030014000800b00b2001c001800900ea003403b801300c10036011842b001e115a005c0070006) (ReplayFast.packedGroup 0 0x98021000a008c04080010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38366 : (runProg 6 (evenMask 217) (s38366,get4 s38366 0) p38366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h27 h32 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s38366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,Z7239,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4758 u100 100),Z7742,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1735,(R Z5802 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6578,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3978,(R (R Z7405 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u20 Z999 20),(R Z4927 u100 100),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u39 Z1987 39),(R (R Z6110 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2872 120),Z6771,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z353,Z4162,(R (R Z7475 u16 16) u80 80),Z353⟩,⟨Z1193,Z5121,Z1193,Z1193⟩,⟨Z2186,(R (R Z6296 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3103 124),Z6848,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z504,Z4442,Z7599,Z504⟩,⟨(R u124 Z1458 124),(R (R Z5455 u32 32) u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2318 109),Z6428,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3510,Z7024,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7308 u88 88),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),(R Z4802 u32 32),Z7774,(R Z721 u80 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5988,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2574,Z6616,Z2574,Z2574⟩⟩,⟨⟨Z244,(R Z4015 u102 102),(R (R (R Z7423 u16 16) u80 80) u88 88),Z244⟩,⟨(R u29 Z1050 29),Z4972,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2041,Z6154,Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4212 u32 32),Z7497,(R Z379 u16 16)⟩,⟨(R u93 Z1287 93),Z5178,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2217,(R (R Z6322 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u63 (R u62 Z3267 62) 63),Z6865,(R u63 (R u62 Z3267 62) 63),(R u63 (R u62 Z3267 62) 63)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4530 u32 32),(R Z7635 u88 88),(R u27 Z531 27)⟩,⟨(R u93 Z1493 93),Z5515,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6460 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3566,(R (R Z7078 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,Z7331,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4831,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1832,Z6024,Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6674,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z284,(R Z4078 u32 32),(R (R Z7440 u16 16) u80 80),Z284⟩,⟨Z1108,(R Z5022 u102 102),Z1108,Z1108⟩,⟨(R u109 Z2116 109),Z6202,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6810,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4328 u32 32),Z7533,(R u65 Z434 65)⟩,⟨Z1344,(R Z5236 u32 32),Z1344,Z1344⟩,⟨Z2246,Z6350,Z2246,Z2246⟩,⟨Z3333,(R (R Z6917 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z568,(R Z4572 u100 100),(R Z7654 u88 88),Z568⟩,⟨(R u93 Z1529 93),(R (R Z5599 u32 32) u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2459 u16 16) u47 47),Z6494,(R (R Z2459 u16 16) u47 47),(R (R Z2459 u16 16) u47 47)⟩,⟨Z3632,(R Z7117 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,Z7362,(R u65 Z115 65)⟩,⟨(R u20 Z946 20),Z4884,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨(R u62 Z2754 62),Z6739,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u39 Z315 39),Z4129,(R (R Z7457 u16 16) u80 80),(R u39 Z315 39)⟩,⟨Z1148,(R Z5091 u32 32),Z1148,Z1148⟩,⟨Z2158,(R Z6248 u88 88),Z2158,Z2158⟩,⟨(R u124 Z3087 124),Z6829,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z478,(R Z4379 u32 32),(R Z7572 u88 88),Z478⟩,⟨(R u27 Z1375 27),(R Z5279 u102 102),(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u124 Z2278 124),Z6392,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3432,(R Z6976 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z595,Z4733,(R Z7687 u88 88),Z595⟩,⟨Z1659,(R (R Z5711 u32 32) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z6540,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3674,(R (R Z7195 u16 16) u80 80),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7249,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4763,Z7747,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5960,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2528 49),Z6586,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3991,(R (R Z7409 u16 16) u80 80),(R Z188 u84 84)⟩,⟨(R u20 Z1003 20),Z4932,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z6122 u88 88),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u120 Z2880 120),Z6778,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z359,Z4169,(R (R Z7481 u16 16) u80 80),Z359⟩,⟨(R Z1197 u88 88),(R Z5141 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2191,(R (R (R Z6304 u16 16) u80 80) u88 88),Z2191,Z2191⟩,⟨(R u62 Z3169 62),Z6852,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z508,Z4451,Z7611,Z508⟩,⟨(R u29 Z1477 29),(R (R Z5464 u100 100) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6436,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3527,(R Z7056 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z7314,Z35⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z4807,Z7781,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1820,Z5996,Z1820,Z1820⟩,⟨(R u49 Z2579 49),Z6628,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z4027,(R (R (R Z7427 u16 16) u80 80) u88 88),Z256⟩,⟨Z1065,(R Z4981 u100 100),Z1065,Z1065⟩,⟨(R Z2056 u56 56),Z6172,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2942,(R Z6794 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z392,(R Z4219 u102 102),(R Z7505 u88 88),Z392⟩,⟨Z1315,(R Z5212 u100 100),Z1315,Z1315⟩,⟨Z2223,(R (R Z6330 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u120 Z3310 120),Z6869,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z545,(R Z4534 u32 32),(R Z7639 u88 88),Z545⟩,⟨(R u93 Z1497 93),(R Z5535 u32 32),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6468 u88 88),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3575,(R Z7083 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R Z7336 u88 88),(R u65 Z68 65)⟩,⟨Z883,(R (R Z4850 u32 32) u102 102),Z883,Z883⟩,⟨Z1836,Z6032,Z1836,Z1836⟩,⟨(R (R Z2649 u56 56) u60 60),Z6714,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z294,(R Z4083 u100 100),(R (R Z7445 u16 16) u80 80),Z294⟩,⟨Z1118,Z5037,Z1118,Z1118⟩,⟨Z2136,Z6210,Z2136,Z2136⟩,⟨(R u63 (R u27 Z3017 27) 63),Z6814,(R u63 (R u27 Z3017 27) 63),(R u63 (R u27 Z3017 27) 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4334 u102 102),Z7548,(R u65 Z447 65)⟩,⟨Z1349,Z5241,Z1349,Z1349⟩,⟨Z2253,(R Z6356 u88 88),Z2253,Z2253⟩,⟨Z3351,(R (R Z6938 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z579,(R Z4599 u102 102),(R Z7659 u88 88),Z579⟩,⟨(R Z1552 u126 126),(R (R Z5608 u100 100) u102 102),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2469,Z6502,Z2469,Z2469⟩,⟨Z3639,Z7138,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,Z7377,(R u65 Z125 65)⟩,⟨(R Z985 u84 84),Z4907,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1940,Z6074,Z1940,Z1940⟩,⟨(R (R Z2785 u102 102) u126 126),Z6747,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z329,Z4135,(R (R Z7461 u16 16) u80 80),Z329⟩,⟨Z1154,Z5096,Z1154,Z1154⟩,⟨Z2162,Z6260,Z2162,Z2162⟩,⟨(R u124 Z3091 124),Z6833,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z489,Z4399,(R Z7577 u88 88),Z489⟩,⟨(R (R u27 Z1382 27) u31 31),Z5298,(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,⟨(R u124 Z2287 124),(R Z6402 u88 88),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3452,Z6984,Z3452,Z3452⟩⟩,⟨⟨Z605,Z4738,Z7691,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5720 u32 32) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6548,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3680,(R (R Z7199 u16 16) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3726,(R (R Z7298 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z694 u16 16),(R Z4773 u32 32),Z7754,(R Z694 u16 16)⟩,⟨Z1765,(R (R Z5972 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6596,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3998,(R (R Z7414 u16 16) u80 80),(R (R Z192 u84 84) u100 100)⟩,⟨(R u20 Z1007 20),(R Z4957 u102 102),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6130,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6782 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z366,Z4194,(R (R Z7487 u16 16) u80 80),Z366⟩,⟨(R u20 Z1202 20),(R Z5150 u100 100),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2204,(R (R Z6310 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u62 (R Z3182 u61 61) 62),Z6856,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z512,(R (R Z4516 u32 32) u100 100),Z7617,Z512⟩,⟨(R u93 Z1485 93),(R Z5475 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6444,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3533,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R Z7320 u88 88),(R u1 Z39 1)⟩,⟨(R Z771 u80 80),(R Z4816 u100 100),Z7797,(R Z771 u80 80)⟩,⟨Z1824,Z6006,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6644,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z263,Z4051,(R (R (R Z7431 u16 16) u80 80) u88 88),Z263⟩,⟨(R u93 Z1082 93),(R (R Z5002 u32 32) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2084 45),Z6180,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2963 62),Z6800,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4235,(R Z7511 u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1322,Z5217,Z1322,Z1322⟩,⟨Z2237,(R (R Z6337 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3320,Z6873,Z3320,Z3320⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4554 u100 100) u102 102),(R Z7643 u88 88),(R Z559 u91 91)⟩,⟨(R u29 Z1505 29),(R Z5544 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),(R Z6476 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7100,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R Z7341 u88 88),(R u1 Z89 1)⟩,⟨(R Z930 u84 84),(R (R Z4859 u100 100) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1843,Z6046,Z1843,Z1843⟩,⟨(R u113 Z2708 113),Z6722,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4094,(R (R Z7449 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1128,(R Z5062 u32 32),Z1128,Z1128⟩,⟨Z2144,Z6224,Z2144,Z2144⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z6819 u88 88),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z462,Z4347,Z7554,Z462⟩,⟨Z1356,(R Z5261 u32 32),Z1356,Z1356⟩,⟨(R Z2265 u60 60),Z6366,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3375,(R (R Z6944 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z586 u16 16),(R Z4604 u102 102),(R Z7668 u88 88),(R Z586 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5618 u102 102),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2478,Z6518,Z2478,Z2478⟩,⟨Z3647,Z7181,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,Z7382,(R u65 Z129 65)⟩,⟨(R u20 Z991 20),(R Z4912 u102 102),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1946,Z6084,Z1946,Z1946⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6757,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z340,(R Z4147 u32 32),(R (R Z7466 u16 16) u80 80),Z340⟩,⟨Z1161,(R Z5105 u100 100),Z1161,Z1161⟩,⟨Z2175,Z6270,Z2175,Z2175⟩,⟨(R u124 Z3095 124),Z6840,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z496,(R Z4426 u32 32),Z7582,Z496⟩,⟨Z1413,Z5426,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z6410,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3458,Z6995,Z3458,Z3458⟩⟩,⟨⟨(R Z612 u80 80),Z4744,Z7733,(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5754 u100 100) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6556,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3691,(R Z7203 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R (R Z7302 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z715,Z4778,Z7769,Z715⟩,⟨(R u39 Z1783 39),Z5980,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2555 113),Z6608,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4008 u32 32),(R (R Z7419 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u20 Z1013 20),Z4966,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u39 Z2034 39),Z6140,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2893,(R (R Z6786 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z375 u16 16),Z4202,Z7492,(R Z375 u16 16)⟩,⟨(R (R Z1225 u32 32) u56 56),(R Z5159 u102 102),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨(R Z2211 u47 47),(R (R Z6316 u16 16) u80 80),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),Z6861,(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u27 Z520 27),(R Z4526 u32 32),Z7622,(R u27 Z520 27)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6452 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3543,(R (R Z7074 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7326,(R u1 Z44 1)⟩,⟨Z776,Z4821,Z7818,Z776⟩,⟨Z1828,Z6014,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6660,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z270,Z4066,(R (R Z7435 u16 16) u80 80),Z270⟩,⟨Z1096,(R Z5007 u32 32),Z1096,Z1096⟩,⟨(R u45 Z2096 45),Z6192,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2975 124),(R Z6806 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4318,Z7524,(R u1 Z408 1)⟩,⟨Z1329,(R Z5226 u102 102),Z1329,Z1329⟩,⟨Z2241,(R (R Z6344 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3326,Z6891,Z3326,Z3326⟩⟩,⟨⟨(R Z563 u91 91),(R Z4563 u100 100),(R Z7647 u88 88),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5554 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2452,(R Z6484 u88 88),Z2452,Z2452⟩,⟨Z3595,(R Z7107 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,Z7354,(R u1 Z100 1)⟩,⟨Z934,(R Z4869 u102 102),Z934,Z934⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6054 u88 88),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2731,Z6734,Z2731,Z2731⟩⟩,⟨⟨(R u39 Z307 39),Z4103,(R (R Z7453 u16 16) u80 80),(R u39 Z307 39)⟩,⟨(R Z1144 u88 88),Z5067,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨(R u124 Z3082 124),(R Z6823 u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z472,Z4352,(R Z7567 u88 88),Z472⟩,⟨(R u27 Z1368 27),(R Z5270 u100 100),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u124 Z2271 124),Z6380,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3403,(R Z6959 u88 88),Z3403,Z3403⟩⟩,⟨⟨(R Z590 u16 16),Z4655,(R Z7672 u88 88),(R Z590 u16 16)⟩,⟨(R Z1655 u80 80),Z5633,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),Z6534,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3654,(R (R Z7191 u16 16) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z156,Z3886,(R (R Z7400 u16 16) u80 80),Z156⟩,⟨(R u20 Z995 20),Z4922,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1950,Z6094,Z1950,Z1950⟩,⟨(R u120 Z2867 120),(R Z6767 u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4152 u100 100),(R (R Z7470 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R Z1173 u31 31),(R Z5116 u32 32),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z2182,Z6284,Z2182,Z2182⟩,⟨(R u124 Z3099 124),Z6844,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z500,(R Z4431 u100 100),Z7589,Z500⟩,⟨(R u20 Z1427 20),Z5436,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2314 109),Z6418,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3464,Z7016,Z3464,Z3464⟩⟩,⟨⟨(R Z616 u80 80),Z4753,Z7738,(R Z616 u80 80)⟩,⟨Z1729,(R Z5769 u100 100),Z1729,Z1729⟩,⟨(R u113 Z2517 113),Z6570,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3708,(R Z7227 u88 88),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7241,(R u1 Z6 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4759 u102 102),Z7743,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1736,Z5954,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,Z3979,(R (R Z7406 u16 16) u80 80),Z163⟩,⟨(R u20 Z1000 20),(R Z4928 u102 102),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u39 Z1989 39),(R (R Z6112 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2874 120),Z6772,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z354,Z4163,(R (R Z7477 u16 16) u80 80),Z354⟩,⟨Z1194,Z5122,Z1194,Z1194⟩,⟨Z2187,(R (R Z6298 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3104 124),Z6849,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z505,Z4443,Z7604,Z505⟩,⟨(R (R Z1460 u84 84) u91 91),(R Z5457 u32 32),(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2319 109),Z6430,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3512,Z7026,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7309,(R u65 Z31 65)⟩,⟨Z722,(R Z4803 u100 100),Z7775,Z722⟩,⟨(R (R Z1814 u100 100) u103 103),Z5990,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2576 49),Z6620,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z4022,(R (R (R Z7424 u16 16) u80 80) u88 88),Z247⟩,⟨(R u29 Z1051 29),Z4973,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2043,Z6156,Z2043,Z2043⟩,⟨(R u113 Z2933 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z380,(R Z4214 u100 100),Z7498,Z380⟩,⟨(R u93 Z1299 93),Z5208,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2219,(R (R Z6324 u16 16) u80 80),Z2219,Z2219⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6866,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨Z539,(R Z4531 u32 32),(R Z7636 u88 88),Z539⟩,⟨(R u93 Z1494 93),Z5516,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z6462 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3569,(R (R Z7080 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R Z7332 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4832,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z6026,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,(R Z4079 u32 32),(R (R Z7442 u16 16) u80 80),Z285⟩,⟨Z1111,(R Z5023 u102 102),Z1111,Z1111⟩,⟨(R u109 Z2121 109),Z6204,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2997 u126 126),Z6811,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4331 u100 100),Z7537,(R u65 Z440 65)⟩,⟨Z1345,(R Z5237 u100 100),Z1345,Z1345⟩,⟨Z2247,Z6352,Z2247,Z2247⟩,⟨Z3335,(R (R Z6932 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z569,(R Z4594 u102 102),(R Z7655 u88 88),Z569⟩,⟨(R u93 Z1531 93),(R Z5601 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u47 47),Z6496,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,⟨Z3633,Z7128,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,Z7363,(R u65 Z116 65)⟩,⟨Z981,Z4889,Z981,Z981⟩,⟨Z1934,Z6068,Z1934,Z1934⟩,⟨(R Z2757 u56 56),Z6741,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u39 Z318 39),Z4130,(R (R Z7458 u16 16) u80 80),(R u39 Z318 39)⟩,⟨Z1149,(R Z5092 u100 100),Z1149,Z1149⟩,⟨Z2159,Z6250,Z2159,Z2159⟩,⟨(R u124 Z3088 124),Z6830,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z483,(R Z4383 u100 100),(R Z7574 u88 88),Z483⟩,⟨(R u27 Z1376 27),(R Z5280 u102 102),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u124 Z2280 124),Z6394,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3433,(R Z6977 u88 88),Z3433,Z3433⟩⟩,⟨⟨Z599,Z4734,Z7688,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5712 u32 32) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6542,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3675,(R (R Z7196 u16 16) u80 80),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨Z671,Z4769,Z7748,Z671⟩,⟨(R (R Z1761 u100 100) u102 102),Z5964,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3992,(R (R Z7410 u16 16) u80 80),(R Z189 u100 100)⟩,⟨(R u20 Z1004 20),Z4952,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z6124 u88 88),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u120 Z2883 120),(R (R Z6779 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z360,Z4170,(R (R Z7483 u16 16) u80 80),Z360⟩,⟨(R Z1198 u88 88),(R Z5142 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2197,(R (R Z6306 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u62 Z3173 62),Z6853,(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩,⟨⟨Z509,Z4452,Z7612,Z509⟩,⟨(R u29 Z1478 29),(R Z5466 u100 100),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2323 109),Z6438,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3528,Z7064,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,Z7315,(R u1 Z36 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z4808,Z7782,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1821,Z5998,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6630,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z260,Z4031,(R (R (R Z7428 u16 16) u80 80) u88 88),Z260⟩,⟨(R u93 Z1070 93),(R Z4982 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u120 Z2076 120),(R (R Z6173 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2946,Z6795,Z2946,Z2946⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4227,(R Z7506 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1316,(R Z5213 u102 102),Z1316,Z1316⟩,⟨Z2224,(R (R Z6332 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3317,Z6870,Z3317,Z3317⟩⟩,⟨⟨Z547,(R Z4535 u32 32),(R Z7640 u88 88),Z547⟩,⟨(R u93 Z1498 93),(R Z5536 u32 32),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R Z6470 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3577,Z7088,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7338 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z894 20),(R Z4852 u32 32),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1837,Z6034,Z1837,Z1837⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6716 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4084 u100 100),(R (R Z7446 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1119,Z5042,Z1119,Z1119⟩,⟨Z2138,Z6212,Z2138,Z2138⟩,⟨(R u63 (R u27 Z3018 27) 63),Z6815,(R u63 (R u27 Z3018 27) 63),(R u63 (R u27 Z3018 27) 63)⟩⟩,⟨⟨Z455,(R Z4336 u102 102),Z7550,Z455⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2255,Z6358,Z2255,Z2255⟩,⟨Z3352,(R (R Z6939 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z580,(R Z4600 u102 102),(R Z7660 u88 88),Z580⟩,⟨(R u93 Z1581 93),(R Z5610 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2472,Z6504,Z2472,Z2472⟩,⟨Z3641,Z7139,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,Z7378,(R u65 Z126 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4908,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1941,Z6078,Z1941,Z1941⟩,⟨Z2787,(R (R Z6749 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z331,Z4138,(R (R Z7462 u16 16) u80 80),Z331⟩,⟨Z1155,Z5097,Z1155,Z1155⟩,⟨Z2164,Z6262,Z2164,Z2164⟩,⟨(R u124 Z3092 124),Z6835,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z491,Z4402,Z7578,Z491⟩,⟨(R (R u27 Z1383 27) u31 31),(R Z5420 u32 32),(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,⟨(R Z2290 u100 100),(R Z6404 u88 88),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3454,Z6986,Z3454,Z3454⟩⟩,⟨⟨Z606,(R Z4740 u32 32),Z7698,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5732 u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6550,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3682,(R (R Z7200 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R (R Z7299 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z695 u16 16),(R Z4774 u100 100),Z7757,(R Z695 u16 16)⟩,⟨(R u39 Z1770 39),Z5974,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z6600,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3999,(R (R Z7415 u16 16) u80 80),(R (R Z193 u84 84) u100 100)⟩,⟨(R u20 Z1008 20),Z4959,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2030,Z6132,Z2030,Z2030⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6783 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z369,Z4195,(R (R Z7488 u16 16) u80 80),Z369⟩,⟨Z1204,(R Z5151 u100 100),Z1204,Z1204⟩,⟨Z2205,(R (R Z6312 u16 16) u80 80),Z2205,Z2205⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6857,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u27 Z515 27),(R (R Z4518 u32 32) u102 102),Z7618,(R u27 Z515 27)⟩,⟨(R u93 Z1486 93),(R Z5476 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6445,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3536,(R (R Z7071 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,Z7321,(R u1 Z40 1)⟩,⟨(R Z772 u80 80),(R Z4817 u102 102),Z7798,(R Z772 u80 80)⟩,⟨Z1825,Z6008,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6654,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z265,Z4055,(R (R (R Z7432 u16 16) u80 80) u88 88),Z265⟩,⟨(R u93 Z1083 93),(R (R Z5003 u32 32) u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2089 45),Z6182,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u62 Z2964 62),Z6801,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4236,Z7516,(R (R Z404 u80 80) u88 88)⟩,⟨Z1323,Z5222,Z1323,Z1323⟩,⟨Z2238,(R (R Z6338 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3323,Z6874,Z3323,Z3323⟩⟩,⟨⟨Z560,(R (R Z4555 u100 100) u102 102),(R Z7644 u88 88),Z560⟩,⟨(R u29 Z1506 29),(R Z5545 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),(R Z6478 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3591,Z7101,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R Z7342 u88 88),(R u1 Z90 1)⟩,⟨(R Z931 u84 84),(R Z4861 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1844,Z6048,Z1844,Z1844⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4095,(R (R Z7450 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1140,(R Z5063 u100 100),Z1140,Z1140⟩,⟨Z2145,(R (R Z6234 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u124 Z3079 124),(R Z6820 u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z463,Z4348,Z7556,Z463⟩,⟨Z1357,(R Z5262 u32 32),Z1357,Z1357⟩,⟨(R Z2266 u60 60),Z6368,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3393,(R Z6947 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R Z587 u16 16),Z4651,(R Z7669 u88 88),(R Z587 u16 16)⟩,⟨Z1645,(R Z5619 u102 102),Z1645,Z1645⟩,⟨Z2482,Z6520,Z2482,Z2482⟩,⟨Z3649,(R (R Z7188 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,Z7386,(R u65 Z130 65)⟩,⟨(R u20 Z992 20),Z4914,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1947,Z6086,Z1947,Z1947⟩,⟨(R u120 Z2817 120),(R (R Z6764 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z343,(R Z4148 u32 32),(R (R Z7467 u16 16) u80 80),Z343⟩,⟨Z1167,(R Z5106 u102 102),Z1167,Z1167⟩,⟨Z2176,Z6272,Z2176,Z2176⟩,⟨(R u124 Z3096 124),Z6841,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z497,(R Z4427 u32 32),Z7583,Z497⟩,⟨(R u27 (R u20 Z1415 20) 27),(R Z5432 u32 32),(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,⟨(R u45 Z2306 45),Z6412,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3460,Z7000,Z3460,Z3460⟩⟩,⟨⟨(R Z613 u80 80),Z4745,Z7734,(R Z613 u80 80)⟩,⟨Z1712,(R (R Z5755 u100 100) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6560,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3703,Z7214,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R (R Z7303 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4779,Z7770,(R Z718 u80 80)⟩,⟨Z1789,(R Z5982 u88 88),Z1789,Z1789⟩,⟨(R u113 Z2556 113),Z6610,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u100 100),(R (R Z7420 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u20 Z1014 20),(R Z4968 u32 32),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u39 Z2035 39),Z6146,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u49 Z2895 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z376,Z4203,Z7494,Z376⟩,⟨Z1254,(R Z5160 u102 102),Z1254,Z1254⟩,⟨(R Z2212 u47 47),(R (R Z6318 u16 16) u80 80),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),Z6862,(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4527 u32 32),Z7631,(R u27 Z522 27)⟩,⟨(R u93 Z1490 93),(R Z5510 u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6454 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3551,(R (R Z7075 u16 16) u80 80),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,Z7327,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4827 u32 32),Z7821,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1829,Z6016,Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6664,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z275,Z4068,(R (R Z7436 u16 16) u80 80),Z275⟩,⟨Z1099,(R (R Z5012 u100 100) u102 102),Z1099,Z1099⟩,⟨Z2107,Z6196,Z2107,Z2107⟩,⟨(R u124 Z2976 124),Z6807,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4325 u32 32),Z7525,(R u1 Z415 1)⟩,⟨Z1330,Z5228,Z1330,Z1330⟩,⟨Z2242,(R (R Z6345 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3327,Z6892,Z3327,Z3327⟩⟩,⟨⟨(R Z564 u91 91),(R Z4564 u100 100),(R Z7649 u88 88),(R Z564 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5567,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2456 u47 47),(R Z6486 u88 88),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3596,(R Z7108 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,Z7356,(R u1 Z101 1)⟩,⟨Z936,(R Z4870 u102 102),Z936,Z936⟩,⟨Z1925,(R Z6056 u88 88),Z1925,Z1925⟩,⟨Z2734,Z6735,Z2734,Z2734⟩⟩,⟨⟨Z308,Z4104,(R (R Z7454 u16 16) u80 80),Z308⟩,⟨(R Z1145 u88 88),Z5068,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2152,Z6242,Z2152,Z2152⟩,⟨(R u124 Z3083 124),(R Z6824 u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z473,Z4370,(R Z7568 u88 88),Z473⟩,⟨(R u27 Z1369 27),(R Z5271 u100 100),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2272,Z6382,Z2272,Z2272⟩,⟨Z3413,Z6962,Z3413,Z3413⟩⟩,⟨⟨(R Z591 u16 16),Z4656,(R Z7675 u88 88),(R Z591 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5638,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2486 u80 80),Z6536,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3656,(R (R Z7192 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3934 u100 100),(R (R Z7402 u16 16) u80 80),(R u20 Z158 20)⟩,⟨(R u20 Z996 20),Z4923,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u39 Z1978 39),Z6098,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2868 120),Z6768,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4154 u102 102),(R (R Z7472 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R Z1174 u31 31),(R Z5117 u100 100),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2183,Z6288,Z2183,Z2183⟩,⟨(R u124 Z3100 124),Z6845,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z501,(R Z4432 u100 100),Z7590,Z501⟩,⟨Z1451,Z5437,Z1451,Z1451⟩,⟨(R u109 Z2315 109),Z6420,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3465,Z7017,Z3465,Z3465⟩⟩,⟨⟨(R Z617 u80 80),Z4754,Z7739,(R Z617 u80 80)⟩,⟨Z1730,(R Z5774 u100 100),Z1730,Z1730⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3710,(R Z7231 u88 88),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7242,(R u1 Z9 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4761,Z7745,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,Z5956,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6582,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z3982,(R (R Z7407 u16 16) u80 80),Z172⟩,⟨(R u20 Z1001 20),Z4930,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u39 Z1993 39),Z6118,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 Z2877 120),Z6773,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z356,Z4166,(R (R Z7478 u16 16) u80 80),Z356⟩,⟨(R Z1195 u88 88),(R (R Z5138 u32 32) u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2188,(R (R Z6300 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6850,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z506,Z4446,Z7605,Z506⟩,⟨(R u29 Z1470 29),(R Z5458 u32 32),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6432,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3521,(R (R Z7053 u16 16) u80 80),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7311,(R u65 Z32 65)⟩,⟨Z724,(R Z4804 u102 102),Z7776,Z724⟩,⟨(R Z1817 u103 103),Z5992,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6622,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z251,Z4023,(R (R (R Z7425 u16 16) u80 80) u88 88),Z251⟩,⟨(R u29 Z1056 29),Z4974,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2045,Z6162,Z2045,Z2045⟩,⟨(R u113 Z2934 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z383,(R Z4215 u100 100),Z7500,Z383⟩,⟨(R Z1304 u91 91),Z5209,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2220,(R (R Z6326 u16 16) u80 80),Z2220,Z2220⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6867,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨Z542,(R Z4532 u32 32),(R Z7637 u88 88),Z542⟩,⟨(R u93 Z1495 93),(R (R Z5532 u32 32) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6464 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3572,(R (R Z7081 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7334 u88 88),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,Z6028,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z6705,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z287,(R Z4080 u32 32),(R (R Z7443 u16 16) u80 80),Z287⟩,⟨Z1114,(R Z5024 u102 102),Z1114,Z1114⟩,⟨(R u109 Z2122 109),Z6206,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),(R Z4332 u100 100),Z7538,(R u65 Z441 65)⟩,⟨Z1347,(R Z5238 u102 102),Z1347,Z1347⟩,⟨Z2249,(R Z6353 u88 88),Z2249,Z2249⟩,⟨Z3337,(R (R Z6933 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z573,(R Z4595 u102 102),(R Z7657 u88 88),Z573⟩,⟨(R u93 Z1532 93),(R Z5602 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2466,Z6498,Z2466,Z2466⟩,⟨Z3635,Z7130,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,Z7364,(R u65 Z117 65)⟩,⟨(R (R Z983 u84 84) u91 91),Z4904,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1936,Z6070,Z1936,Z1936⟩,⟨(R u120 Z2764 120),Z6742,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4131,(R (R Z7459 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1151,(R Z5093 u102 102),Z1151,Z1151⟩,⟨Z2160,Z6256,Z2160,Z2160⟩,⟨(R u124 Z3089 124),Z6831,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z486,(R Z4386 u102 102),(R Z7575 u88 88),Z486⟩,⟨(R u27 Z1380 27),Z5292,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2281,Z6397,Z2281,Z2281⟩,⟨Z3434,(R Z6981 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z600,Z4736,Z7689,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5718 u32 32) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6544,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3677,(R (R Z7197 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R (R Z7296 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4770,Z7749,(R Z692 u16 16)⟩,⟨(R Z1762 u100 100),Z5968,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2531 49),Z6592,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3994,(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1005 20),Z4953,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6126,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2887 120),(R (R Z6780 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z363,Z4171,(R (R Z7484 u16 16) u80 80),Z363⟩,⟨(R Z1199 u88 88),(R Z5143 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2198,(R (R Z6308 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u62 (R Z3179 u61 61) 62),Z6854,(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨Z510,(R (R Z4514 u32 32) u100 100),Z7613,Z510⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),(R Z5468 u100 100),(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨(R u109 Z2324 109),Z6440,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3530,(R (R Z7068 u16 16) u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7318,(R u1 Z37 1)⟩,⟨Z767,Z4813,Z7785,Z767⟩,⟨Z1822,Z6000,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6632,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z4032,(R (R (R Z7429 u16 16) u80 80) u88 88),Z261⟩,⟨(R u93 Z1076 93),Z4985,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R Z6174 u16 16) u80 80),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨(R u62 Z2952 62),Z6797,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z401 u80 80),Z4231,(R Z7509 u88 88),(R Z401 u80 80)⟩,⟨Z1317,Z5215,Z1317,Z1317⟩,⟨Z2235,(R (R Z6334 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3318,Z6871,Z3318,Z3318⟩⟩,⟨⟨Z551,(R Z4536 u32 32),(R Z7641 u88 88),Z551⟩,⟨(R u93 Z1499 93),(R Z5537 u32 32),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R Z6472 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3578,(R Z7095 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7339 u88 88),(R u65 Z70 65)⟩,⟨Z926,(R Z4853 u32 32),Z926,Z926⟩,⟨Z1838,(R (R Z6042 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6720,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4087 u102 102),(R (R Z7447 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1120,Z5058,Z1120,Z1120⟩,⟨Z2139,Z6220,Z2139,Z2139⟩,⟨(R u124 Z3028 124),Z6817,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z459,Z4342,Z7551,Z459⟩,⟨Z1354,(R (R Z5258 u32 32) u100 100),Z1354,Z1354⟩,⟨Z2257,Z6360,Z2257,Z2257⟩,⟨Z3359,(R (R Z6940 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z581,(R Z4602 u102 102),(R Z7666 u88 88),Z581⟩,⟨(R u93 Z1582 93),(R Z5611 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2473,Z6508,Z2473,Z2473⟩,⟨Z3642,Z7152,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,Z7380,(R u65 Z127 65)⟩,⟨(R Z988 u91 91),(R Z4910 u32 32),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1943,Z6080,Z1943,Z1943⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6751,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z332,(R Z4145 u32 32),(R (R Z7464 u16 16) u80 80),Z332⟩,⟨Z1158,Z5102,Z1158,Z1158⟩,⟨Z2166,Z6264,Z2166,Z2166⟩,⟨(R u124 Z3093 124),Z6836,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z492,Z4403,Z7580,Z492⟩,⟨(R (R u27 Z1385 27) u31 31),(R Z5422 u102 102),(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3455,Z6992,Z3455,Z3455⟩⟩,⟨⟨Z607,(R Z4741 u100 100),Z7705,Z607⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5733 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6552,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3684,(R (R Z7201 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R (R Z7300 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z696,(R Z4775 u102 102),Z7758,Z696⟩,⟨(R u39 Z1772 39),Z5976,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2553 113),Z6604,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4006 u32 32),(R (R Z7416 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u20 Z1009 20),Z4960,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u39 Z2031 39),Z6136,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6784 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z372,Z4196,(R Z7489 u88 88),Z372⟩,⟨(R u20 Z1207 20),(R Z5152 u100 100),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2209,(R (R Z6313 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u63 Z3216 63),Z6858,(R u63 Z3216 63),(R u63 Z3216 63)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4519 u32 32) u102 102),Z7619,(R u27 Z518 27)⟩,⟨(R u93 Z1487 93),Z5488,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6446,Z2329,Z2329⟩,⟨Z3540,(R (R Z7072 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,Z7323,(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z4819,Z7803,(R Z773 u80 80)⟩,⟨Z1826,Z6010,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6656,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z267,Z4062,(R (R (R Z7433 u16 16) u80 80) u88 88),Z267⟩,⟨(R u93 Z1088 93),(R Z5005 u32 32),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z2090 45),Z6184,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u62 Z2965 62),Z6803,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4314,Z7517,(R (R Z405 u80 80) u88 88)⟩,⟨Z1327,(R Z5224 u32 32),Z1327,Z1327⟩,⟨Z2239,(R (R Z6340 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3324,Z6877,Z3324,Z3324⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4556 u100 100) u102 102),(R Z7645 u88 88),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5546 u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),(R Z6480 u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3593,Z7104,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3849,Z7352,(R u1 Z92 1)⟩,⟨(R Z932 u84 84),(R Z4862 u100 100),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6050,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2719 113),Z6725,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4099,(R (R Z7451 u16 16) u80 80),Z300⟩,⟨(R Z1142 u88 88),(R Z5064 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2146,(R (R Z6236 u16 16) u80 80),Z2146,Z2146⟩,⟨(R u124 Z3080 124),(R Z6821 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z466,Z4350,Z7565,Z466⟩,⟨Z1358,(R Z5263 u32 32),Z1358,Z1358⟩,⟨(R Z2268 u60 60),Z6374,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3395,Z6953,Z3395,Z3395⟩⟩,⟨⟨(R Z588 u16 16),Z4652,(R Z7670 u88 88),(R Z588 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5620 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2483 u80 80),Z6524,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3651,(R (R Z7189 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3884,(R (R Z7398 u16 16) u80 80),Z141⟩,⟨(R u20 Z993 20),Z4915,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1948,Z6088,Z1948,Z1948⟩,⟨(R u120 Z2820 120),Z6765,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z347,(R Z4150 u100 100),(R (R Z7468 u16 16) u80 80),Z347⟩,⟨(R Z1170 u31 31),Z5109,(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z2177,Z6278,Z2177,Z2177⟩,⟨(R u124 Z3097 124),Z6842,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z498,(R Z4428 u32 32),Z7585,Z498⟩,⟨(R u27 Z1416 27),(R Z5433 u100 100),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6414,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3462,Z7002,Z3462,Z3462⟩⟩,⟨⟨(R Z614 u80 80),Z4746,Z7735,(R Z614 u80 80)⟩,⟨Z1723,(R (R Z5756 u100 100) u102 102),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6564,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3704,(R Z7215 u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7305 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4799,Z7771,(R Z719 u80 80)⟩,⟨Z1811,(R Z5984 u88 88),Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z6612,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4011 u100 100),(R (R Z7421 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1042,(R Z4969 u100 100),Z1042,Z1042⟩,⟨(R u39 Z2037 39),Z6148,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u49 Z2901 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4210 u32 32),Z7495,(R Z377 u16 16)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5172,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R Z2214 u47 47),(R (R Z6320 u16 16) u80 80),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),Z6863,(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u47 47) u61 61) 63)⟩⟩,⟨⟨(R u27 Z524 27),(R Z4528 u32 32),(R Z7633 u88 88),(R u27 Z524 27)⟩,⟨(R u93 Z1491 93),(R Z5512 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R Z6456 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3563,(R (R Z7076 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,Z7328,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4828 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1830,Z6020,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6668,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z276,Z4070,(R (R Z7437 u16 16) u80 80),Z276⟩,⟨Z1105,(R Z5014 u100 100),Z1105,Z1105⟩,⟨(R u109 Z2110 109),Z6198,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6808,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4326 u32 32),Z7530,(R u1 Z421 1)⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨Z2243,(R (R Z6346 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3328,Z6894,Z3328,Z3328⟩⟩,⟨⟨Z565,(R Z4567 u100 100),(R Z7651 u88 88),Z565⟩,⟨(R u93 Z1527 93),Z5572,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R Z6489 u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3613,(R Z7111 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,Z7357,(R u1 Z103 1)⟩,⟨(R u27 (R u20 Z941 20) 27),(R Z4871 u102 102),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1927,Z6058,Z1927,Z1927⟩,⟨(R u62 Z2742 62),(R Z6736 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u39 Z309 39),Z4122,(R (R Z7455 u16 16) u80 80),(R u39 Z309 39)⟩,⟨Z1146,Z5088,Z1146,Z1146⟩,⟨Z2156,Z6244,Z2156,Z2156⟩,⟨(R u124 Z3085 124),(R Z6826 u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z474,(R Z4377 u32 32),(R Z7570 u88 88),Z474⟩,⟨(R u27 Z1370 27),(R Z5272 u100 100),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨(R u124 Z2274 124),Z6384,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3417,(R Z6971 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z593,Z4675,(R Z7677 u88 88),Z593⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5708 u32 32) u100 100) u102 102),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R Z2487 u80 80),Z6537,(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3671,(R (R Z7193 u16 16) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z159,Z3974,(R (R Z7403 u16 16) u80 80),Z159⟩,⟨(R u20 Z997 20),Z4924,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u39 Z1983 39),Z6106,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2869 120),Z6769,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4155 u102 102),(R (R Z7473 u16 16) u80 80),(R Z351 u103 103)⟩,⟨Z1186,(R Z5118 u102 102),Z1186,Z1186⟩,⟨Z2184,(R (R Z6293 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3101 124),Z6846,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z502,(R Z4434 u102 102),Z7593,Z502⟩,⟨(R u124 Z1452 124),Z5438,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2316 109),Z6424,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3467,Z7021,Z3467,Z3467⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4755,Z7740,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1733,(R Z5796 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6574,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3712,(R Z7237 u88 88),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7248,(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4762,Z7746,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5958,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u49 Z2527 49),Z6584,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z178,Z3983,(R (R Z7408 u16 16) u80 80),Z178⟩,⟨(R u20 Z1002 20),Z4931,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u39 Z1996 39),Z6120,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2878 120),Z6777,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z357,Z4167,(R (R Z7479 u16 16) u80 80),Z357⟩,⟨(R Z1196 u88 88),(R (R Z5139 u32 32) u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6851,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z507,Z4450,Z7607,Z507⟩,⟨(R u29 Z1471 29),(R Z5459 u32 32),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2321 109),Z6434,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3525,Z7055,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7313,(R u65 Z34 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4806,Z7777,(R (R Z746 u16 16) u47 47)⟩,⟨Z1819,Z5994,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6624,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z4026,(R (R (R Z7426 u16 16) u80 80) u88 88),Z255⟩,⟨(R u29 Z1057 29),(R Z4980 u32 32),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2048,Z6164,Z2048,Z2048⟩,⟨(R u113 Z2939 113),Z6793,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z386,(R Z4216 u100 100),(R Z7501 u88 88),Z386⟩,⟨Z1307,(R Z5211 u32 32),Z1307,Z1307⟩,⟨Z2222,(R (R Z6328 u16 16) u80 80),Z2222,Z2222⟩,⟨(R u124 Z3309 124),Z6868,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z543,(R Z4533 u32 32),(R Z7638 u88 88),Z543⟩,⟨(R u93 Z1496 93),(R (R Z5533 u32 32) u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),(R Z6466 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3574,Z7082,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R Z7335 u88 88),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4849 u32 32) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨Z2628,Z6713,Z2628,Z2628⟩⟩,⟨⟨Z290,(R Z4082 u100 100),(R (R Z7444 u16 16) u80 80),Z290⟩,⟨Z1117,Z5036,Z1117,Z1117⟩,⟨Z2133,Z6208,Z2133,Z2133⟩,⟨(R u63 (R u27 Z3012 27) 63),Z6813,(R u63 (R u27 Z3012 27) 63),(R u63 (R u27 Z3012 27) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4333 u102 102),Z7546,(R u65 Z446 65)⟩,⟨Z1348,Z5240,Z1348,Z1348⟩,⟨Z2251,(R Z6354 u88 88),Z2251,Z2251⟩,⟨Z3339,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z574,(R Z4596 u102 102),(R Z7658 u88 88),Z574⟩,⟨(R u93 Z1534 93),(R Z5603 u32 32),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2467,Z6500,Z2467,Z2467⟩,⟨Z3637,Z7131,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,Z7371,(R u65 Z118 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4906,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1937,Z6072,Z1937,Z1937⟩,⟨(R u120 Z2773 120),Z6744,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,Z4132,(R (R Z7460 u16 16) u80 80),Z328⟩,⟨Z1152,Z5095,Z1152,Z1152⟩,⟨Z2161,Z6258,Z2161,Z2161⟩,⟨(R u124 Z3090 124),Z6832,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z488,Z4395,(R Z7576 u88 88),Z488⟩,⟨(R (R u27 Z1381 27) u31 31),Z5293,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u124 Z2284 124),Z6398,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3451,Z6983,Z3451,Z3451⟩⟩,⟨⟨Z601,Z4737,Z7690,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5719 u32 32) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6546,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3679,(R (R Z7198 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R (R Z7297 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),Z4771,Z7753,(R Z693 u16 16)⟩,⟨(R Z1763 u102 102),(R (R Z5970 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3995,(R (R Z7412 u16 16) u80 80),(R (R Z191 u84 84) u100 100)⟩,⟨(R u20 Z1006 20),(R Z4955 u32 32),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6128,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z365,Z4172,(R (R Z7486 u16 16) u80 80),Z365⟩,⟨Z1200,(R (R Z5148 u100 100) u102 102),Z1200,Z1200⟩,⟨Z2199,(R (R Z6309 u16 16) u80 80),Z2199,Z2199⟩,⟨(R u62 (R Z3181 u61 61) 62),Z6855,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z511,(R (R Z4515 u32 32) u100 100),Z7614,Z511⟩,⟨(R u93 Z1484 93),(R Z5474 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,(R (R Z7069 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,Z7319,(R u1 Z38 1)⟩,⟨Z769,(R Z4815 u32 32),Z7786,Z769⟩,⟨Z1823,Z6004,Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6636,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z262,Z4050,(R (R (R Z7430 u16 16) u80 80) u88 88),Z262⟩,⟨(R u93 Z1077 93),Z4986,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2083,(R (R Z6176 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u62 Z2953 62),Z6799,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z402 u88 88),Z4234,(R Z7510 u88 88),(R Z402 u88 88)⟩,⟨Z1321,Z5216,Z1321,Z1321⟩,⟨Z2236,(R (R Z6336 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3319,Z6872,Z3319,Z3319⟩⟩,⟨⟨Z556,(R (R Z4553 u100 100) u102 102),(R Z7642 u88 88),Z556⟩,⟨Z1500,(R (R Z5542 u100 100) u102 102),Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R Z6474 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3579,Z7096,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R Z7340 u88 88),(R u65 Z71 65)⟩,⟨Z927,(R Z4854 u32 32),Z927,Z927⟩,⟨Z1840,(R (R Z6044 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u49 Z2682 49),Z6721,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4088 u102 102),(R (R Z7448 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1121,Z5059,Z1121,Z1121⟩,⟨Z2140,Z6222,Z2140,Z2140⟩,⟨(R u124 Z3033 124),(R Z6818 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z460,Z4344,Z7552,Z460⟩,⟨Z1355,(R (R Z5259 u32 32) u102 102),Z1355,Z1355⟩,⟨Z2260,Z6362,Z2260,Z2260⟩,⟨Z3372,(R (R Z6941 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z585,(R Z4603 u102 102),(R Z7667 u88 88),Z585⟩,⟨(R u93 Z1593 93),(R Z5612 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2475,Z6512,Z2475,Z2475⟩,⟨Z3644,(R (R Z7173 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,Z7381,(R u65 Z128 65)⟩,⟨(R u20 Z990 20),(R Z4911 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1945,Z6082,Z1945,Z1945⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6756,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z334,(R Z4146 u32 32),(R (R Z7465 u16 16) u80 80),Z334⟩,⟨Z1160,(R Z5104 u32 32),Z1160,Z1160⟩,⟨Z2171,Z6268,Z2171,Z2171⟩,⟨(R u124 Z3094 124),Z6839,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z495,Z4404,Z7581,Z495⟩,⟨(R (R u27 Z1386 27) u31 31),Z5425,(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,⟨(R u45 Z2299 45),Z6408,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3456,Z6994,Z3456,Z3456⟩⟩,⟨⟨Z611,(R Z4742 u102 102),Z7706,Z611⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5738 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3688,Z7202,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7301 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z714,Z4777,Z7759,Z714⟩,⟨(R u39 Z1782 39),Z5978,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2554 113),Z6606,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4007 u32 32),(R (R Z7417 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u20 Z1010 20),Z4961,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u39 Z2032 39),Z6138,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6785 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4198,Z7490,(R Z374 u16 16)⟩,⟨(R u20 Z1213 20),(R Z5158 u102 102),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R Z2210 u47 47),(R (R Z6314 u16 16) u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 (R (R Z3232 u47 47) u61 61) 63),Z6860,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R u63 (R (R Z3232 u47 47) u61 61) 63)⟩⟩,⟨⟨Z519,(R (R Z4520 u32 32) u102 102),Z7620,Z519⟩,⟨(R u93 Z1488 93),Z5489,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R Z6450 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3542,(R (R Z7073 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,Z7324,(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z4820,Z7806,(R Z774 u80 80)⟩,⟨Z1827,Z6012,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z6658,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z268,Z4063,(R (R Z7434 u16 16) u80 80),Z268⟩,⟨Z1095,(R Z5006 u32 32),Z1095,Z1095⟩,⟨(R u45 Z2095 45),(R Z6188 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2970 u60 60),Z6805,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z406,Z4316,Z7522,Z406⟩,⟨Z1328,(R Z5225 u100 100),Z1328,Z1328⟩,⟨Z2240,(R (R Z6342 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3325,(R (R Z6886 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z562 u91 91),(R Z4562 u100 100),(R Z7646 u88 88),(R Z562 u91 91)⟩,⟨(R u29 Z1508 29),(R Z5553 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R Z6482 u88 88),Z2435,Z2435⟩,⟨Z3594,Z7106,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,Z7353,(R u1 Z99 1)⟩,⟨(R Z933 u84 84),(R Z4863 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1917 109),Z6052,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2720 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z304 39),Z4102,(R (R Z7452 u16 16) u80 80),(R u39 Z304 39)⟩,⟨(R Z1143 u88 88),Z5066,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2150,Z6238,Z2150,Z2150⟩,⟨(R u124 Z3081 124),(R Z6822 u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z471,Z4351,Z7566,Z471⟩,⟨Z1359,(R (R Z5268 u100 100) u102 102),Z1359,Z1359⟩,⟨Z2269,Z6378,Z2269,Z2269⟩,⟨Z3399,Z6954,Z3399,Z3399⟩⟩,⟨⟨Z589,Z4654,(R Z7671 u88 88),Z589⟩,⟨(R Z1654 u88 88),Z5632,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2484 u80 80),Z6526,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3653,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3885,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u20 Z149 20)⟩,⟨(R u20 Z994 20),Z4916,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1949,Z6090,Z1949,Z1949⟩,⟨(R (R Z2839 u103 103) u127 127),Z6766,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4151 u100 100),(R (R Z7469 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R Z1172 u31 31),Z5110,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z2180,Z6280,Z2180,Z2180⟩,⟨(R u124 Z3098 124),Z6843,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z499,(R Z4430 u100 100),Z7587,Z499⟩,⟨(R u27 (R u20 Z1421 20) 27),(R Z5434 u102 102),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,Z7015,Z3463,Z3463⟩⟩,⟨⟨Z615,Z4751,Z7736,Z615⟩,⟨Z1724,(R Z5768 u100 100),Z1724,Z1724⟩,⟨(R u113 Z2516 113),Z6568,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3707,Z7221,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R (R Z7306 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4800,Z7773,(R Z720 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5986,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2558 113),Z6614,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4012 u100 100),(R (R Z7422 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),(R Z4970 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2039 39),Z6152,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u49 Z2907 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4211 u32 32),Z7496,(R Z378 u16 16)⟩,⟨(R u93 Z1286 93),Z5173,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2215 u47 47),(R (R Z6321 u16 16) u80 80),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3264,Z6864,Z3264,Z3264⟩⟩,⟨⟨(R u27 Z529 27),(R Z4529 u32 32),(R Z7634 u88 88),(R u27 Z529 27)⟩,⟨(R u93 Z1492 93),Z5514,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z6458 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3564,(R (R Z7077 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,Z7329,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4829 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1831,Z6022,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6672,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z281,(R Z4077 u32 32),(R (R Z7438 u16 16) u80 80),Z281⟩,⟨Z1107,(R Z5016 u100 100),Z1107,Z1107⟩,⟨(R u109 Z2115 109),Z6200,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6809,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z429,(R Z4327 u32 32),Z7532,Z429⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨Z2244,(R (R Z6348 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3331,(R (R Z6902 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z567,(R Z4568 u100 100),(R Z7653 u88 88),Z567⟩,⟨(R u93 Z1528 93),(R (R Z5598 u32 32) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u47 47),(R Z6490 u88 88),(R (R Z2458 u16 16) u47 47),(R (R Z2458 u16 16) u47 47)⟩,⟨Z3620,(R Z7112 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,Z7361,(R u1 Z104 1)⟩,⟨(R u27 (R u20 Z944 20) 27),Z4883,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1930,Z6062,Z1930,Z1930⟩,⟨(R u62 Z2751 62),Z6738,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u39 Z310 39),Z4123,(R (R Z7456 u16 16) u80 80),(R u39 Z310 39)⟩,⟨(R Z1147 u88 88),Z5089,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2157,(R Z6246 u88 88),Z2157,Z2157⟩,⟨(R u124 Z3086 124),(R Z6828 u88 88),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z475,(R Z4378 u32 32),(R Z7571 u88 88),Z475⟩,⟨(R u27 Z1374 27),(R Z5278 u102 102),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2275,Z6386,Z2275,Z2275⟩,⟨Z3420,(R Z6975 u88 88),Z3420,Z3420⟩⟩,⟨⟨Z594,Z4676,(R Z7686 u88 88),Z594⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5710 u32 32) u100 100),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2496 49),Z6538,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3672,(R (R Z7194 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3975,(R (R Z7404 u16 16) u80 80),(R u20 Z160 20)⟩,⟨(R u20 Z998 20),(R Z4926 u32 32),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u39 Z1984 39),Z6108,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2871 120),Z6770,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4156 u102 102),(R (R Z7474 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1191,Z5120,Z1191,Z1191⟩,⟨Z2185,(R (R Z6294 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3102 124),Z6847,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z503,(R Z4435 u102 102),Z7596,Z503⟩,⟨(R u124 Z1455 124),(R (R Z5454 u32 32) u100 100),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2317 109),Z6426,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3508,Z7022,Z3508,Z3508⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4757 u32 32),Z7741,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1734,(R Z5797 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2521 113),Z6576,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3713,Z7238,Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38366 ok38366)
